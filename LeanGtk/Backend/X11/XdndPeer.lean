import LeanGtk.Backend.X11.SelectionPeer
import LeanGtk.Backend.X11.Xdnd

/-!
# Scoped XDND peer on one X11 connection (Plan.md §3.7, §4.10 B-3–5, §4.11 C-4)

[XDND versions 3–5](https://wiki.freedesktop.org/Specifications/XDND/).
Advertise only on participating top-levels. One drag per connection. Ignore
competing enters until Leave, completion or cancellation. The source must
wait for Status before another Position or Drop. Keep one Position during
type discovery. Cancel a pipelined second position or premature Drop.
A peer is an untrusted reply address from a decoded synthetic ClientMessage.
It never grants a handle, activation, arbitrary property access or SendEvent.

The session supplies the current presentation for the indicated live handle.
Drive queued inputs before issuing requests, and repair on every presentation.
Cancel on abandonment, peer loss or hover timeout. A pending conversion is
handled separately by a scoped selection reader. Continue driving replies
during conversion. An error for a request to the source ends that drag only
(`Client.State.receivePeers`). Every other matched error closes the connection.
-/

namespace LeanGtk.X11.XdndPeer
open Bytes Wire
variable {lim : Limits} {μ : Type}

/-- All names must resolve distinctly before advertising XDND. -/
structure Names where
  aware : UInt32
  enter : UInt32
  typeList : UInt32
  position : UInt32
  status : UInt32
  leave : UInt32
  drop : UInt32
  finished : UInt32
  selection : UInt32
  copy : UInt32
  uri : UInt32

/-- Resolve from the existing per-connection cache, with no numeric defaults. -/
def resolve (cache : Atoms.Cache lim) : Option Names := do
  let ids ← Xdnd.names.mapM cache.lookup
  guard (ids.all (· > 68) && decide ids.Nodup)
  let [a,b,c,d,e,f,g,h,i,j,k] := ids | none
  return ⟨a,b,c,d,e,f,g,h,i,j,k⟩

/-- Submit this through ordinary Client.issue with the live window handle.
Only a committed advertisement enables the peer path. -/
def advertise (cache : Atoms.Cache lim) (h : Ids.Handle) (enabled := true) :
    Result WindowRequest := do
  let some a := resolve cache | throw (.notFound "XDND atoms")
  if h.kind != .window then throw (.invalidArgument "XDND receiver must be a window")
  if !enabled then return .deleteProperty h.id a.aware
  return .changeProperty 0 h.id a.aware 4 32 (Fields.w32 5)

/-- One untrusted destination. Retain the actual synthetic Enter and resolved
local generation as proof, never the input stream. -/
structure Address (lim : Limits) where
  private mk ::
  window : Ids.Handle
  serial : Nat
  source : UInt32
  version : Nat
  names : Names
  origin : ∃ r next e seq, ∃ ids : Ids.State lim, ∃ flags a b c,
    ServerEvent.read lim r = .ok (e,next) ∧ e.sent = true ∧
    e.data = .clientMessage window.id names.enter (.words source flags a b c) ∧
    Client.eventSerial seq e = some serial ∧ ids.window? window.id serial = some window ∧
    version = (flags >>> 24).toNat

/-- The only four requests issuable on the peer path. -/
inductive Action where
  | readTypes
  | translate (x y : Int16)
  | status (accept : Bool)
  | finished (success : Bool)
  deriving DecidableEq, Repr

private def message (a : Address lim) (kind flags word2 word4 : UInt32) : Sequence.Operation :=
  let bytes := ((Writer.empty 32).u8 33 |>.u8 32 |>.zeros 2 |>.u32le a.source
    |>.u32le kind |>.u32le a.window.id |>.u32le flags |>.u32le word2 |>.zeros 4 |>.u32le word4).bytes
  .window (.sendEvent false a.source 0 bytes)

/-- Four-byte ATOM entries within one complete display reply. -/
def typeLimit (lim : Limits) : Nat := min 0xffffffff (min lim.eventQueue ((lim.displayReply-32)/4))

/-- Non-deleting type probe, selected root translation or nonpropagating
fixed messages. Versions before 5 reserve all Finished result words. -/
def Action.operation (a : Address lim) (root : UInt32) : Action → Sequence.Operation
  | .readTypes => .window (.getProperty false a.source a.names.typeList 4 0 (typeLimit lim).toUInt32)
  | .translate x y => .window (.translateCoordinates root a.window.id x y)
  | .status ok => message a a.names.status (if ok then 3 else 2) 0 (if ok then a.names.copy else 0)
  | .finished ok =>
    let done := a.version == 5 && ok
    message a a.names.finished (if done then 1 else 0) (if done then a.names.copy else 0) 0

/-- Only a complete ATOM/32 property with no sentinel entries may extend
the advertised types. Oversized, missing and partial replies fail closed. -/
def offersFiles (lim : Limits) (uri : UInt32) (reply : ReplyData) : Bool := Id.run do
  let .property 32 4 0 bytes := reply | return false
  if bytes.size % 4 != 0 || bytes.size > typeLimit lim * 4 then return false
  let mut found := false
  let mut r := Reader.ofBytes bytes
  for _ in [:bytes.size/4] do
    let .ok (atom,next) := r.u32le | return false
    if atom == 0 then return false
    if atom == uri then found := true
    r := next
  return found

private structure Motion where
  x : Int16
  y : Int16
  time : UInt32
  copy : Bool

private inductive Stage where
  | enter (types : Xdnd.Types)
  | action (op : Action)
  | types (serial : Nat)
  | typesReady (files : Bool)
  | idle
  | translating (serial : Nat)
  | translated (point : Option (Int16 × Int16))
  | drop (time : UInt32)
  | converting (ticket : Xdnd.Request)

/-- A conversion is witnessed by an earlier accepted Drop. The model message
type need not be stored in the client between driver calls. -/
def Origin (lim : Limits) (r : Xdnd.Request) : Prop :=
  ∃ (ν : Type) (c : Xdnd.Context ν lim), ∃ s e,
    Xdnd.Started c s e r ∧ (Xdnd.step c s e).reply = .convert r

private def Pending (lim : Limits) (s : Xdnd.State) : Prop :=
  ∀ r, s.phase = .waiting r → Origin lim r

private theorem pending_step (c : Xdnd.Context μ lim) (s : Xdnd.State) (e : Xdnd.Input)
    (old : Pending lim s) : Pending lim (Xdnd.step c s e).state := by
  intro r waiting
  by_cases same : s.phase = .waiting r
  · exact old r same
  exact ⟨μ,c,s,e,Xdnd.began c s e r same waiting⟩

private structure Drag (lim : Limits) where
  address : Address lim
  stage : Stage
  receiver : Xdnd.State
  pending : Pending lim receiver
  motion : Option Motion := none
  lower : Nat
  statusSerial : Option Nat := none

/-- Enabled handles are a subset of live window generations. The only
per-drag storage is one offer, motion, receiver and protocol continuation. -/
structure State (lim : Limits) where
  private mk ::
  private enabled : List (Ids.Handle × Nat)
  private active : Option (Drag lim)
  private generation : Nat
  private few : enabled.length ≤ lim.eventQueue

/-- No advertisements, offers or peer authority. -/
def State.empty : State lim := ⟨[],none,0,Nat.zero_le _⟩

/-- The windows at which a drag may arrive. -/
def State.targets (s : State lim) : Nat := s.enabled.length

theorem State.targets_le (s : State lim) : s.targets ≤ lim.eventQueue := s.few

/-- Target of the current offer, including its allocation birth. -/
def State.window? (s : State lim) : Option Ids.Handle :=
  s.active.map (·.address.window)

/-- The session must begin a scoped conversion only for this ticket. -/
def State.request? (s : State lim) : Option Xdnd.Request := do
  let t ← s.active
  let .converting r := t.stage | none
  return r

/-- Abandon the current exchange while retaining advertisements and the
generation counter. Pending wire replies can no longer advance it. -/
def State.cancel (s : State lim) : State lim := {s with active := none}

/-- An error for a request to this window ends the drag that came from it. Advertisements and
drags of other programs stay. -/
def State.leave (s : State lim) (source : UInt32) : State lim :=
  {s with active := s.active.filter (·.address.source != source)}

private def State.remove (s : State lim) (id : UInt32) : State lim :=
  {s with enabled := s.enabled.filter (·.1.id != id),few := Nat.le_trans (List.length_filter_le ..) s.few
          active := s.active.filter (·.address.window.id != id)}

/-- Observe only the actual operation committed after barrier substitution.
Retiring an ancestor invalidates both advertisements and pending transfers. -/
def State.issued (s : State lim) (ids : Ids.State lim) (cache : Atoms.Cache lim)
    (serial : Nat) (op : Sequence.Operation) : State lim := Id.run do
  match op with
  | .window (.destroyWindow _) =>
    return {s with enabled := s.enabled.filter (fun p => ids.live p.1)
                   few := Nat.le_trans (List.length_filter_le ..) s.few
                   active := s.active.filter (fun t => ids.live t.address.window)}
  | .window (.unmapWindow id) =>
    if s.window?.any (·.id == id) then return s.cancel
  | .window (.deleteProperty id prop) =>
    if cache.lookup "XdndAware".toUTF8 == some prop then return s.remove id
  | .window (.changeProperty mode id prop ty format bytes) =>
    if cache.lookup "XdndAware".toUTF8 != some prop then return s
    let fresh := s.remove id
    if mode != 0 || ty != 4 || format != 32 || bytes != Fields.w32 5 ||
        (resolve cache).isNone then return fresh
    let some h := ids.window? id serial | return fresh
    -- Every one of them is a window of its own, and the table of resources has no more.
    if room : fresh.enabled.length + 1 ≤ lim.eventQueue then
      return {fresh with enabled := (h,serial) :: fresh.enabled,few := room}
    else return fresh
  | _ => pure ()
  return s

private def Drag.update (t : Drag lim) (serial : Nat) (kind flags a b c : UInt32) :
    Option (Drag lim) := Id.run do
  let names := t.address.names
  if serial < t.lower then return some t
  -- A source may abandon the hover without waiting for Status. A Leave
  -- already in flight can predate that request, unlike the next Position
  -- or Drop. Even a malformed Leave revokes this exact pair.
  if kind == names.leave then return none
  if t.statusSerial.any (serial < ·) then return some t
  match t.stage with
  | .drop .. | .converting .. | .action (.finished _) => return some t
  | _ => pure ()
  if kind == names.position then
    if flags != 0 || t.motion.isSome then return none
    let m : Motion := ⟨(a >>> 16).toUInt16.toInt16,a.toUInt16.toInt16,b,c == names.copy⟩
    return some {t with motion := some m,lower := serial}
  if kind == names.drop then
    let .idle := t.stage | return none
    let some _ := t.statusSerial | return none
    if flags != 0 || b != 0 || c != 0 || t.motion.isSome then return none
    return some {t with stage := .drop a,lower := serial}
  return some t

/-- Only a decoded 32-bit synthetic message at a currently advertised window
can start a drag. Bind source and target together until cancellation. -/
def State.observe (s : State lim) (info : Setup.Info) (ids : Ids.State lim)
    (cache : Atoms.Cache lim) (seq : Sequence.State) (e : ServerEvent) {r next : Reader}
    (decoded : ServerEvent.read lim r = .ok (e,next)) : State lim := Id.run do
  if s.enabled.isEmpty then return s
  if sent : e.sent = true then
    match data : e.data with
    | .clientMessage w kind (.words source flags a b c) =>
      match serial : Client.eventSerial seq e with
      | none => return s
      | some n =>
        match found : ids.window? w n with
        | none => return s
        | some h =>
          if let some t := s.active then
            if h != t.address.window || source != t.address.source then return s
            return {s with active := t.update n kind flags a b c}
          let some first := s.enabled.lookup h | return s
          if n < first || !SelectionPeer.foreign info ids.grant source then return s
          let some names := resolve cache | return s
          if ty : kind = names.enter then
            let version := (flags >>> 24).toNat
            if version < 3 || version > 5 || (flags &&& 0xfffffe) != 0 ||
                a == 0 || (b == 0 && c != 0) || ((flags &&& 1) != 0 && c == 0) then return s
            let types : Xdnd.Types := if [a,b,c].contains names.uri then .files
              else if flags &&& 1 != 0 then .query else .absent
            have eq := (ids.window_ok _ _ _ found).2.1
            let address : Address lim := ⟨h,n,source,version,names,r,next,e,seq,ids,flags,a,b,c,
              decoded,sent,by rw [eq,← ty]; exact data,serial,by rw [eq]; exact found,rfl⟩
            let t : Drag lim :=
              { address,stage := .enter types,lower := n,receiver := {generation := s.generation}
                pending := by intro r h; contradiction }
            return {s with active := some t,generation := s.generation+1}
          return s
    | _ => return s
  return s

/-- Correlate by absolute request serial and expected reply. The child XID
is intentionally ignored. Hit testing uses the actual presentation. -/
def State.delivered (s : State lim) (d : Sequence.Delivery) {seq : Sequence.State}
    {r next : Reader} (_decoded : seq.read lim r = .ok (d,next)) : State lim := Id.run do
  let .reply reply := d.response | return .empty
  let some t := s.active | return s
  match t.stage with
  | .types n =>
    if n == d.state.acknowledged && d.entry.reply == some .getProperty then
      let files := offersFiles lim t.address.names.uri reply.data
      return {s with active := some {t with stage := .typesReady files}}
  | .translating n =>
    if n == d.state.acknowledged && d.entry.reply == some .translateCoordinates then
      let .translated same _ x y := reply.data | return s.cancel
      let point := if same then some (x,y) else none
      return {s with active := some {t with stage := .translated point}}
  | _ => pure ()
  return s

/-- A single outbound operation. Commit after only if this exact operation
was issued without substitution by a synchronization request. -/
structure Step (lim : Limits) where
  address : Address lim
  action : Action
  after : State lim

/-- The destination is always taken from the current lease, with no caller
argument for peer ID, property, coordinates, event bytes or action. -/
def State.step? (s : State lim) (serial : Nat) : Option (Step lim) := do
  let t ← s.active
  let op ← match t.stage with
    | .action a => some a
    | .idle => do
      let m ← t.motion
      some (.translate m.x m.y)
    | _ => none
  let change := fun stage => {s with active := some {t with stage}}
  return ⟨t.address,op,match op with
    | .readTypes => change (.types serial)
    | .translate .. => change (.translating serial)
    | .status _ => {s with active := some {t with stage := .idle,motion := none,statusSerial := some serial}}
    | .finished _ => s.cancel⟩

/-- Progress a queued wire message, recheck the current presentation, or
finish an existing selection ticket. No fabricated Enter or Position input. -/
inductive Drive where
  | next
  | repair
  | failed (r : Xdnd.Request)
  | selection (r : Xdnd.Request) (owner : UInt32) (bytes : ByteArray)

/-- Pair any delivered file list with this successor exactly once. A
nonempty request? in the new state is the selection adapter's work item. -/
structure Update (lim : Limits) where
  state : State lim
  delivery : Option (FileDrop.Drop lim) := none

private def Drag.input (t : Drag lim) (toPoint : Int16 → Int16 → Option Point)
    (command : Drive) : Option Xdnd.Input := do
  match command with
  | .next =>
    match t.stage with
    | .enter types => return .enter t.address.source t.address.version types
    | .typesReady files =>
      let .tracking (some o) := t.receiver.phase | none
      return .types o.peer files
    | .translated coords =>
      let m ← t.motion
      return .position t.address.source m.time (coords.bind fun (x,y) => toPoint x y) m.copy
    | .drop time => return .drop t.address.source time
    | _ => none
  | .repair =>
    match t.stage with
    | .enter .. | .action (.finished _) => none
    | _ => return .repair
  | .failed r =>
    let .converting ticket := t.stage | none
    guard (ticket == r)
    return .failed r
  | .selection r owner bytes =>
    let .converting ticket := t.stage | none
    guard (ticket == r)
    return .selection r owner bytes

/-- One receiver transition using current scale, viewport, hit policy and
owner generations. None means no matching work. Supply .repair whenever
presentation changes and before committing a deferred status request. -/
def State.drive (s : State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (command : Drive) : Option (Update lim) := do
  let t ← s.active
  guard (t.address.window == ctx.address.window)
  let event ← t.input toPoint command
  let out := Xdnd.step ctx t.receiver event
  let stage := match out.reply with
    | .readTypes _ => Stage.action .readTypes
    | .status _ ok => .action (.status ok)
    | .finished _ ok => .action (.finished ok)
    | .convert r => .converting r
    | .none =>
      match command, t.stage, out.state.phase with
      | .repair, .action (.status _), .tracking (some o) => .action (.status o.accepted.isSome)
      | .repair, _, _ => t.stage
      | _, _, _ => .idle
  let next := {t with stage,receiver := out.state,pending := pending_step ctx _ event t.pending}
  let after := match out.state.phase, stage with
    | .tracking none, .action (.finished _) => some next
    | .tracking none, _ => none
    | _, _ => some next
  return ⟨{s with active := after},out.delivery⟩

/-- Every file delivery in the wire driver is the verified completion of
a ticket introduced by an earlier, accepted explicit Drop. -/
theorem State.drive_completed (s : State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (command : Drive)
    (u : Update lim) (d : FileDrop.Drop lim) (h : s.drive ctx toPoint command = some u)
    (delivered : u.delivery = some d) :
    ∃ before e r, Xdnd.Delivered ctx before e d r ∧ Origin lim r := by
  simp only [drive,bind,Option.bind,pure] at h
  split at h <;> try contradiction
  rename_i t _
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i e _
  cases h
  obtain ⟨r,done⟩ := Xdnd.completed ctx t.receiver e d delivered
  exact ⟨t.receiver,e,r,done,t.pending r done.1⟩

/-- A presentation repair can revise the pending reply, but it
cannot supply the selection bytes required by a delivery. -/
theorem State.repair_empty (s : State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (u : Update lim)
    (ok : s.drive ctx toPoint .repair = some u) : u.delivery = none := by
  cases sent : u.delivery with
  | none => rfl
  | some d =>
    simp only [drive,bind,Option.bind,pure] at ok
    split at ok <;> try contradiction
    rename_i t _
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i e input
    cases ok
    obtain ⟨r,_,_,_,⟨bytes,rfl,_⟩,_⟩ := Xdnd.completed ctx t.receiver e d sent
    simp only [Drag.input,pure] at input
    split at input <;> cases input

namespace State

/-! ## Reply serials (review/PLAN.md §8a)

The advertisement serial, motion lower bound and last status serial
constrain incoming events. Only the two queries below wait for replies. -/

private def waiting (t : Drag lim) : Option Nat :=
  match t.stage with
  | .types n | .translating n => some n
  | _ => none

/-- Absolute serial of the current type probe or coordinate translation. -/
def Claims (s : State lim) (n : Nat) : Prop := s.active.bind waiting = some n

variable {s : State lim} {n : Nat}

/-- No replies are awaited before a request is sent. -/
theorem empty_no_claim (n : Nat) : ¬ (empty (lim := lim)).Claims n := by
  intro h
  contradiction

/-- Cancellation clears every pending reply claim. -/
theorem cancel_no_claim : ¬ s.cancel.Claims n := by
  intro h
  contradiction

private theorem filter_claim {f : Drag lim → Bool} :
    (s.active.filter f).bind waiting = some n → s.Claims n := by
  cases h : s.active <;> simp only [Claims,h,Option.filter]
  · exact id
  split
  · exact id
  · exact nofun

/-- Peer loss never adds a serial to the active drag. -/
theorem claims_leave {source} : (s.leave source).Claims n → s.Claims n :=
  filter_claim

private theorem claims_remove {id} : (s.remove id).Claims n → s.Claims n :=
  filter_claim

/-- Advertisement changes and window destruction cannot start a query. -/
theorem claims_issued {ids cache serial op} :
    (s.issued ids cache serial op).Claims n → s.Claims n := by
  simp only [issued,Id.run,pure]
  repeat' split
  all_goals first
    | exact id
    | exact claims_remove
    | exact fun h => False.elim (cancel_no_claim h)
    | apply filter_claim

private theorem update_claim {t : Drag lim} {serial kind flags a b c} :
    (t.update serial kind flags a b c).bind waiting = some n → waiting t = some n := by
  simp only [Drag.update,Id.run,pure]
  repeat' split
  all_goals first | exact id | (intro h; contradiction)

/-- Decoding a message may queue a position or replace a drag, but does
not provide a reply serial for either type discovery or translation. -/
theorem claims_observe {info ids cache seq e r next}
    {decoded : ServerEvent.read lim r = .ok (e,next)} :
    (s.observe info ids cache seq e decoded).Claims n → s.Claims n := by
  simp only [observe,Id.run,pure]
  repeat' split
  all_goals try first | exact id | (intro h; contradiction)
  rename_i t active _
  simp only [Claims,active,Option.bind]
  exact update_claim

/-- Matched deliveries can retire an existing serial, never create one.
This includes invalid translations and transport errors. -/
theorem claims_delivered {d seq r next}
    {decoded : Sequence.State.read seq lim r = .ok (d,next)} :
    (s.delivered d decoded).Claims n → s.Claims n := by
  simp only [delivered,Id.run,pure]
  repeat' split
  all_goals first | exact id | (intro h; contradiction)

/-- A reply outside the active query cannot advance any stage. -/
theorem delivered_unclaimed {d : Sequence.Delivery} {seq : Sequence.State} {r next reply}
    (decoded : seq.read lim r = .ok (d,next)) (ok : d.response = .reply reply)
    (free : ¬ s.Claims d.state.acknowledged) : s.delivered d decoded = s := by
  simp only [delivered,ok,Id.run,pure]
  cases active : s.active with
  | none => rfl
  | some t =>
    simp only [Claims,active,Option.bind,waiting] at free
    cases stage : t.stage <;> simp only [stage] at free ⊢ <;> try rfl
    all_goals simp_all

/-- A committed query waits only on the serial assigned to that step.
A status or finished message leaves no such claim. -/
theorem claims_step_iff {serial step} (ok : s.step? serial = some step) :
    step.after.Claims n ↔ n = serial ∧
      (step.action = .readTypes ∨ ∃ x y, step.action = .translate x y) := by
  cases active : s.active <;> simp only [step?,active,bind,Option.bind,pure] at ok
  · contradiction
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals simp [Claims,waiting,cancel,eq_comm]

/-- Every outstanding serial is inherited or allocated by this very step. -/
theorem claims_step {serial step} (ok : s.step? serial = some step) :
    step.after.Claims n → s.Claims n ∨ n = serial :=
  fun h => .inr ((claims_step_iff ok).mp h).1

/-- A server error clears outstanding authority along with the drag. -/
theorem delivered_error {d : Sequence.Delivery} {seq : Sequence.State} {r next err}
    (decoded : seq.read lim r = .ok (d,next)) (bad : d.response = .error err) :
    s.delivered d decoded = empty := by simp only [delivered,bad,Id.run,pure]

/-- Each outstanding serial has an expected query kind. A response at
that serial and kind consumes the claim, including a translation that
cancels the drag. -/
theorem claim_retired (claim : s.Claims n) :
    ∃ kind, (kind = ReplyKind.getProperty ∨ kind = .translateCoordinates) ∧
      ∀ (d : Sequence.Delivery) {seq : Sequence.State} {r next}
        (decoded : seq.read lim r = .ok (d,next)), d.state.acknowledged = n →
        d.entry.reply = some kind → ∀ k, ¬ (s.delivered d decoded).Claims k := by
  cases active : s.active with
  | none => simp [Claims,active] at claim
  | some t =>
    cases stage : t.stage <;> simp [Claims,active,waiting,stage] at claim
    · refine ⟨.getProperty,.inl rfl,?_⟩
      intro d seq r next decoded ack reply k
      cases response : d.response <;>
        simp [delivered,response,active,stage,claim,ack,reply,Claims,waiting,empty]
    · refine ⟨.translateCoordinates,.inr rfl,?_⟩
      intro d seq r next decoded ack reply k
      cases response : d.response <;>
        simp [delivered,response,active,stage,claim,ack,reply,Claims,empty]
      split <;> simp [cancel,waiting]

/-- Receiving, repairing and completing a drop can schedule a query but
only a later committed write can assign its serial. -/
theorem claims_drive {ctx : Xdnd.Context μ lim} {toPoint command out}
    (ok : s.drive ctx toPoint command = some out) : out.state.Claims n → s.Claims n := by
  simp only [drive,bind,Option.bind,pure] at ok
  split at ok <;> try contradiction
  rename_i t active
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp only [Claims,active]
  repeat' split
  all_goals first | exact id | (intro h; contradiction)

end State

end LeanGtk.X11.XdndPeer

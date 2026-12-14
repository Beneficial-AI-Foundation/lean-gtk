import LeanGtk.Event.FileDrop
import LeanGtk.App.WindowRoster
import LeanGtk.Backend.X11.Ids

/-!
# Receiving local file drops (Plan.md §3.7, §4.10, §4.11 C-4)

[XDND protocol versions 3–5](https://wiki.freedesktop.org/Specifications/XDND/).
Use one receiver per top-level lifetime. Retain its generation counter across
resets. The wire adapter must check ClientMessage format, recipient, reserved
bits and bounded type lists, translate root positions to the current local
viewport, and identify each selection by a fresh requestor and property.
Only a complete format-8 text/uri-list conversion enters `selection`.

On every presentation use `repair`. Reset on unmap, peer loss, local
cancellation or teardown. While a conversion is pending, schedule a repair
at its deadline. Retire abandoned requestors and type queries. A matched
drop is protocol evidence, never an authenticated physical button release.
No activation is minted. Only copy is supported.
-/

namespace LeanGtk.X11.Xdnd

variable {μ : Type} {lim : Limits}

/-- Lazy discovery names for the XDND-specific wire adapter. -/
def names : List ByteArray :=
  ["XdndAware","XdndEnter","XdndTypeList","XdndPosition","XdndStatus","XdndLeave",
   "XdndDrop","XdndFinished","XdndSelection","XdndActionCopy","text/uri-list"].map String.toUTF8

/-- Bind both the application's top-level generation and the local XID generation. -/
structure Address where
  owner : WindowRoster.Owner
  window : Ids.Handle
  deriving DecidableEq, Repr

/-- Actual presented routing state and monotone host nanoseconds. -/
structure Context (μ : Type) (lim : Limits) where
  address : Address
  tree : Grab.Context μ lim
  accepts : DragDrop.Accept
  now : Nat
  timeout : Nat := 5000000000

/-- Lifetime of an enter, independent of wrapping X server timestamps. -/
structure Peer where
  address : Address
  source : UInt32
  version : Nat
  generation : Nat
  deriving DecidableEq, Repr

/-- The wire layer may recognize the URI type in the inline atom slots.
Otherwise request the full list only when XdndEnter sets the overflow bit. -/
inductive Types where
  | files | absent | query
  deriving DecidableEq, Repr

/-- The exact copy target and logical point most recently acknowledged. -/
structure Position where
  target : Lifecycle.Owner
  point : Point
  time : UInt32
  deriving DecidableEq, Repr

/-- Negotiation carries no file data. -/
structure Offer where
  peer : Peer
  types : Types
  accepted : Option Position := none
  deriving DecidableEq, Repr

/-- Pass this opaque transaction identity back with the completed selection.
Use the Drop timestamp for ConvertSelection. -/
structure Request where
  peer : Peer
  position : Position
  time : UInt32
  expires : Nat
  deriving DecidableEq, Repr

/-- The next position can replace a previous acceptance only before Drop. -/
inductive Phase where
  | tracking (offer : Option Offer)
  | waiting (request : Request)
  deriving DecidableEq, Repr

/-- Persist per top-level, including between distinct drags from one peer. -/
structure State where
  generation : Nat := 0
  phase : Phase := .tracking none
  deriving DecidableEq, Repr

/-- The typed wire boundary. A `none` position indicates failed translation
or an out-of-window cursor. Echo tickets only on correlated replies.
`sourceOwner` is the owner verified for the XdndSelection conversion. -/
inductive Input where
  | enter (source : UInt32) (version : Nat) (types : Types)
  | types (peer : Peer) (offersFiles : Bool)
  | position (source time : UInt32) (point : Option Point) (copy : Bool)
  | leave (source : UInt32)
  | drop (source time : UInt32)
  | selection (ticket : Request) (sourceOwner : UInt32) (bytes : ByteArray)
  | failed (ticket : Request)
  | cancel (peer : Peer)
  | reset
  | repair

/-- Only these intents may reach a scoped peer adapter. Status asks for
all moves with an empty suppression rectangle. Encode success and action
in Finished for version 5 only. Earlier versions use zero reserved words. -/
inductive Reply where
  | none
  | readTypes (peer : Peer)
  | status (peer : Peer) (copy : Bool)
  | convert (ticket : Request)
  | finished (peer : Peer) (success : Bool)
  deriving DecidableEq, Repr

/-- Consume the output exactly once. A drop belongs to the same address
as the ticket in the successful Finished reply. -/
structure Output (lim : Limits) where
  state : State
  reply : Reply := .none
  delivery : Option (FileDrop.Drop lim) := none

/-- Reject unresolved names, invalid XIDs and versions outside 3 through 5. -/
def Peer.supported (p : Peer) : Bool :=
  p.address.window.kind == .window && p.address.window.id != 0 &&
  p.source != 0 && p.source ≤ 0x1fffffff && p.source != p.address.window.id &&
  p.version ≥ 3 && p.version ≤ 5

/-- Recheck actual foremost geometry, clips, lifetime and file policy. -/
def Context.live (c : Context μ lim) (p : Position) : Bool :=
  FileDrop.targetAt c.tree c.accepts p.point == some p.target

/-- CurrentTime is insufficient for a correlated request. Compare nonzero
server timestamps modulo 2³² using the unambiguous half-range. -/
def ordered (position drop : UInt32) : Bool :=
  position != 0 && drop != 0 && drop - position < 0x80000000

/-- A conversion may survive only at the same address and target, within
its monotone host deadline. -/
def Context.valid (c : Context μ lim) (r : Request) : Bool :=
  r.peer.address == c.address && r.peer.supported && ordered r.position.time r.time &&
    c.now < r.expires && c.live r.position

private structure Metadata where
  generation : Nat
  offer : Option Offer := none
  reply : Reply := .none

private def negotiate (c : Context μ lim) (generation : Nat) (prior : Option Offer)
    (e : Input) : Metadata := Id.run do
  let idle : Metadata := {generation}
  if let .enter source version types := e then
    let peer : Peer := ⟨c.address,source,version,generation+1⟩
    if !peer.supported then return idle
    return ⟨generation+1,some ⟨peer,types,none⟩,if types == .query then .readTypes peer else .none⟩
  let some o := prior | return idle
  if o.peer.address != c.address || !o.peer.supported then return idle
  let o := {o with accepted := o.accepted.filter c.live}
  let keep : Metadata := {generation,offer := some o}
  match e with
  | .reset => return idle
  | .leave source => return if source == o.peer.source then idle else keep
  | .cancel p => return if p == o.peer then idle else keep
  | .types peer files =>
    if peer != o.peer || o.types != .query then return keep
    return {keep with offer := some {o with types := if files then .files else .absent}}
  | .position source time point copy =>
    if source != o.peer.source then return keep
    let accepted : Option Position := do
      guard (o.types == .files && copy && time != 0)
      let p ← point
      let target ← FileDrop.targetAt c.tree c.accepts p
      return ⟨target,p,time⟩
    return ⟨generation,some {o with accepted},.status o.peer accepted.isSome⟩
  | _ => return keep

private def idle (s : State) : State := {s with phase := .tracking none}

/-- Only this conjunction can promote a position to a conversion. -/
def Context.ready (c : Context μ lim) (o : Offer) (p : Position) (time : UInt32) : Bool :=
  o.peer.address == c.address && o.peer.supported && o.types == .files &&
    ordered p.time time && c.timeout > 0 && c.live p

private def release (c : Context μ lim) (s : State) (offer : Option Offer)
    (source time : UInt32) : Output lim :=
  match offer with
  | none => ⟨idle s,.none,none⟩
  | some o =>
    if o.peer.address != c.address || !o.peer.supported then ⟨idle s,.none,none⟩
    else if source != o.peer.source then ⟨s,.none,none⟩
    else match o.accepted with
      | none => ⟨idle s,.finished o.peer false,none⟩
      | some p =>
        if c.ready o p time then
          let req : Request := ⟨o.peer,p,time,c.now+c.timeout⟩
          ⟨{s with phase := .waiting req},.convert req,none⟩
        else ⟨idle s,.finished o.peer false,none⟩

private def aborts (r : Request) : Input → Bool
  | .reset => true
  | .leave source => source == r.peer.source
  | .cancel peer => peer == r.peer
  | .failed ticket => ticket == r
  | _ => false

private def receive (c : Context μ lim) (s : State) (r : Request) (e : Input) : Output lim :=
  let refuse : Output lim := ⟨idle s,.finished r.peer false,none⟩
  if r.peer.address != c.address then ⟨idle s,.none,none⟩
  else if !c.valid r || aborts r e then refuse
  else match e with
    | .selection ticket owner bytes =>
      if ticket != r then ⟨s,.none,none⟩
      else if owner != r.peer.source then refuse
      else match FileDrop.decode lim bytes with
        | .error _ => refuse
        | .ok data =>
          ⟨idle s,.finished r.peer true,some ⟨r.position.target,r.position.point,data⟩⟩
    | _ => ⟨s,.none,none⟩

/-- One bounded receive-only transition. A later enter cannot hijack an
outstanding conversion. An unmatched completion cannot populate another drop. -/
def step (c : Context μ lim) (s : State) (e : Input) : Output lim :=
  match s.phase with
  | .waiting r => receive c s r e
  | .tracking o =>
    match e with
    | .drop source time => release c s o source time
    | _ =>
      let m := negotiate c s.generation o e
      ⟨⟨m.generation,.tracking m.offer⟩,m.reply,none⟩


/-- A recorded drag must include a file offer, the last accepted position
and an explicit release at the current live target. -/
def Started (c : Context μ lim) (s : State) (e : Input) (r : Request) : Prop :=
  s.phase = .tracking (some ⟨r.peer,.files,some r.position⟩) ∧
  e = .drop r.peer.source r.time ∧ r.peer.address = c.address ∧
  r.peer.supported = true ∧ ordered r.position.time r.time = true ∧
  r.expires = c.now + c.timeout ∧
  DragDrop.front c.tree r.position.point = some r.position.target ∧
  c.accepts r.position.target .files = true

private theorem live_target (c : Context μ lim) (p : Position) (h : c.live p = true) :
    DragDrop.front c.tree p.point = some p.target ∧ c.accepts p.target .files = true :=
  DragDrop.targetAt_some _ _ _ _ _ (eq_of_beq h)

private theorem receive_waiting (c : Context μ lim) (s : State) (r : Request) (e : Input)
    (next : Request) (h : (receive c s r e).state.phase = .waiting next) :
    s.phase = .waiting next := by
  unfold receive at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · split at h
    · exact h
    split at h
    · contradiction
    split at h <;> contradiction
  · exact h

/-- Only the explicit drop transition can introduce a pending ticket.
It binds the accepted offer and requests conversion without disclosing files. -/
theorem began (c : Context μ lim) (s : State) (e : Input) (r : Request)
    (fresh : s.phase ≠ .waiting r) (h : (step c s e).state.phase = .waiting r) :
    Started c s e r ∧ (step c s e).reply = .convert r := by
  unfold step at h ⊢
  split at h
  · exact False.elim (fresh (receive_waiting _ _ _ _ _ h))
  rename_i o ho
  split at h
  · unfold release at h
    split at h
    · contradiction
    rename_i offer
    split at h
    · contradiction
    rename_i hv
    split at h
    · exact False.elim (fresh h)
    rename_i sourceEq
    split at h
    · contradiction
    rename_i p hp
    split at h
    · rename_i ready
      simp only [Context.ready,Bool.and_eq_true,beq_iff_eq] at ready
      simp only [Phase.waiting.injEq] at h
      subst r
      obtain ⟨⟨⟨⟨⟨address,supported⟩,types⟩,time⟩,_⟩,live⟩ := ready
      have target := live_target _ _ live
      constructor
      · simp only [Started,ho]
        cases offer
        simp_all
      · simp_all [release,Context.ready]
    · contradiction
  · contradiction


/-- A transition history from a fresh receiver. Each entry retains the
pre-state for stating the protocol check. No history is stored at runtime. -/
inductive Trace (μ : Type) (lim : Limits) :
    List (Context μ lim × State × Input) → State → Prop where
  | empty : Trace μ lim [] {}
  | step {past s} (c : Context μ lim) (e : Input) :
      Trace μ lim past s → Trace μ lim ((c,s,e) :: past) (Xdnd.step c s e).state

/-- Every outstanding conversion has an explicit live drop in the history. -/
theorem Trace.pending {past : List (Context μ lim × State × Input)} {s : State}
    (trace : Trace μ lim past s) (r : Request) (h : s.phase = .waiting r) :
    ∃ c before e, (c,before,e) ∈ past ∧ Started c before e r ∧
      (Xdnd.step c before e).reply = .convert r := by
  induction trace with
  | empty => contradiction
  | @step past prior c e _ ih =>
    by_cases old : prior.phase = .waiting r
    · obtain ⟨a,b,event,mem,started⟩ := ih old
      exact ⟨a,b,event,List.mem_cons_of_mem _ mem,started⟩
    · exact ⟨c,prior,e,List.mem_cons_self, began c prior e r old h⟩

/-- Completed selections consume the ticket and reproduce just the decoded
payload, at the originally accepted point and currently eligible owner. -/
def Delivered (c : Context μ lim) (s : State) (e : Input) (d : FileDrop.Drop lim)
    (r : Request) : Prop :=
  s.phase = .waiting r ∧ r.peer.address = c.address ∧ c.now < r.expires ∧
  (∃ bytes, e = .selection r r.peer.source bytes ∧ bytes.size ≤ lim.clipboard ∧
    FileDrop.decode lim bytes = .ok d.payload) ∧
  d.target = r.position.target ∧ d.position = r.position.point ∧
  DragDrop.front c.tree d.position = some d.target ∧ c.accepts d.target .files = true ∧
  (step c s e).state.phase = .tracking none ∧ (step c s e).reply = .finished r.peer true

private theorem decoded {bytes : ByteArray} {data : FileDrop.Payload lim}
    (h : FileDrop.decode lim bytes = .ok data) : bytes.size ≤ lim.clipboard := by
  unfold FileDrop.decode at h
  by_cases bound : bytes.size ≤ lim.clipboard
  · exact bound
  · simp [Limits.check, Limits.get, bound, bind, Except.bind] at h

/-- Even on an arbitrary receiver, delivery requires a matching ticket,
a live owner, verified source and complete bounded file list. -/
theorem completed (c : Context μ lim) (s : State) (e : Input) (d : FileDrop.Drop lim)
    (h : (step c s e).delivery = some d) : ∃ r, Delivered c s e d r := by
  unfold step at h
  split at h
  · rename_i r hr
    refine ⟨r,?_⟩
    unfold receive at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i valid
    split at h
    · split at h
      · contradiction
      rename_i ticket
      split at h
      · contradiction
      rename_i owner
      split at h
      · contradiction
      rename_i payload ok
      cases h
      have limit := decoded ok
      have hv := valid
      simp [Context.valid] at hv
      have target := live_target _ _ hv.1.2
      simp_all [Delivered,step,receive,aborts,idle]
    · contradiction
  · split at h
    · unfold release at h
      repeat first | split at h | contradiction
    · contradiction

/-- Losing the target, address, generation or deadline immediately clears
the pending conversion, even when a complete response arrived concurrently. -/
theorem stale (c : Context μ lim) (s : State) (r : Request) (e : Input)
    (waiting : s.phase = .waiting r) (invalid : c.valid r = false) :
    (step c s e).state.phase = .tracking none ∧ (step c s e).delivery = none := by
  simp [step,waiting,receive,invalid,idle]
  split <;> simp

end LeanGtk.X11.Xdnd

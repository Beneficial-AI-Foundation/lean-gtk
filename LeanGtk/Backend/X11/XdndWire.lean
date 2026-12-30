import LeanGtk.Backend.X11.Client
import LeanGtk.Backend.X11.SelectionWire

/-!
# XDND conversion on the shared X11 stream (Plan.md §3.7, §4.10, §4.11 C-4)

[XDND](https://wiki.freedesktop.org/Specifications/XDND/) and
[ICCCM selection transfers](https://www.x.org/releases/X11R7.7/doc/xorg-docs/icccm/icccm.html).

Client owns the sole negotiation receiver. Use a fresh unmapped InputOnly
window and a dedicated property for each conversion. Check XdndSelection
ownership before conversion and again after the complete direct or INCR
result. Neither check authenticates another X client or confers activation.
Only a matching ticket reaches the receiver's live target and URI decoder.

Use absolute monotone nanoseconds. A conversion has one deadline across
ownership checks and all chunks. Cancel a stalled hover independently.
Destroy and fence the requestor even on cancellation. Disconnect releases
all remaining resources on terminal loss.
-/

namespace LeanGtk.X11.XdndWire
open Wire
open Ids (Handle)
variable {lim : Limits} {μ : Type}

/-- Lazy discovery. The clipboard and XDND share the transport atoms only. -/
def names : List ByteArray :=
  Xdnd.names ++ ["TARGETS","INCR","_LEANGTK_XDND_DATA"].map String.toUTF8

private structure Binding where
  selection : Selection.Atoms
  property : UInt32

-- Reuse the checked UTF-8 byte stream decoder with its selection and target
-- IDs bound to XdndSelection and text/uri-list. No clipboard Board or
-- clipboard command is involved. TARGETS is never requested here.
private def binding (c : Client.State lim) : Option Binding := do
  let all ← names.mapM c.atoms.lookup
  guard (all.all (· > 68) && decide all.Nodup)
  let a ← XdndPeer.resolve c.atoms
  let targets ← c.atoms.lookup "TARGETS".toUTF8
  let incr ← c.atoms.lookup "INCR".toUTF8
  let data ← c.atoms.lookup "_LEANGTK_XDND_DATA".toUTF8
  return ⟨⟨a.selection,targets,a.uri,incr⟩,data⟩

private inductive Phase (lim : Limits) where
  | owner
  | create
  | convert (reader : Selection.Receiver lim)
  | read (reader : Selection.Receiver lim) (change : Selection.Change)
  | chunk (reader : Selection.Receiver lim)
  | verify (payload : Clipboard.Payload lim)
  | ready (owner : UInt32) (payload : Clipboard.Payload lim)
  | failed

private theorem erased {a b : List Handle} {n : Nat} (x : a.length ≤ n) (y : b.length ≤ n) (h : Handle) :
    (a.erase h).length ≤ n ∧ (b.erase h).length ≤ n :=
  ⟨Nat.le_trans (List.length_erase_le ..) x,Nat.le_trans (List.length_erase_le ..) y⟩

private def room (lim : Limits) (n : Nat) : Result (PLift (n ≤ lim.eventQueue)) :=
  if h : n ≤ lim.eventQueue then .ok ⟨h⟩ else .error (.limitExceeded .eventQueue n lim.eventQueue)

private def Phase.contents : Phase lim → List ByteArray
  | .convert r | .read r _ | .chunk r => [r.bytes]
  | .verify p | .ready _ p => [p.bytes]
  | _ => []

private theorem Phase.contents_few (p : Phase lim) :
    p.contents.length ≤ 1 ∧ ∀ b ∈ p.contents, b.size ≤ lim.clipboard := by
  cases p <;> simp [contents] <;> first | exact Selection.Receiver.bounded _ | exact Clipboard.Payload.bounded _

private structure Transfer (lim : Limits) where
  ticket : Xdnd.Request
  phase : Phase lim
  requestor : Option Handle := none
  serial : Option Nat := none

private inductive Cleanup where
  | destroy (h : Handle)
  | fence

/-- One at most partially assembled selection, independent of the clipboard
receiver. Advertisements follow live generation handles, never bare XIDs. -/
structure State (lim : Limits) where
  now : Nat := 0
  private wanted : List Handle := []
  private posted : List Handle := []
  private intern : Option Nat := none
  private hover : Option Nat := none
  private transfer : Option (Transfer lim) := none
  private cleanup : Option Cleanup := none
  private few : wanted.length ≤ lim.eventQueue ∧ posted.length ≤ lim.eventQueue := by simp

namespace State

/-- The windows that ask for files, or that still say so on the server. -/
def advertised (s : State lim) : Nat := s.wanted.length + s.posted.length

theorem advertised_le (s : State lim) : s.advertised ≤ 2*lim.eventQueue := by
  have := s.few
  unfold advertised
  omega

/-- The bytes of dropped files that are kept: one partial or complete list of names. -/
def contents (s : State lim) : List ByteArray := (s.transfer.map (·.phase.contents)).getD []

theorem contents_few (s : State lim) : s.contents.length ≤ 1 ∧ ∀ b ∈ s.contents, b.size ≤ lim.clipboard := by
  unfold contents
  cases s.transfer with
  | none => simp
  | some t => exact t.phase.contents_few

/-- Whether a mapped generation is configured to receive files. -/
def enabled (s : State lim) (h : Handle) := s.wanted.contains h

/-- Fresh unmapped ID, only for correlating replies and retirement. -/
def requestor? (s : State lim) : Option Handle := s.transfer.bind (·.requestor)

/-- Requestor still requiring DestroyWindow when the whole session begins
shutdown. A queued fence already follows a committed destruction. -/
def outstanding? (s : State lim) : Option Handle :=
  match s.cleanup with
  | some (.destroy h) => some h
  | _ => s.requestor?

/-- Earliest absolute deadline. Once a ticket has failed it needs a drive
transition to queue its negative Finished, with no further timer. -/
def deadline (s : State lim) : Option Nat :=
  match s.transfer with
  | none => s.hover
  | some t => match t.phase with
    | .failed => none
    | _ => some t.ticket.expires

private def retire (s : State lim) : State lim :=
  {s with transfer := none,cleanup := (s.requestor?.map Cleanup.destroy) <|> s.cleanup}

private def align (s : State lim) (c : Client.State lim) : State lim := Id.run do
  if c.closed then return {}
  let s := if s.transfer.any (fun t => c.xdnd.request? != some t.ticket) then s.retire else s
  if c.xdnd.window?.isNone || s.transfer.isSome then return {s with hover := none}
  return {s with hover := some (s.hover.getD (s.now + lim.activationWindow))}

/-- Advance without extending the deadline on partial progress. -/
def tick (s : State lim) (c : Client.State lim) (now : Nat) : State lim × Client.State lim :=
  let s := State.align {s with now := max s.now now} c
  match s.transfer with
  | some t =>
    if s.now ≥ t.ticket.expires then
      ({s with transfer := some {t with phase := .failed,serial := none}},c)
    else (s,c)
  | none =>
    if s.hover.any (· ≤ s.now) then ({s with hover := none},c.cancelXdnd) else (s,c)

private def abandon (s : State lim) (c : Client.State lim) (h : Handle) :
    State lim × Client.State lim :=
  let c := if c.xdnd.window? == some h then c.cancelXdnd else c
  (s.align c,c)

/-- Stop immediately on close, including before the queued DestroyWindow.
The advertisement disappears together with the target. -/
def revoke (s : State lim) (c : Client.State lim) (h : Handle) : State lim × Client.State lim :=
  State.abandon {s with wanted := s.wanted.erase h,posted := s.posted.erase h,few := erased s.few.1 s.few.2 h} c h

/-- Reserve the union of pending discoveries. A concurrent clipboard
transaction may still need to intern its remaining names. -/
def checkNames (c : Client.State lim) (both : Bool) : Result Unit := do
  let union := if both then (names ++ SelectionWire.names).eraseDups else names
  let missing := union.filter fun name => (c.atoms.lookup name).isNone
  lim.check .eventQueue (c.atoms.entries.length + missing.length)
  lim.check .displayReply (Atoms.nameBytes c.atoms.entries c.atoms.pending +
    missing.foldl (fun n b => n+b.size) 0)

/-- Any deferred atom work that can contend for clipboard cache space. -/
def discovering (s : State lim) (c : Client.State lim) : Bool :=
  s.intern.isSome || (!s.wanted.isEmpty && (binding c).isNone)

/-- Resolve desired advertisements lazily, coalescing repeated toggles.
Disable also revokes any offer before more wire data can be accepted. -/
def configure (s : State lim) (c : Client.State lim) (h : Handle)
    (on clipboardBusy : Bool) : Result (State lim × Client.State lim) := do
  if c.closed || h.kind != .window || !c.ids.live h then throw (.notFound "XDND window")
  if !on then
    return State.abandon {s with wanted := s.wanted.erase h,few := ⟨(erased s.few.1 s.few.2 h).1,s.few.2⟩} c h
  if s.enabled h then return (s,c)
  let ⟨room⟩ ← room lim (s.wanted.length+1)
  checkNames c clipboardBusy
  if names.all (fun name => (c.atoms.lookup name).isSome) && (binding c).isNone then
    throw (.protocol "X11" "invalid XDND atom bindings")
  return ({s with wanted := h :: s.wanted,few := ⟨room,s.few.2⟩},c)

private def resume (t : Transfer lim) (phase : Phase lim) : Transfer lim :=
  {t with phase,serial := none}

private def response (t : Transfer lim) (serial : Nat) (data : ReplyData) : Transfer lim := Id.run do
  if t.serial != some serial then return t
  match t.phase,data with
  | .owner,.selectionOwner id =>
    return resume t (if id == t.ticket.peer.source then .create else .failed)
  | .verify p,.selectionOwner id =>
    return resume t (if id == t.ticket.peer.source then .ready id p else .failed)
  | .read reader change,.property .. =>
    match reader.step reader.id change data with
    | .ok (.more next ..) => return {t with phase := .chunk next}
    | .ok (.done (.text payload) _) => return resume t (.verify payload)
    | _ => return resume t .failed
  | _,_ => return t

private def event (t : Transfer lim) (h : Handle) (n : Nat) (e : ServerEvent) :
    Transfer lim := Id.run do
  let some floor := t.serial | return t
  if n < floor || t.requestor != some h then return t
  match t.phase,e.data with
  | .convert r,.selectionNotify time _ selection target property =>
    if time != t.ticket.time || selection != r.atoms.clipboard || target != r.atoms.utf8 then return t
    if property == 0 then return resume t .failed
    if !e.sent || property != r.id.property then return t
    return resume t (.read r .notify)
  | .chunk r,.property _ prop _ false =>
    if e.sent || prop != r.id.property then return t
    return resume t (.read r .chunk)
  | _,_ => return t

/-- Observe the Client.receive result once. Never replay transfer traffic
from a keyboard refresh. Correlate replies by absolute request serial. -/
def receive (s : State lim) (c : Client.State lim) (msg : Client.Message) :
    Result (State lim × Client.State lim) := do
  let c := if c.xdnd.window?.any (fun h => !s.enabled h) then c.cancelXdnd else c
  let s := s.align c
  match msg with
  | .response d =>
    let n := d.state.acknowledged
    let .reply r := d.response | return ({},c)
    if let .atom _ := r.data then
      if !s.wanted.isEmpty && names.all (fun name => (c.atoms.lookup name).isSome) &&
          (binding c).isNone then throw (.protocol "X11" "invalid XDND atom mapping")
    if s.intern == some n then
      let .atom id := r.data | throw (.protocol "X11" "expected XDND atom")
      if id ≤ 68 then throw (.protocol "X11" "invalid XDND atom")
    let intern := s.intern.filter (· != n)
    return ({s with intern,transfer := s.transfer.map (fun t => response t n r.data)},c)
  | .window h n e =>
    return ({s with transfer := s.transfer.map (fun t => event t h n e)},c)
  | _ => return (s,c)

end State

/-- A driver transition is committed together with the enclosed Client
transition. Keep it only when the current model accepts its delivery. -/
structure Update (c : Client.State lim) (ctx : Xdnd.Context μ lim) where
  state : State lim
  client : Client.State lim
  delivery : Option (FileDrop.Drop lim)
  applied : ∃ toPoint cmd, c.driveXdnd ctx toPoint cmd = some (client,delivery)

/-- Complete file data has an explicit earlier accepted Drop, matching
ticket, verified URI bytes, monotone deadline and current live target. -/
theorem Update.completed {c : Client.State lim} {ctx : Xdnd.Context μ lim}
    (out : Update c ctx) (d : FileDrop.Drop lim) (h : out.delivery = some d) :
    ∃ before e r, Xdnd.Delivered ctx before e d r ∧ XdndPeer.Origin lim r := by
  obtain ⟨toPoint,cmd,ok⟩ := out.applied
  rw [h] at ok
  exact c.driveXdnd_completed _ _ toPoint cmd d ok

private def State.command (s : State lim) (c : Client.State lim) (repair : Bool) :
    XdndPeer.Drive := Id.run do
  if repair then return .repair
  if let some t := s.transfer then
    match t.phase with
    | .ready owner payload => return .selection t.ticket owner payload.bytes
    | .failed => return .failed t.ticket
    | .create =>
      if s.cleanup.isNone && !(c.ids.create c.seq.next .window).isOk then return .failed t.ticket
    | _ => pure ()
  return .next

/-- One step against the current presented tree. An empty result means
wait for a packet, a poll or a new presentation. Repeat normal drives
after receiving a packet. Repairs run only on presentation changes. -/
def State.drive (s : State lim) (c : Client.State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (repair : Bool) : Option (Update c ctx) := do
  guard (s.enabled ctx.address.window && ctx.now == s.now)
  let cmd := s.command c repair
  match applied : c.driveXdnd ctx toPoint cmd with
  | none => none
  | some (client,delivery) =>
    let s := s.align client
    let next := match client.xdnd.request? with
      | some ticket =>
        if s.transfer.isSome then s else
          {s with transfer := some ⟨ticket,.owner,none,none⟩,hover := none}
      | none =>
        if !repair && client.xdnd.window?.isSome then
          {s with hover := some (s.now+lim.activationWindow)}
        else s
    return ⟨next,client,delivery,toPoint,cmd,applied⟩

/-- Repair takes precedence even over a ready selection. -/
theorem State.repair_empty (s : State lim) (c : Client.State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (out : Update c ctx)
    (ok : s.drive c ctx toPoint true = some out) : out.delivery = none := by
  simp only [drive,bind,Option.bind,pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i call
  cases ok
  simp only [Client.State.driveXdnd,bind,Option.bind,pure] at call
  split at call <;> try contradiction
  split at call <;> try contradiction
  rename_i u got
  cases call
  exact c.xdnd.repair_empty ctx toPoint u got

private structure Plan (lim : Limits) where
  request : WindowRequest
  auth : List Handle
  commit : Client.Write lim → Result (State lim)

private def advertise (s : State lim) (c : Client.State lim) : Option (Plan lim) := do
  if let some h := s.posted.find? (fun h => !s.enabled h) then
    let op ← (XdndPeer.advertise c.atoms h false).toOption
    return ⟨op,[h],fun _ => .ok {s with posted := s.posted.erase h,few := ⟨s.few.1,(erased s.few.1 s.few.2 h).2⟩}⟩
  let h ← s.wanted.find? fun h => !s.posted.contains h
  guard s.intern.isNone
  if let some name := names.find? fun name => (c.atoms.lookup name).isNone then
    return ⟨.internAtom false name,[],fun w => .ok {s with intern := some w.out.sent.serial}⟩
  let _ ← binding c
  let op ← (XdndPeer.advertise c.atoms h).toOption
  -- Each window in `posted` is wanted, and this one is not among them, so there is room.
  if room : s.posted.length + 1 ≤ lim.eventQueue then
    return ⟨op,[h],fun _ => .ok {s with posted := h :: s.posted,few := ⟨s.few.1,room⟩}⟩
  else none

private def plan (s : State lim) (c : Client.State lim) (allowCreate : Bool) :
    Option (Plan lim) := do
  match s.cleanup with
  | some (.destroy h) =>
    return ⟨.destroyWindow h.id,[h],fun _ => .ok {s with cleanup := some .fence}⟩
  | some .fence => return ⟨.getInputFocus,[],fun _ => .ok {s with cleanup := none}⟩
  | none => pure ()
  let some t := s.transfer | return ← advertise s c
  if t.serial.isSome then return ← advertise s c
  let a ← binding c
  let wait := fun w : Client.Write lim =>
    Except.ok (ε := Error) {s with transfer := some {t with serial := some w.out.sent.serial}}
  match t.phase with
  | .owner | .verify .. => return ⟨.getSelectionOwner a.selection.clipboard,[],wait⟩
  | .create =>
    guard (allowCreate && (c.ids.create c.seq.next .window).isOk)
    let op := WindowRequest.createWindow 0 0 c.choice.screen.root 0 0 1 1 0 2 0
      (.ofList 0x800 [0x400000])
    return ⟨op,[],fun w => do
      let some h := w.created | throw (.protocol "X11" "missing XDND requestor")
      let reader ← Selection.Receiver.start lim a.selection ⟨.clipboard,.utf8,h.id,a.property⟩
      return {s with transfer := some {t with phase := .convert reader,requestor := some h}}⟩
  | .convert r =>
    let h ← t.requestor
    return ⟨.convertSelection h.id a.selection.clipboard a.selection.utf8
      r.id.property t.ticket.time,[h],wait⟩
  | .read r _ =>
    let h ← t.requestor
    let words := min 0xffffffff (min ((lim.displayReply - 32) / 4)
      ((max 4 lim.clipboard + 3) / 4))
    return ⟨.getProperty true h.id r.id.property 0 0 words.toUInt32,[h],wait⟩
  | _ => advertise s c

/-- Each submitted packet is either a resource-checked ordinary operation
or the exact scoped next XDND peer request. -/
def Submitted (c next : Client.State lim) (sent : Sequence.Sent) : Prop :=
  (∃ op auth w, c.issue (.window op) auth 0 = .ok (some w) ∧ next = w.state ∧ sent = w.out.sent) ∨
  (∃ w, c.issueXdnd 0 = .ok (some w) ∧ next = w.state ∧ sent = w.sent)

/-- Commit only on queueing this entire packet. -/
structure Write (c : Client.State lim) where
  state : State lim
  client : Client.State lim
  sent : Sequence.Sent
  submitted : Submitted c client sent

/-- A barrier suspends this stream as well as ordinary and clipboard traffic. -/
def State.writable (s : State lim) (c : Client.State lim) (allowCreate : Bool) : Bool :=
  !c.closed && !c.seq.locked && c.seq.count < Sequence.capacity lim &&
    ((c.xdnd.step? c.seq.next).isSome || (plan s c allowCreate).isSome)

/-- Prefer peer responses. All other operations, including property deletion
and requestor creation, are local and use the ordinary resource guard. -/
def State.poll (s : State lim) (c : Client.State lim) (allowCreate : Bool) :
    Result (Option (Write c)) := do
  if !s.writable c allowCreate then return none
  match issued : c.issueXdnd 0 with
  | .error err => throw err
  | .ok (some w) =>
    return some ⟨s.align w.state,w.state,w.sent,.inr ⟨w,issued,rfl,rfl⟩⟩
  | .ok none =>
    let some job := plan s c allowCreate | return none
    match issued : c.issue (.window job.request) job.auth 0 with
    | .error err => throw err
    | .ok none => return none
    | .ok (some w) =>
      let state ← if w.retry then pure s else job.commit w
      return some ⟨state,w.state,w.out.sent,.inl ⟨_,_,w,issued,rfl,rfl⟩⟩

/-- Both paths occupy one absolute serial within the shared budget. -/
theorem Write.checked {c : Client.State lim} (w : Write c) :
    w.sent.serial = c.seq.next ∧ w.client.seq = w.sent.state ∧
    w.client.seq.count ≤ lim.eventQueue ∧
    w.client.seq.pending = c.seq.pending ++ [w.sent.entry] := by
  rcases w.submitted with ⟨op,auth,a,h,client,sent⟩ | ⟨a,h,client,sent⟩
  · obtain ⟨_,ok,seq,_⟩ := c.issue_ok _ _ _ _ h
    obtain ⟨enqueue,serial,_⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ ok
    obtain ⟨_,pending,_,_,bound,_⟩ := Sequence.State.issue_ok enqueue
    rw [client,seq,sent]
    exact ⟨serial,rfl,bound,pending⟩
  · obtain ⟨_,_,seq,_,_,_,_,ok,_⟩ := c.issueXdnd_ok _ _ h
    obtain ⟨serial,pending,_,_,bound,_⟩ := Sequence.State.issue_ok ok
    rw [client,seq,sent]
    exact ⟨serial,rfl,bound,pending⟩

/-! ## Drop-free application profiles -/

/-- No registration requested and no conversion in progress. A previously
posted property or abandoned requestor may still need removal. -/
def State.passive (s : State lim) : Bool := s.wanted.isEmpty && s.transfer.isNone

private def rejecting : XdndPeer.Action → Bool
  | .status false | .finished false => true
  | .status true | .finished true | .readTypes | .translate .. => false

/-- Check both possible sources before polling. A deferred ordinary job
can run even when the peer path returned no packet. Keep negative replies,
property withdrawal, requestor destruction and synchronization available. -/
def State.maintenance (s : State lim) (c : Client.State lim) : Bool :=
  (s.passive || s.cleanup.isSome) &&
    (c.xdnd.step? c.seq.next).all (fun step => rejecting step.action)

/-- A typed witness for each permitted cleanup packet, including forced
synchronization retries at the shared serial boundary. -/
def MaintenanceWrite (c next : Client.State lim) (sent : Sequence.Sent) : Prop :=
  (∃ op auth w, c.issue (.window op) auth 0 = .ok (some w) ∧ next = w.state ∧
    sent = w.out.sent ∧ (op = .getInputFocus ∨ (∃ h, op = .destroyWindow h) ∨
      ∃ h prop, op = .deleteProperty h prop)) ∨
  ∃ w step, c.issueXdnd 0 = .ok (some w) ∧ next = w.state ∧ sent = w.sent ∧
    c.xdnd.step? c.seq.next = some step ∧
    (step.action = .status false ∨ step.action = .finished false)

namespace State

variable {s t : State lim} {c next : Client.State lim}

theorem passive_empty : ({} : State lim).passive = true := rfl

private theorem passive_fields (h : s.passive = true) : s.wanted = [] ∧ s.transfer = none := by
  simpa [passive] using h

/-- A disabled receiver has no registered application handles. -/
theorem passive_disabled (h : s.passive = true) (w : Handle) : s.enabled w = false := by
  simp [enabled,(passive_fields h).1]

private theorem passive_align (h : s.passive = true) (client : Client.State lim) :
    (s.align client).passive = true := by
  simp only [align,Id.run,pure,(passive_fields h).2,Option.any_none,Bool.false_eq_true,↓reduceIte]
  repeat' split
  all_goals first | exact passive_empty | simp [passive,(passive_fields h).1]

/-- Deadlines cannot start an unsolicited conversion. -/
theorem passive_tick (h : s.passive = true) (client : Client.State lim) (now : Nat) :
    (s.tick client now).1.passive = true := by
  have a := passive_align (s := {s with now := max s.now now}) h client
  simp only [tick,(passive_fields a).2]
  split <;> simp [passive,(passive_fields a).1,(passive_fields a).2]

/-- Closing a disabled target cannot enable a different generation. -/
theorem passive_revoke (h : s.passive = true) (client : Client.State lim) (w : Handle) :
    (s.revoke client w).1.passive = true := by
  unfold revoke abandon
  dsimp only
  apply passive_align
  simp [passive,(passive_fields h).1,(passive_fields h).2]

theorem passive_disable (h : s.passive = true) {w : Handle} {busy : Bool}
    (ok : s.configure c w false busy = .ok (t,next)) : t.passive = true := by
  simp only [configure,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
    Bool.not_false,↓reduceIte] at ok
  split at ok <;> try contradiction
  cases ok
  apply passive_align
  simp [passive,(passive_fields h).1,(passive_fields h).2]

/-- The guard applies equally to repair and normal negotiation. -/
theorem passive_drive (h : s.passive = true) (client : Client.State lim)
    (ctx : Xdnd.Context μ lim) (toPoint : Int16 → Int16 → Option Point) (repair : Bool) :
    s.drive client ctx toPoint repair = none := by
  simp [drive,passive_disabled h,guard]

/-- Receive still consumes protocol messages. A disabled target is cancelled
and cannot create a ticket or make progress on a conversion. -/
theorem passive_receive (h : s.passive = true) {msg : Client.Message}
    (ok : s.receive c msg = .ok (t,next)) :
    t.passive = true ∧ next.xdnd.window? = none ∧ next.xdnd.request? = none ∧
      next.xdnd.step? next.seq.next = none := by
  have off : ∀ u : Client.State lim, u.xdnd.window? = none →
      u.xdnd.request? = none ∧ u.xdnd.step? u.seq.next = none := by
    intro u hu
    simp only [XdndPeer.State.window?,Option.map_eq_none_iff] at hu
    simp [XdndPeer.State.request?,XdndPeer.State.step?,hu]
  let client := if c.xdnd.window?.any (fun w => !s.enabled w) then c.cancelXdnd else c
  have inactive : client.xdnd.window? = none := by
    unfold client
    cases hw : c.xdnd.window? with
    | none => exact hw
    | some w => simp only [Option.any_some,passive_disabled h,Bool.not_false,↓reduceIte]; rfl
  simp only [receive,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  generalize eq : (if c.xdnd.window?.any (fun w => !s.enabled w) then c.cancelXdnd else c) = u at ok
  have offWindow : u.xdnd.window? = none := by rw [← eq]; exact inactive
  have a := passive_align h u
  obtain ⟨noTargets,noTransfer⟩ := passive_fields a
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; refine ⟨?_,offWindow,off _ offWindow⟩
       first | exact passive_empty | exact a | simp [passive,noTargets,noTransfer])

/-- Incoming traffic on an unregistered, idle path cannot obstruct
deferred cleanup. The connection remains eligible for a guarded poll. -/
theorem passive_receive_maintenance (h : s.passive = true) {msg : Client.Message}
    (ok : s.receive c msg = .ok (t,next)) : t.maintenance next = true := by
  obtain ⟨quiet,_,_,empty⟩ := passive_receive h ok
  simp [maintenance,quiet,empty]

/-- Withdrawal and both negative peer actions are permitted on the
passive path, including while cleanup is pending. -/
theorem passive_maintenance (quiet : s.passive = true)
    (peer : ∀ step, c.xdnd.step? c.seq.next = some step →
      step.action = .status false ∨ step.action = .finished false) :
    s.maintenance c = true := by
  cases h : c.xdnd.step? c.seq.next with
  | none => simp [maintenance,quiet,h]
  | some step =>
    rcases peer step h with no | no <;> simp [maintenance,quiet,h,no,rejecting]

private theorem maintenance_plan (allow : Bool) (h : s.passive || s.cleanup.isSome)
    {job : Plan lim} (ok : plan s c allow = some job) :
    job.request = .getInputFocus ∨ (∃ id, job.request = .destroyWindow id) ∨
      ∃ id prop, job.request = .deleteProperty id prop := by
  cases clean : s.cleanup with
  | some x =>
    cases x <;> simp only [plan,clean] at ok <;> cases ok
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inl rfl
  | none =>
    have quiet : s.passive := by simpa [clean] using h
    obtain ⟨off,idle⟩ := passive_fields quiet
    simp only [plan,clean,idle,advertise,off,bind,Option.bind,pure] at ok
    split at ok
    · rename_i handle _
      cases hd : XdndPeer.advertise c.atoms handle false with
      | error e => rw [hd] at ok; cases ok
      | ok op =>
        rw [hd] at ok
        cases ok
        simp only [XdndPeer.advertise,bind,Except.bind,pure,Except.pure,throw,throwThe,
          MonadExceptOf.throw,Bool.not_false,↓reduceIte] at hd
        repeat' split at hd
        all_goals first | contradiction | (cases hd; exact .inr (.inr ⟨_,_,rfl⟩))
    · cases ok

/-- The actual poll either issues a negative peer response, deletes an
advertisement or destroys or fences a resource. An ordinary advertisement
or conversion cannot be queued, including on a retry. -/
theorem maintenance_poll (allow : Bool) (h : s.maintenance c = true) {w : Write c}
    (ok : s.poll c allow = .ok (some w)) : MaintenanceWrite c w.client w.sent := by
  obtain ⟨safe,negative⟩ := Bool.and_eq_true_iff.mp h
  simp only [poll,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  · rename_i x issued
    cases ok
    obtain ⟨_,_,_,step,found,_⟩ := c.issueXdnd_ok _ _ issued
    rw [found] at negative
    refine .inr ⟨x,step,issued,rfl,rfl,found,?_⟩
    simp only [Option.all_some] at negative
    cases he : step.action <;> simp [he,rejecting] at negative ⊢
    all_goals rename_i value; cases value <;> first | rfl | contradiction
  · split at ok <;> try solve | cases ok
    rename_i job hp
    have kind := maintenance_plan allow safe hp
    split at ok <;> try solve | cases ok
    rename_i x issued
    repeat' split at ok
    all_goals cases ok <;> exact .inl ⟨_,_,_,issued,rfl,rfl,kind⟩

end State

/-! ## Absolute request serials (review/PLAN.md §8a) -/

namespace State
variable {s t : State lim} {c u : Client.State lim} {n : Nat}

/-- Both serials inspected by the response handler. A retained INCR
lower bound is covered even after its FIFO entry has been retired. -/
def Claims (s : State lim) (n : Nat) : Prop :=
  s.intern = some n ∨ s.transfer.bind (·.serial) = some n

theorem claims_empty (n : Nat) : ¬ ({} : State lim).Claims n := by simp [Claims]

private theorem claims_align (s : State lim) (c : Client.State lim) :
    (s.align c).Claims n → s.Claims n := by
  simp only [align,Id.run]
  repeat' split
  all_goals first
    | exact id
    | exact fun h => False.elim (claims_empty n h)
    | (rintro (hit | hit)
       · exact .inl hit
       change none = some n at hit
       contradiction)

theorem claims_tick (now : Nat) : (s.tick c now).1.Claims n → s.Claims n := by
  let start := {s with now := max s.now now}
  have aligned := claims_align (n := n) start c
  simp only [tick]
  split
  all_goals split
  all_goals first
    | exact aligned
    | (rintro (hit | hit)
       · exact aligned (.inl hit)
       change none = some n at hit
       contradiction)

theorem claims_revoke (h : Handle) : (s.revoke c h).1.Claims n → s.Claims n :=
  claims_align {s with wanted := s.wanted.erase h,posted := s.posted.erase h,few := erased s.few.1 s.few.2 h}
    (if c.xdnd.window? == some h then c.cancelXdnd else c)

theorem claims_configure {h on busy} (ok : s.configure c h on busy = .ok (t,u)) :
    t.Claims n → s.Claims n := by
  simp only [configure,abandon,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact id
    | (intro hit; have old := claims_align _ _ hit; exact old)

theorem claims_drive {ctx : Xdnd.Context μ lim} {point repair} {out : Update c ctx}
    (ok : s.drive c ctx point repair = some out) : out.state.Claims n → s.Claims n := by
  simp only [drive,bind,Option.bind,pure,guard] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals
    intro hit
    first
      | (have old := claims_align _ _ hit; exact old)
      | (rcases hit with hit | hit
         · exact claims_align s _ (.inl hit)
         change none = some n at hit
         contradiction)

private theorem response_serial (task : Transfer lim) (seq : Nat) (data : ReplyData) :
    (response task seq data).serial = some n → task.serial = some n := by
  simp only [response,Id.run]
  repeat' split
  all_goals first | exact id | (intro h; change none = some n at h; contradiction)

private theorem event_serial (task : Transfer lim) (h : Handle) (seq : Nat) (e : ServerEvent) :
    (event task h seq e).serial = some n → task.serial = some n := by
  simp only [event,Id.run]
  repeat' split
  all_goals first | exact id | (intro h; change none = some n at h; contradiction)

private theorem mapped {f : Transfer lim → Transfer lim} {intern}
    (kept : intern = some n → s.intern = some n)
    (serial : ∀ task, (f task).serial = some n → task.serial = some n) :
    ({s with intern,transfer := s.transfer.map f} : State lim).Claims n → s.Claims n := by
  rintro (hit | hit)
  · exact .inl (kept hit)
  right
  cases task : s.transfer with
  | none => simp [task] at hit
  | some x =>
    simp only [task,Option.map_some,Option.bind_some] at hit
    exact serial x hit

theorem claims_receive {msg} (ok : s.receive c msg = .ok (t,u)) :
    t.Claims n → s.Claims n := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  generalize (if c.xdnd.window?.any (fun h => !s.enabled h) then c.cancelXdnd else c) = client at ok
  have aligned := claims_align (n := n) s client
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact aligned
    | exact fun h => False.elim (claims_empty n h)
    | (intro h; exact aligned (mapped id (fun x => event_serial x _ _ _) h))
    | (intro h; exact aligned (mapped (fun hit => (Option.filter_eq_some_iff.mp hit).1)
        (fun x => response_serial x _ _) h))

end State


private theorem advertise_claim {s t : State lim} {c : Client.State lim} {job : Plan lim}
    {w : Client.Write lim} {n} (proposal : advertise s c = some job)
    (commit : job.commit w = .ok t) :
    t.Claims n → s.Claims n ∨ n = w.out.sent.serial := by
  simp only [advertise,bind,Option.bind,pure,guard] at proposal
  repeat' first | contradiction | split at proposal | dsimp only at proposal
  all_goals cases proposal
  all_goals cases commit
  all_goals first
    | exact Or.inl
    | (rintro (hit | hit)
       · exact Or.inr (Option.some.inj hit).symm
       exact Or.inl (.inr hit))

private theorem plan_claim {s t : State lim} {c : Client.State lim} {job : Plan lim}
    {w : Client.Write lim} {n allow} (proposal : plan s c allow = some job)
    (commit : job.commit w = .ok t) :
    t.Claims n → s.Claims n ∨ n = w.out.sent.serial := by
  cases clean : s.cleanup with
  | some x =>
    cases x <;> simp only [plan,clean] at proposal <;> cases proposal <;> cases commit
    all_goals exact Or.inl
  | none =>
    cases current : s.transfer with
    | none =>
      apply advertise_claim (c := c) _ commit
      simpa [plan,clean,current] using proposal
    | some task =>
      cases busy : task.serial.isSome
      case true =>
        apply advertise_claim (c := c) _ commit
        simpa [plan,clean,current,busy] using proposal
      cases phase : task.phase <;>
        simp only [plan,clean,current,busy,phase,Bool.false_eq_true,↓reduceIte,guard,
          bind,Option.bind,pure] at proposal
      all_goals
        repeat' first | contradiction | split at proposal | dsimp only at proposal
        all_goals first
          | exact advertise_claim proposal commit
          | cases proposal
        all_goals try simp only [Except.bind,Except.pure] at commit
        all_goals repeat' split at commit <;> try contradiction
        all_goals cases commit
        all_goals rintro (hit | hit)
        all_goals first
          | exact Or.inl (.inl hit)
          | exact Or.inr (Option.some.inj hit).symm
          | (left; right; simp only [current,Option.bind_some]; exact hit)

/-- The transfer and intern serials can advance only on a real, non-retry
commit. A barrier leaves the old slots in place, and peer responses can
retire a transfer without allocating either serial. -/
theorem State.claims_poll {s : State lim} {c : Client.State lim} {w : Write c} {n allow}
    (ok : s.poll c allow = .ok (some w)) :
    w.state.Claims n → s.Claims n ∨ n = w.sent.serial ∧ w.sent.entry.sync = false := by
  simp only [poll,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  · rename_i x issued
    cases ok
    exact fun h => .inl (claims_align _ x.state h)
  split at ok <;> try solve | cases ok
  rename_i job proposal
  split at ok <;> try solve | cases ok
  rename_i x issued
  cases sync : x.retry <;> simp only [sync,Bool.false_eq_true,↓reduceIte] at ok
  · split at ok <;> try contradiction
    rename_i state commit
    cases ok
    exact fun h => (plan_claim proposal commit h).imp_right fun eq => ⟨eq,sync⟩
  cases ok
  exact Or.inl


/-- For an unrelated monitor reply the transfer and atom lookup receive
exactly the ordinary ignored-packet treatment. This still aligns the
transfer to the current peer and retires an abandoned requestor. -/
theorem State.unclaimed_monitor (s : State lim) (c : Client.State lim) (d : Sequence.Delivery)
    {seq data} (reply : d.response = .reply ⟨seq,.randr (.monitors data)⟩)
    (free : ¬ s.Claims d.state.acknowledged) :
    s.receive c (.response d) = s.receive c .ignored := by
  simp only [receive,reply]
  generalize (if c.xdnd.window?.any (fun h => !s.enabled h) then c.cancelXdnd else c) = client
  have clear : ¬ (s.align client).Claims d.state.acknowledged :=
    fun h => free (claims_align s client h)
  generalize s.align client = a at *
  have ne : a.intern ≠ some d.state.acknowledged := fun h => clear (.inl h)
  have intern : a.intern.filter (· != d.state.acknowledged) = a.intern := by
    cases eq : a.intern
    · rfl
    rename_i serial
    have different : serial ≠ d.state.acknowledged := fun h => ne (eq.trans (congrArg some h))
    simp [different]
  have transfer : a.transfer.map (fun t =>
      response t d.state.acknowledged (.randr (.monitors data))) = a.transfer := by
    cases eq : a.transfer
    · rfl
    rename_i task
    have different : task.serial ≠ some d.state.acknowledged := by
      intro hit
      exact clear (.inr (by simp [eq,hit]))
    simp only [Option.map_some,response,bne_iff_ne.mpr different,↓reduceIte]
    rfl
  simp only [beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,↓reduceIte,intern,transfer]

/-! ## No drag request takes a selection (review/PLAN.md §3c) -/

private theorem advertised {s : State lim} {c : Client.State lim} {p : Plan lim}
    (some_ : advertise s c = some p) : (Sequence.Operation.window p.request).claims = false := by
  have made {cache : Atoms.Cache lim} {h : Handle} {enabled : Bool} {op : WindowRequest}
      (ok : (XdndPeer.advertise cache h enabled).toOption = some op) :
      (Sequence.Operation.window op).claims = false := by
    unfold XdndPeer.advertise at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | (cases ok; rfl) | contradiction
  simp only [advertise,bind,pure] at some_
  repeat' split at some_
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at some_
    first
      | (obtain ⟨_,ok,rfl⟩ := some_; exact made ok; done)
      | (obtain ⟨_,_,_,_,rfl⟩ := some_; rfl; done)
      | (obtain ⟨_,_,_,_,_,_,_,_,refused⟩ := some_; cases refused; done)
      | (obtain ⟨_,_,_,_,_,_,_,ok,rfl⟩ := some_; exact made ok; done)

private theorem planned {s : State lim} {c : Client.State lim} {create : Bool} {p : Plan lim}
    (some_ : plan s c create = some p) : (Sequence.Operation.window p.request).claims = false := by
  simp only [plan,bind,pure] at some_
  repeat' split at some_
  all_goals first
    | contradiction
    | (cases some_; rfl; done)
    | exact advertised some_
    | skip
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at some_
    first
      | (obtain ⟨_,_,ok⟩ := some_; exact advertised ok)
      | (obtain ⟨_,_,rfl⟩ := some_; rfl; done)
      | (obtain ⟨_,_,_,_,rfl⟩ := some_; rfl; done)

/-- What a drag sends is one whole request, and never SetSelectionOwner. -/
theorem State.poll_plain {s : State lim} {c : Client.State lim} {create : Bool} {w : Write c}
    (ok : s.poll c create = .ok (some w)) : Sequence.Plain w.sent.bytes := by
  have peer {a : XdndPeer.Address lim} {root : UInt32} (act : XdndPeer.Action) :
      (act.operation a root).claims = false := by cases act <;> rfl
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try solve | cases ok
  split at ok
  · cases ok
  · rename_i sent
    cases ok
    obtain ⟨_,_,_,_,_,_,_,call,_⟩ := c.issueXdnd_ok _ _ sent
    exact Sequence.State.issue_plain call (peer _)
  split at ok <;> try solve | cases ok
  rename_i job
  split at ok <;> try solve | cases ok
  rename_i issued
  split at ok <;> try solve | cases ok
  · cases ok
    exact c.issue_plain issued (planned job)
  · split at ok <;> try solve | cases ok
    cases ok
    exact c.issue_plain issued (planned job)

end LeanGtk.X11.XdndWire

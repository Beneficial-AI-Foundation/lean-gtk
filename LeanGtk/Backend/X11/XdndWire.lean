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

namespace State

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
  State.abandon {s with wanted := s.wanted.erase h,posted := s.posted.erase h} c h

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
  if !on then return State.abandon {s with wanted := s.wanted.erase h} c h
  if s.enabled h then return (s,c)
  lim.check .eventQueue (s.wanted.length+1)
  checkNames c clipboardBusy
  if names.all (fun name => (c.atoms.lookup name).isSome) && (binding c).isNone then
    throw (.protocol "X11" "invalid XDND atom bindings")
  return ({s with wanted := h :: s.wanted},c)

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

private structure Plan (lim : Limits) where
  request : WindowRequest
  auth : List Handle
  commit : Client.Write lim → Result (State lim)

private def advertise (s : State lim) (c : Client.State lim) : Option (Plan lim) := do
  if let some h := s.posted.find? (fun h => !s.enabled h) then
    let op ← (XdndPeer.advertise c.atoms h false).toOption
    return ⟨op,[h],fun _ => .ok {s with posted := s.posted.erase h}⟩
  let h ← s.wanted.find? fun h => !s.posted.contains h
  guard s.intern.isNone
  if let some name := names.find? fun name => (c.atoms.lookup name).isNone then
    return ⟨.internAtom false name,[],fun w => .ok {s with intern := some w.out.sent.serial}⟩
  let _ ← binding c
  let op ← (XdndPeer.advertise c.atoms h).toOption
  return ⟨op,[h],fun _ => .ok {s with posted := h :: s.posted}⟩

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

end LeanGtk.X11.XdndWire

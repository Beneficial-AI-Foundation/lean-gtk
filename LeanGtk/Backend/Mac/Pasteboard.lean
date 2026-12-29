import LeanGtk.App.Clipboard
import LeanGtk.App.Runtime
import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer

/-! # AppKit pasteboard and panel transport (Plan.md §3.4, §3.7, §4.11 C-1–3)

Sample the originating window's clock and ledger at dispatch. Before
writing the general pasteboard or presenting a panel, the main thread must
recheck the inclusive deadline against the same monotonic clock. Reject
a retired window or cancelled serial even before the deadline. An open
panel can complete later. Keep both service counters across window
lifetimes and cancel outstanding work at teardown. On malformed input
report the error and cancel the current operation before continuing.

LPB1 (pasteboard) and LPN1 (panels) share a 32-byte little-endian header.
ASCII magic, u32 operation, u32 status, u32 payload byte count, u64 serial,
u64 absolute deadline in ns. LPB1 operations 1/2 read/write text. LPN1
operations 1/2/3 open file/save file/select directory. Status 0 submits,
1 revokes, 2 succeeds, 3 cancels and 4 fails. Only protected submissions
use the deadline. Check it even when its numeric value is zero. Payloads
are exact UTF-8 bytes without a terminator. A paste into a text field (`Commands.Request.fieldPaste`)
is an ordinary read of text on the wire. Only this side knows the ticket and that the text is for the
router and not for the program. Write and panel submissions
carry text and title respectively. If the request has types of files, each
follows the title as a zero byte and its name (`panelText`); neither can
contain a zero byte, so the shim only splits the text there. Without types,
and for a directory, the payload is the title alone. Read and panel successes carry text
and a local path respectively. Every other payload must be empty.
-/
namespace LeanGtk.Mac
open Bytes

variable {σ μ ε : Type} {lim : Limits}

namespace Transfer

/-- Service and operation both participate in reply matching. -/
inductive Op where
  | read | write | panel (mode : DialogMode)
  deriving DecidableEq, Repr

private def Op.words : Op → UInt32 × UInt32
  | .read => (0x3142504c,1)
  | .write => (0x3142504c,2)
  | .panel .openFile => (0x314e504c,1)
  | .panel .saveFile => (0x314e504c,2)
  | .panel .directory => (0x314e504c,3)

private def bad (reason : String) := Error.protocol "AppKit transfer" reason

/-- The shim uses the project caps even if a host chose larger limits. -/
def check (lim : Limits) (kind : LimitKind) (n : Nat) : Result Unit := do
  lim.check kind n
  Limits.default.check kind n

/-- Fresh monotonic sample and live runtime authority. -/
structure Clock (lim : Limits) where
  private mk ::
  epoch : Instant
  ledger : Activation.State

/-- Convert the native clock to runtime time without permitting rollback. -/
def sample (lim : Limits) (activation : Activation.State) (epoch now : Instant) :
    Result (Clock lim) := do
  if now < epoch + activation.now || now > 0xffffffffffffffff then throw (bad "invalid clock sample")
  return ⟨epoch,activation.tick lim (now-epoch)⟩

/-- Obtain the clock on the worker immediately before submitting a receipt. -/
def clock (rt : Runtime.State σ μ lim) (epoch now : Instant) : Result (Clock lim) := do
  if rt.closed || rt.closing || now < epoch + rt.host.clock.now then throw (bad "inactive window")
  sample lim rt.host.route.activation epoch now

/-- Recheck the exact accepted command, including token, payload and mode.
Convert its original inclusive expiry to native time without wrapping. -/
def Clock.authorize (c : Clock lim) (r : Commands.Receipt μ ε) (t : UserActivation)
    (op : Privileged) : Result UInt64 := do
  let .privileged token request := r.request | throw Cmd.denied
  if token != t || request != op then throw Cmd.denied
  let .ok (.privileged original payload) := r.command.execute lim c.ledger | throw Cmd.denied
  if original != t || payload != op then throw Cmd.denied
  let some deadline := c.ledger.deadline? lim t | throw Cmd.denied
  if c.epoch + deadline > 0xffffffffffffffff then throw (bad "deadline overflow")
  return (c.epoch + deadline).toUInt64

/-- A protected native handoff still has an unexpired original event. -/
theorem Clock.authorize_recorded (c : Clock lim) (r : Commands.Receipt μ ε) (t : UserActivation)
    (op : Privileged) (expires : UInt64) (ok : c.authorize r t op = .ok expires) :
    ∃ time, c.ledger.Recorded t time ∧ time ≤ c.ledger.now ∧
      c.ledger.now ≤ time + lim.activationWindow ∧
      expires.toNat = c.epoch + (time + lim.activationWindow) := by
  unfold authorize at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i deadline found
  split at ok <;> try contradiction
  rename_i fits
  cases ok
  obtain ⟨time,recorded,before,after,rfl⟩ := c.ledger.deadline_recorded lim t found
  refine ⟨time,recorded,before,after,?_⟩
  apply UInt64.toNat_ofNat_of_lt'
  exact Nat.lt_succ_of_le (Nat.le_of_not_gt fits)

private def u64 (w : Writer) (n : UInt64) :=
  (w.u32le n.toUInt32).u32le (n >>> 32).toUInt32

private def read64 (r : Reader) : Result (UInt64 × Reader) := do
  let (low,r) ← r.u32le
  let (high,r) ← r.u32le
  return (low.toUInt64 ||| (high.toUInt64 <<< 32),r)

/-- A checked native submission or revocation. No Lean continuation crosses the ABI. -/
structure Packet where
  private mk ::
  op : Op
  serial : UInt64
  deadline : Option UInt64
  bytes : ByteArray

private def pack (op : Op) (status : UInt32) (serial : UInt64)
    (deadline : Option UInt64) (payload : ByteArray) : Packet :=
  let (magic,code) := op.words
  let w := (((Writer.empty (32+payload.size)).u32le magic).u32le code).u32le status
  let w := u64 (u64 (w.u32le payload.size.toUInt32) serial) (deadline.getD 0)
  ⟨op,serial,deadline,(w.append payload).bytes⟩

/-- The text of a panel submission: the title, then for each type of file a zero character and its name.
A panel for a folder has no types. -/
def panelText (d : DialogRequest) : String :=
  if d.mode == .directory then d.title
  else String.ofList (d.title.toList ++ d.types.flatMap fun t => '\x00' :: t.toList)

/-- Cancellation uses the original operation and serial, never a new request. -/
def revoke (op : Op) (serial : UInt64) : Packet := pack op 1 serial none .empty

/-- Submission checks both the original command and runtime decision.
The serial belongs to one service, independent of any application ID. -/
def submit (c : Clock lim) (previous : UInt64) (r : Commands.Receipt μ ε) : Result Packet := do
  if previous == 0xffffffffffffffff then throw (bad "serial exhausted")
  let serial := previous + 1
  check lim .eventQueue 1
  check lim .displayReply 32
  match r.request with
  | .clipboardRead _ =>
    let .clipboardRead _ := r.command | throw Cmd.denied
    return pack .read 0 serial none .empty
  -- The user pressed the key, and no command stands for it.
  | .fieldPaste _ => return pack .read 0 serial none .empty
  | .privileged t (.clipboardWrite value) =>
    check lim .clipboard value.utf8ByteSize
    check lim .displayReply (32+value.utf8ByteSize)
    let deadline ← c.authorize r t (.clipboardWrite value)
    let payload ← Clipboard.write lim c.ledger t value
    return pack .write 0 serial (some deadline) payload.bytes
  | .privileged t (.openDialog dialog) =>
    check lim .paragraphBytes dialog.title.utf8ByteSize
    let text := panelText dialog
    check lim .displayReply (32+text.utf8ByteSize)
    if dialog.title.contains '\x00' then throw (bad "invalid panel title")
    dialog.checkTypes
    let deadline ← c.authorize r t (.openDialog dialog)
    return pack (.panel dialog.mode) 0 serial (some deadline) text.toUTF8
  | _ => throw Cmd.denied

private theorem append_bytes (w : Writer) (b : ByteArray) : (w.append b).bytes = w.bytes ++ b := by
  obtain ⟨size, keeps, adds⟩ := Writer.append_spec w b
  have size : (w.append b).bytes.size = w.bytes.size + b.size := size
  apply ByteArray.ext_getElem
  · rw [size, ByteArray.size_append]
  · intro i h1 h2
    have : (w.append b).bytes[i]? = some ((w.bytes ++ b)[i]) := by
      by_cases early : i < w.bytes.size
      · rw [keeps.2 i early, ByteArray.getElem_append_left early]
        simp [early]
      · have late := adds (i - w.bytes.size) (by omega)
        have at' : w.size + (i - w.bytes.size) = i := by
          show w.bytes.size + _ = _; omega
        rw [at'] at late
        rw [late, ByteArray.getElem_append_right (by omega)]
        have : i - w.bytes.size < b.size := by omega
        simp [this]
    simpa [getElem?_def, h1] using this

private theorem pack_payload (op : Op) (status : UInt32) (serial : UInt64)
    (deadline : Option UInt64) (payload : ByteArray) :
    let p := pack op status serial deadline payload
    p.bytes.extract 32 p.bytes.size = payload := by
  simp only [pack,append_bytes]
  apply ByteArray.extract_append_eq_right
  · have h := @Writer.size_u32le
    simp only [Writer.size] at h
    simp only [u64,h]
    rfl
  · exact ByteArray.size_append

/-- What a panel submission holds: the request passed the check of its types, its title has no zero
character, and the bytes after the header, which are all that the shim gets, are `panelText`. -/
theorem submit_panel {c : Clock lim} {previous : UInt64} {r : Commands.Receipt μ ε} {p : Packet}
    {t : UserActivation} {d : DialogRequest} (request : r.request = .privileged t (.openDialog d))
    (ok : submit c previous r = .ok p) :
    d.validTypes = true ∧ d.title.contains '\x00' = false ∧
      p.bytes.extract 32 p.bytes.size = (panelText d).toUTF8 := by
  simp only [submit,request,DialogRequest.checkTypes,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals exact ⟨by simp_all,by simp_all,pack_payload ..⟩

/-- A bounded success, user cancellation or native refusal. -/
inductive Outcome where
  | success (payload : ByteArray)
  | cancelled | failed

/-- A transport frame. Domain checks (path policy and UTF-8) follow matching. -/
structure Reply where
  op : Op
  serial : UInt64
  outcome : Outcome

/-- Decode exactly one reply. Check the size and service cap before
copying any payload from the native packet. -/
def decode (lim : Limits) (b : ByteArray) : Result Reply := do
  check lim .displayReply b.size
  let r := Reader.ofBytes b "AppKit transfer"
  let (magic,r) ← r.u32le
  let (code,r) ← r.u32le
  let op ← match magic,code with
    | 0x3142504c,1 => pure Op.read
    | 0x3142504c,2 => pure .write
    | 0x314e504c,1 => pure (.panel .openFile)
    | 0x314e504c,2 => pure (.panel .saveFile)
    | 0x314e504c,3 => pure (.panel .directory)
    | _,_ => throw (bad "unknown operation")
  let (status,r) ← r.u32le
  let (length,r) ← r.u32le
  let (serial,r) ← read64 r
  let (reserved,r) ← read64 r
  if reserved != 0 || serial == 0 || length.toNat != r.remaining then throw (bad "invalid header")
  if length != 0 && (status != 2 || op == .write) then throw (bad "unexpected payload")
  check lim (if op == .read then .clipboard else .paragraphBytes) length.toNat
  let (payload,r) ← r.bytesN length.toNat
  discard r.expectEnd
  match status with
  | 2 => return ⟨op,serial,.success payload⟩
  | 3 => return ⟨op,serial,.cancelled⟩
  | 4 => return ⟨op,serial,.failed⟩
  | _ => throw (bad "unknown status")

end Transfer

namespace Pasteboard
open LeanGtk.Mac.Transfer

private inductive Pending (μ : Type) where
  | copy
  | paste (deliver : String → μ)
  /-- For the text field that asked with this ticket. -/
  | field (ticket : Nat)

private def Pending.op : Pending μ → Transfer.Op
  | .copy => .write
  | .paste _ | .field _ => .read

/-- One ordered transaction. Leave subsequent receipts at the producer. -/
structure State (μ : Type) (lim : Limits) where
  private mk ::
  serial : UInt64
  private pending : Option (Pending μ)

/-- Start once per host. Never recycle serials when closing a window. -/
def State.empty (μ : Type) (lim : Limits) : State μ lim := ⟨0,none⟩

/-- Backpressure until completion or explicit cancellation. -/
def State.busy (s : State μ lim) : Bool := s.pending.isSome

/-- Retain the original read callback, even if a malformed receipt
substituted a different continuation in the decision. -/
def State.dispatch (s : State μ lim) (c : Clock lim) (r : Commands.Receipt μ ε) :
    Result (State μ lim × Packet) := do
  if s.busy then throw (.invalidArgument "pasteboard busy")
  let pending ← match r.request.ticket?,r.command with
    | some ticket,_ => pure (Pending.field ticket)
    | none,.clipboardRead k => pure (.paste k)
    | none,.clipboardWrite .. => pure .copy
    | none,_ => throw Cmd.denied
  unless Clipboard.accepted r.request do throw Cmd.denied
  let packet ← submit c s.serial r
  return (⟨packet.serial,some pending⟩,packet)

/-- Revoke only the requested slot. A delayed cancellation is inert. -/
def State.cancel (s : State μ lim) (serial : UInt64) : State μ lim × Option Packet := Id.run do
  let some p := s.pending | return (s,none)
  if serial != s.serial then return (s,none)
  return (⟨s.serial,none⟩,some (revoke p.op serial))

/-- A cancellation or refusal never invokes the paste callback. -/
inductive Completion (μ : Type) where
  | copied | pasted (message : μ) | cancelled | failed
  /-- The text for the field that asked with this ticket. It is no message of the program. -/
  | field (ticket : Nat) (text : String)
  deriving DecidableEq, Repr

/-- Ignore retired replies. Never deliver a read twice or conflate an
empty string with no string on the pasteboard. -/
def State.receive (s : State μ lim) (b : ByteArray) :
    Result (State μ lim × Option (Completion μ)) := do
  let reply ← decode lim b
  if reply.op matches .panel _ then throw (.protocol "pasteboard" "unexpected service")
  if reply.serial > s.serial then throw (.protocol "pasteboard" "future reply")
  let some p := s.pending | return (s,none)
  if reply.serial != s.serial then return (s,none)
  if reply.op != p.op then throw (.protocol "pasteboard" "operation mismatch")
  let done : State μ lim := ⟨s.serial,none⟩
  match reply.outcome with
  | .cancelled => return (done,some .cancelled)
  | .failed => return (done,some .failed)
  | .success bytes =>
    match p with
    | .copy => return (done,some .copied)
    | .paste k => return (done,some (.pasted (k (← Clipboard.decode lim bytes).text)))
    | .field ticket => return (done,some (.field ticket (← Clipboard.decode lim bytes).text))

/-- These bytes are the answer of a finished read, and the clipboard had this text: valid UTF-8, and not longer
than the limit. -/
def Holds (lim : Limits) (bytes : ByteArray) (text : String) : Prop :=
  ∃ serial payload p, decode lim bytes = .ok ⟨.read,serial,.success payload⟩ ∧
    Clipboard.decode lim payload = .ok p ∧ p.text = text

/-- Whatever a completion is, the slot is free afterwards. -/
theorem State.receive_free {s done : State μ lim} {b : ByteArray} {result : Completion μ}
    (h : s.receive b = .ok (done,some result)) : done.busy = false := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h <;> rfl)

/-- A free slot takes no answer. -/
theorem State.receive_late {s done : State μ lim} {b : ByteArray} {result : Option (Completion μ)}
    (free : s.busy = false) (h : s.receive b = .ok (done,result)) : done = s ∧ result = none := by
  have none_ : s.pending = none := by simpa [State.busy] using free
  simp only [State.receive,none_,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl⟩)

/-- What a slot that was taken for this command does with an answer. -/
private theorem State.dispatch_pending {s waiting : State μ lim} {c : Clock lim} {r : Commands.Receipt μ ε}
    {packet : Packet} (h : s.dispatch c r = .ok (waiting,packet)) :
    waiting.busy = true ∧ (∀ ticket, r.request.ticket? = some ticket →
      waiting.pending = some (.field ticket) ∧ packet = pack .read 0 waiting.serial none .empty) ∧
    (r.request.ticket? = none → ∀ ticket, waiting.pending ≠ some (.field ticket)) := by
  obtain ⟨command,request⟩ := r
  cases request with
  | fieldPaste ticket =>
    simp only [State.dispatch,submit,Commands.Request.ticket?,Clipboard.accepted,bind,Except.bind,pure,
      Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (rename_i sent
         repeat' split at sent
         all_goals first
           | contradiction
           | (cases sent; cases h
              exact ⟨rfl,(fun _ e => by cases e; exact ⟨rfl,rfl⟩),(fun e => by cases e)⟩))
  | _ =>
    simp only [State.dispatch,Commands.Request.ticket?,bind,Except.bind,pure,
      Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨rfl,(fun _ e => by cases e),(fun _ _ e => by cases e)⟩)

/-- A paste into a text field reads as a program's own paste does. Its answer ends the wait: with the text and
the ticket of the request, with a cancellation or with a refusal, and never with a message. -/
theorem State.dispatch_read {s waiting : State μ lim} {c : Clock lim} {r : Commands.Receipt μ ε}
    {packet : Packet} {ticket : Nat} (asked : r.request = .fieldPaste ticket)
    (h : s.dispatch c r = .ok (waiting,packet)) : packet.op = .read ∧ waiting.busy = true ∧
      (waiting.cancel waiting.serial).1.busy = false ∧
      ∀ b done result, waiting.receive b = .ok (done,result) →
        (done = waiting ∧ result = none) ∨ (done.busy = false ∧ (result = some .cancelled ∨
          result = some .failed ∨ ∃ text, Holds lim b text ∧ result = some (.field ticket text))) := by
  obtain ⟨busy,field,_⟩ := State.dispatch_pending h
  obtain ⟨waits,rfl⟩ := field ticket (by rw [asked]; rfl)
  refine ⟨rfl,busy,by simp [State.cancel,waits,State.busy,Id.run,pure],fun b done result got => ?_⟩
  simp only [State.receive,waits,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at got
  repeat' split at got
  all_goals first
    | contradiction
    | (cases got; exact .inl ⟨rfl,rfl⟩)
    | (cases got; exact .inr ⟨rfl,.inl rfl⟩)
    | (cases got; exact .inr ⟨rfl,.inr (.inl rfl)⟩)
    | (rename_i v found _ _ _ _ _ op _ payload outcome _ p text
       cases got
       refine .inr ⟨rfl,.inr (.inr ⟨_,⟨v.serial,payload,p,?_,text,rfl⟩,rfl⟩)⟩
       have op : v.op = .read := by simpa [Pending.op] using op
       rw [found,← op,← outcome])

/-- A text for a text field comes only from a request that asked with this ticket. -/
theorem State.dispatch_field {s waiting done : State μ lim} {c : Clock lim} {r : Commands.Receipt μ ε}
    {packet : Packet} {ticket : Nat} {text : String} {b : ByteArray}
    (h : s.dispatch c r = .ok (waiting,packet)) (got : waiting.receive b = .ok (done,some (.field ticket text))) :
    r.request.ticket? = some ticket ∧ Holds lim b text := by
  obtain ⟨_,field,other⟩ := State.dispatch_pending h
  cases asked : r.request.ticket? with
  | none =>
    simp only [State.receive,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at got
    repeat' split at got
    all_goals first
      | contradiction
      | (cases got <;> exact absurd ‹_› (other asked _))
  | some asker =>
    have request : r.request = .fieldPaste asker := by
      cases e : r.request <;> simp_all [Commands.Request.ticket?]
    rcases (State.dispatch_read request h).2.2.2 b done _ got with ⟨_,no⟩ | ⟨_,no | no | ⟨t,held,same⟩⟩
    · cases no
    · cases no
    · cases no
    · cases same; exact ⟨rfl,held⟩

end Pasteboard
end LeanGtk.Mac

namespace LeanGtk.Mac.Transfer

variable {μ ε : Type} {lim : Limits} {c : Clock lim} {previous : UInt64}
  {r : Commands.Receipt μ ε} {p : Packet}

/-- A submit never produces a cancellation. The actual operation,
serial and payload belong to the original receipt. A privileged packet
carries precisely the deadline returned by the authorizer. -/
inductive Submitted (c : Clock lim) (r : Commands.Receipt μ ε) (p : Packet) : Prop where
  | read (kind : (∃ reply, r.request = .clipboardRead reply) ∨
      (∃ ticket, r.request = .fieldPaste ticket))
      (op : p.op = .read) (deadline : p.deadline = none)
      (payload : p.bytes.extract 32 p.bytes.size = .empty)
  | write (token : UserActivation) (text : String) (expires : UInt64)
      (req : r.request = .privileged token (.clipboardWrite text))
      (auth : c.authorize r token (.clipboardWrite text) = .ok expires)
      (op : p.op = .write) (deadline : p.deadline = some expires)
      (payload : p.bytes.extract 32 p.bytes.size = Utf8.encode text)
  | panel (token : UserActivation) (dialog : DialogRequest) (expires : UInt64)
      (req : r.request = .privileged token (.openDialog dialog))
      (auth : c.authorize r token (.openDialog dialog) = .ok expires)
      (types : dialog.validTypes = true) (title : dialog.title.contains (Char.ofNat 0) = false)
      (op : p.op = .panel dialog.mode) (deadline : p.deadline = some expires)
      (payload : p.bytes.extract 32 p.bytes.size = (panelText dialog).toUTF8)

private theorem written {token : UserActivation} {text : String} {payload : Clipboard.Payload lim}
    (ok : Clipboard.write lim c.ledger token text = .ok payload) :
    payload.bytes = Utf8.encode text := by
  simp only [Clipboard.write,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first | contradiction | exact Clipboard.decode_bytes _ _ ok

theorem submit_checked (ok : submit c previous r = .ok p) :
    previous ≠ 0xffffffffffffffff ∧ p.serial = previous + 1 ∧ Submitted c r p := by
  have panel := @submit_panel μ ε lim c previous r p
  have types := fun token d req => panel (t := token) (d := d) req ok
  simp only [submit,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i limit
  refine ⟨by simpa using limit,?_⟩
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    refine ⟨rfl,?_⟩
    first
    | exact .read (.inl ⟨_,by assumption⟩) rfl rfl (pack_payload ..)
    | exact .read (.inr ⟨_,by assumption⟩) rfl rfl (pack_payload ..)
    | (rename_i auth _ _ encoded
       exact .write _ _ _ (by assumption) auth rfl rfl ((pack_payload ..).trans (written (c := c) encoded)))
    | (rename_i auth
       obtain ⟨valid,clean,eq⟩ := types _ _ (by assumption)
       exact .panel _ _ _ (by assumption) auth valid clean rfl rfl eq)

end LeanGtk.Mac.Transfer

namespace LeanGtk.Mac.Pasteboard

/-- Successful dispatch retains the packet of this receipt and service serial. -/
theorem State.dispatch_submit {μ ε : Type} {lim : Limits} {s waiting : State μ lim}
    {c : Transfer.Clock lim} {r : Commands.Receipt μ ε} {p : Transfer.Packet}
    (ok : s.dispatch c r = .ok (waiting,p)) :
    Transfer.submit c s.serial r = .ok p ∧ waiting.serial = p.serial ∧ waiting.busy = true := by
  simp only [State.dispatch,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact ⟨by assumption,rfl,rfl⟩

end LeanGtk.Mac.Pasteboard

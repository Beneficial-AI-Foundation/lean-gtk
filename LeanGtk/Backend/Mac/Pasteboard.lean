import LeanGtk.App.Clipboard
import LeanGtk.App.Runtime
import LeanGtk.Backend.Mac.Framing
import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer

/-! # AppKit pasteboard and panel transport (Plan.md §3.4, §3.7, §4.11 C-1–3)

Sample the originating window's clock and ledger at dispatch. Before
writing the general pasteboard or presenting a panel, the main thread must
recheck the inclusive deadline against the same monotonic clock. Reject
a retired window or cancelled serial even before the deadline. An open
panel can complete later. Keep both service counters across window
lifetimes and cancel outstanding work at teardown. A malformed reply is an
error, and the loop then ends the run: nothing is decoded in part and no
state is kept.

LPB1 (pasteboard) and LPN1 (panels) share a 32-byte little-endian header.
ASCII magic, u32 operation, u32 status, u32 payload byte count, u64 serial,
u64 reserved. The shim answers with this header (`Transfer.Reply.record`) and
the reserved field is zero there. LPB1 operations 1/2 read/write text. LPN1
operations 1/2/3 open file/save file/select directory. In a reply status 2
succeeds, 3 cancels and 4 fails. Lean builds the same layout for a request,
with status 0 for a submission and 1 for a revocation and the absolute
deadline in ns in the last field, but only as a transcript: the shim gets the
operation, the serial, the deadline and the payload as typed arguments
(`Service.transfer`), and no header. Only protected submissions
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

/-- The magic, "LPB1" or "LPN1", and the number of an operation in a record. -/
def Op.words : Op → UInt32 × UInt32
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

/-- A number of eight bytes, low word first. -/
def read64 (r : Reader) : Result (UInt64 × Reader) := do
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

/-- The number of an outcome in a record. -/
def Outcome.status : Outcome → UInt32
  | .success _ => 2
  | .cancelled => 3
  | .failed => 4

/-- The bytes after the header: those of a success, and none otherwise. -/
def Reply.payload (r : Reply) : ByteArray :=
  match r.outcome with
  | .success bytes => bytes
  | _ => .empty

/-- The bytes of a reply as the shim writes them: magic, operation, status, length, serial (low word
first), eight zero bytes, and the payload. The specification of `decode`. -/
def Reply.record (r : Reply) : ByteArray :=
  ((((((((((Writer.empty (32 + r.payload.size)).u32le r.op.words.1).u32le r.op.words.2).u32le
    r.outcome.status).u32le r.payload.size.toUInt32).u32le r.serial.toUInt32).u32le
    (r.serial >>> 32).toUInt32).u32le 0).u32le 0).append r.payload).bytes

/-- The replies that are accepted: a serial that is not zero, no payload for a write, and sizes within the
limits of the program and within those of the project. -/
def Reply.Fits (lim : Limits) (r : Reply) : Prop :=
  let n := r.payload.size
  let kind : LimitKind := if r.op = .read then .clipboard else .paragraphBytes
  r.serial ≠ 0 ∧ (r.op = .write → n = 0) ∧ n ≤ lim.get kind ∧ n ≤ Limits.default.get kind ∧
    32 + n ≤ lim.displayReply ∧ 32 + n ≤ Limits.default.displayReply

/-- A size passes when both the limits of the program and those of the project allow it. -/
theorem check_ok {lim : Limits} {kind : LimitKind} {n : Nat} :
    check lim kind n = .ok () ↔ n ≤ lim.get kind ∧ n ≤ Limits.default.get kind := by
  simp only [check,bind,Except.bind]
  cases first : lim.check kind n with
  | error e =>
    refine ⟨fun h => by contradiction,fun h => ?_⟩
    rw [(Limits.check_eq_ok_iff ..).2 h.1] at first
    contradiction
  | ok u => exact ⟨fun h => ⟨(Limits.check_eq_ok_iff ..).1 first,(Limits.check_eq_ok_iff ..).1 h⟩,
      fun h => (Limits.check_eq_ok_iff ..).2 h.2⟩

private theorem u64_eq (w : Writer) (x : UInt64) :
    u64 w x = (w.u32le x.toUInt32).u32le (x >>> 32).toUInt32 := rfl

open Framing in
private theorem front_read {b : ByteArray} {w : Writer} {r s : Reader} {x : UInt64} (h : Front b w r)
    (ok : read64 r = .ok (x,s)) : Front b (u64 w x) s := by
  simp only [read64,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  next lo first =>
    split at ok
    · contradiction
    next hi second =>
      cases ok
      have e := joined lo.1 hi.1
      rw [u64_eq,e.1,e.2]
      exact (h.read32 first).read32 second

open Framing in
private theorem front_write {b : ByteArray} {w : Writer} {r : Reader} {x : UInt64} (h : Front b w r)
    (more : (u64 w x).Extends b) : ∃ s, read64 r = .ok (x,s) ∧ Front b (u64 w x) s := by
  obtain ⟨r1,t1,f1⟩ := h.write32 ((Writer.extends_u32le _ _).trans more)
  obtain ⟨r2,t2,f2⟩ := f1.write32 more
  exact ⟨r2,by simp only [read64,t1,t2,bind,Except.bind,pure,Except.pure,halves],f2⟩

private def Reply.header (r : Reply) : Writer :=
  u64 (u64 ((((Writer.empty (32 + r.payload.size)).u32le r.op.words.1).u32le r.op.words.2).u32le
    r.outcome.status |>.u32le r.payload.size.toUInt32) r.serial) 0

private theorem Reply.record_eq (r : Reply) : r.record = (r.header.append r.payload).bytes := rfl

private theorem Reply.header_size (r : Reply) : r.header.size = 32 := by
  have empty : (Writer.empty (32 + r.payload.size)).size = 0 := rfl
  simp only [Reply.header,u64,Writer.size_u32le,empty]

/-- The size of a record: a header of 32 bytes and the payload. -/
theorem Reply.record_size (r : Reply) : r.record.size = 32 + r.payload.size := by
  rw [← r.header_size]
  exact (Writer.append_spec r.header r.payload).1

private theorem finish_reply {lim : Limits} {b payload : ByteArray} {op : Op} {status length : UInt32}
    {serial reserved : UInt64} {r6 r7 : Reader} {u v : Unit} {r : Reply}
    (fits : check lim .displayReply b.size = .ok u)
    (header : ¬ (reserved != 0 || serial == 0 || length.toNat != r6.remaining) = true)
    (empty : ¬ (length != 0 && (status != 2 || op == .write)) = true)
    (room : check lim (if op == .read then .clipboard else .paragraphBytes) length.toNat = .ok v)
    (size : payload.size = length.toNat)
    (f7 : Framing.Front b ((u64 (u64 ((((Writer.empty (32 + payload.size)).u32le op.words.1).u32le
      op.words.2).u32le status |>.u32le length) serial) reserved).append payload) r7)
    (over : (discard r7.expectEnd : Result Unit) = .ok ())
    (h : (match status with
      | 2 => pure ⟨op,serial,.success payload⟩
      | 3 => pure ⟨op,serial,.cancelled⟩
      | 4 => pure ⟨op,serial,.failed⟩
      | _ => throw (bad "unknown status") : Result Reply) = .ok r) :
    b = r.record ∧ r.Fits lim := by
  have whole := f7.finish (Framing.discard_ok over)
  simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,beq_iff_eq,not_or,Decidable.not_not] at header
  obtain ⟨⟨rfl,alive⟩,_⟩ := header
  have same : payload.size.toUInt32 = length := by rw [size]; exact UInt32.ofNat_toNat
  replace fits := check_ok.1 fits
  replace room := check_ok.1 room
  have total : b.size = 32 + payload.size := by
    rw [whole]
    refine (Writer.append_spec _ payload).1.trans ?_
    have none_ : (Writer.empty (32 + payload.size)).size = 0 := rfl
    simp only [u64,Writer.size_u32le,none_]
  rw [total] at fits
  rw [← size] at room
  subst same
  simp only [beq_iff_eq] at room
  have refused (other : status ≠ 2 ∨ op = .write) : payload.size = 0 := by
    have zero : payload.size.toUInt32 = 0 := by
      rcases other with other | other <;> simpa [other] using empty
    rw [size,zero]
    rfl
  have none_ (z : payload.size = 0) : payload = .empty := ByteArray.size_eq_zero_iff.mp z
  split at h
  · cases h
    exact ⟨whole,alive,fun w => refused (.inr w),room.1,room.2,fits.1,fits.2⟩
  · cases h
    cases none_ (refused (.inl (by decide)))
    exact ⟨whole,alive,fun _ => rfl,room.1,room.2,fits.1,fits.2⟩
  · cases h
    cases none_ (refused (.inl (by decide)))
    exact ⟨whole,alive,fun _ => rfl,room.1,room.2,fits.1,fits.2⟩
  · contradiction

/-- What is accepted is exactly the record of the reply that is returned. So the magic, the operation, the
status, the length, the reserved field and the end are all checked, and no byte is ignored. -/
theorem decode_iff (lim : Limits) (b : ByteArray) (r : Reply) :
    decode lim b = .ok r ↔ b = r.record ∧ r.Fits lim := by
  constructor
  · intro h
    unfold decode at h
    obtain ⟨_,fits,h⟩ := Framing.bind_ok h
    obtain ⟨⟨magic,r1⟩,t1,h⟩ := Framing.bind_ok h
    dsimp only at h
    obtain ⟨⟨code,r2⟩,t2,h⟩ := Framing.bind_ok h
    dsimp only at h
    split at h
    all_goals
      obtain ⟨op,named,h⟩ := Framing.bind_ok h
      cases named
    all_goals
      obtain ⟨⟨status,r3⟩,t3,h⟩ := Framing.bind_ok h
      dsimp only at h
      obtain ⟨⟨length,r4⟩,t4,h⟩ := Framing.bind_ok h
      dsimp only at h
      obtain ⟨⟨serial,r5⟩,t5,h⟩ := Framing.bind_ok h
      dsimp only at h
      obtain ⟨⟨reserved,r6⟩,t6,h⟩ := Framing.bind_ok h
      dsimp only at h
      split at h
      · contradiction
      rename_i header
      split at h
      · contradiction
      rename_i empty
      obtain ⟨_,room,h⟩ := Framing.bind_ok h
      obtain ⟨⟨payload,r7⟩,t7,h⟩ := Framing.bind_ok h
      dsimp only at h
      obtain ⟨_,over,h⟩ := Framing.bind_ok h
      have start := Framing.Front.start b (32 + payload.size) "AppKit transfer"
      have f4 := (((start.read32 t1).read32 t2).read32 t3).read32 t4
      obtain ⟨size,f7⟩ := (front_read (front_read f4 t5) t6).readBytes t7
      exact finish_reply fits header empty room size f7 over h
  · rintro ⟨same,alive,write,room1,room2,fits1,fits2⟩
    have total : b.size = 32 + r.payload.size := by rw [same,r.record_size]
    have short : r.payload.size.toUInt32.toNat = r.payload.size := by
      have : Limits.default.displayReply = 16777216 := rfl
      simp only [Nat.toUInt32,UInt32.toNat_ofNat']
      omega
    have e9 : (r.header.append r.payload).Extends b := by rw [same]; exact Writer.Extends.refl _
    have e8 := (Writer.append_spec r.header r.payload).2.1.trans e9
    unfold Reply.header at e8
    have e6 := ((Writer.extends_u32le _ _).trans (Writer.extends_u32le _ _)).trans e8
    have e4 := ((Writer.extends_u32le _ _).trans (Writer.extends_u32le _ _)).trans e6
    have e3 := (Writer.extends_u32le _ _).trans e4
    have e2 := (Writer.extends_u32le _ _).trans e3
    have e1 := (Writer.extends_u32le _ _).trans e2
    have f0 := Framing.Front.start b (32 + r.payload.size) "AppKit transfer"
    obtain ⟨r1,t1,f1⟩ := f0.write32 e1
    obtain ⟨r2,t2,f2⟩ := f1.write32 e2
    obtain ⟨r3,t3,f3⟩ := f2.write32 e3
    obtain ⟨r4,t4,f4⟩ := f3.write32 e4
    obtain ⟨r5,t5,f5⟩ := front_write f4 e6
    obtain ⟨r6,t6,f6⟩ := front_write f5 e8
    obtain ⟨r7,t7,f7⟩ := f6.writeBytes e9
    have rest : r6.remaining = r.payload.size := by
      rw [f6.left,total]
      exact (congrArg (32 + r.payload.size - ·) r.header_size).trans (by omega)
    have over : r7.remaining = 0 := by
      have e : ((r.header).append r.payload).size = 32 + r.payload.size := r.record_size
      exact f7.left.trans (by rw [total]; exact (congrArg (32 + r.payload.size - ·) e).trans (by omega))
    have fits := check_ok.2 ⟨(show b.size ≤ lim.get .displayReply by rw [total]; exact fits1),
      (show b.size ≤ Limits.default.get .displayReply by rw [total]; exact fits2)⟩
    have room := check_ok.2 ⟨room1,room2⟩
    have finish := Framing.discard_done over
    have zero : ByteArray.empty.size = 0 := rfl
    rcases r with ⟨op,serial,outcome⟩
    rcases op with _ | _ | ⟨_ | _ | _⟩ <;> rcases outcome with payload | _ | _ <;>
      simp only [Op.words,Outcome.status,Reply.payload,zero,reduceCtorEq,↓reduceIte]
        at t1 t2 t3 t4 t5 t6 t7 rest short room write alive <;>
      first
      | (simp [decode,fits,t1,t2,t3,t4,t5,t6,t7,rest,short,room,finish,alive,bind,Except.bind,pure,
          Except.pure]; done)
      | (cases ByteArray.size_eq_zero_iff.mp (write trivial)
         simp only [zero] at t7 room short rest t4
         simp [decode,fits,t1,t2,t3,t4,t5,t6,t7,rest,room,finish,alive,bind,Except.bind,pure,Except.pure])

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

/-- What an answer with this outcome is for the request that the slot was taken for. A read that succeeded
needs valid UTF-8, and its text goes to the field with this ticket, or through the callback of the original
command. A write brings no text. -/
def Completes {μ ε : Type} (r : Commands.Receipt μ ε) : Transfer.Outcome → Completion μ → Prop
  | .cancelled, c => c = .cancelled
  | .failed, c => c = .failed
  | .success bytes, c =>
    match r.request.ticket?,r.command with
    | some ticket,_ => Utf8.validate bytes = true ∧ c = .field ticket (Utf8.decode bytes)
    | none,.clipboardRead k => Utf8.validate bytes = true ∧ c = .pasted (k (Utf8.decode bytes))
    | none,_ => c = .copied

private theorem State.dispatch_waits {μ ε : Type} {lim : Limits} {s waiting : State μ lim}
    {c : Transfer.Clock lim} {r : Commands.Receipt μ ε} {packet : Transfer.Packet}
    (h : s.dispatch c r = .ok (waiting,packet)) :
    packet.serial ≠ 0 ∧ 32 ≤ lim.displayReply ∧ ∃ p, waiting.pending = some p ∧ p.op = packet.op ∧
      match r.request.ticket?,r.command with
      | some ticket,_ => p = .field ticket
      | none,.clipboardRead k => p = .paste k
      | none,_ => p = .copy := by
  obtain ⟨send,_,_⟩ := State.dispatch_submit h
  obtain ⟨room,serial,_⟩ := Transfer.submit_checked send
  have alive : packet.serial ≠ 0 := by
    rw [serial]
    intro z
    apply room
    apply UInt64.toNat.inj
    have := congrArg UInt64.toNat z
    have lt := s.serial.toNat_lt
    simp only [UInt64.toNat_add] at this
    change (s.serial.toNat + 1) % 18446744073709551616 = 0 at this
    change s.serial.toNat = 18446744073709551615
    omega
  have fits : 32 ≤ lim.displayReply := by
    simp only [Transfer.submit,bind,Except.bind] at send
    repeat' first | contradiction | split at send
    all_goals
      have fits := (Transfer.check_ok.1 (by assumption)).1
      simp only [Limits.get] at fits
      omega
  refine ⟨alive,fits,?_⟩
  clear alive fits serial room
  obtain ⟨command,request⟩ := r
  cases request with
  | clipboardRead reply =>
    simp only [Transfer.submit,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at send
    simp only [State.dispatch,Commands.Request.ticket?,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at h
    repeat' split at send
    all_goals try contradiction
    all_goals cases send
    all_goals simp only at h
    all_goals repeat' split at h
    all_goals first | contradiction | (cases h; exact ⟨_,rfl,rfl,rfl⟩)
  | fieldPaste ticket =>
    obtain ⟨_,field,_⟩ := State.dispatch_pending h
    obtain ⟨waits,sent⟩ := field ticket rfl
    exact ⟨_,waits,by rw [sent]; rfl,rfl⟩
  | privileged token op =>
    cases (Transfer.submit_checked send).2.2 with
    | read kind => rcases kind with ⟨_,e⟩ | ⟨_,e⟩ <;> cases e
    | panel _ _ _ req =>
      cases req
      simp only [State.dispatch,Clipboard.accepted,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at h
      repeat' split at h
      all_goals contradiction
    | write _ _ _ req auth kind =>
      cases req
      cases command <;>
        simp only [State.dispatch,Commands.Request.ticket?,bind,Except.bind,pure,Except.pure,throw,throwThe,
          MonadExceptOf.throw] at h
      case clipboardRead =>
        simp only [Transfer.Clock.authorize,Cmd.execute,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
          at auth
        repeat' split at auth
        all_goals contradiction
      case clipboardWrite =>
        repeat' split at h
        all_goals first | contradiction | (cases h; exact ⟨_,rfl,kind.symm,rfl⟩)
      all_goals
        repeat' split at h
        all_goals contradiction
  | _ => simp [Transfer.submit,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at send; repeat' split at send
         all_goals contradiction

private theorem clip_text {lim : Limits} {bytes : ByteArray} {q : Clipboard.Payload lim}
    (h : Clipboard.decode lim bytes = .ok q) : Utf8.validate bytes = true ∧ q.text = Utf8.decode bytes := by
  have same := Clipboard.decode_bytes _ _ h
  exact ⟨same ▸ q.valid,by rw [Clipboard.Payload.text,same]⟩

private theorem clip_ok {lim : Limits} {bytes : ByteArray} (small : bytes.size ≤ lim.clipboard)
    (valid : Utf8.validate bytes = true) :
    ∃ q, Clipboard.decode lim bytes = .ok q ∧ q.text = Utf8.decode bytes :=
  ⟨⟨bytes,small,valid⟩,by simp [Clipboard.decode,small,valid],rfl⟩

/-- The answers that end a wait, and what each of them is: exactly the records of a reply with the operation
and the serial of the submission that hold the limits, with the outcome of the record. The slot is then free
and keeps its serial. -/
theorem State.receive_iff {μ ε : Type} {lim : Limits} {s waiting done : State μ lim}
    {c : Transfer.Clock lim} {r : Commands.Receipt μ ε} {packet : Transfer.Packet}
    (h : s.dispatch c r = .ok (waiting,packet)) (b : ByteArray) (result : Completion μ) :
    waiting.receive b = .ok (done,some result) ↔ ∃ outcome,
      let reply : Transfer.Reply := ⟨packet.op,packet.serial,outcome⟩
      b = reply.record ∧ reply.Fits lim ∧ Completes r outcome result ∧
        done = (waiting.cancel waiting.serial).1 := by
  obtain ⟨_,_,p,waits,op,kind⟩ := State.dispatch_waits h
  have serial := (State.dispatch_submit h).2.1
  have free : (waiting.cancel waiting.serial).1 = ⟨waiting.serial,none⟩ := by
    simp [State.cancel,waits,Id.run,pure]
  have plain : ∀ mode, packet.op ≠ .panel mode := by
    intro mode e
    rw [e] at op
    cases p <;> cases op
  have means : ∀ bytes, Completes r (.success bytes) result ↔ match (generalizing := false) p with
      | .copy => result = .copied
      | .paste k => Utf8.validate bytes = true ∧ result = .pasted (k (Utf8.decode bytes))
      | .field ticket => Utf8.validate bytes = true ∧ result = .field ticket (Utf8.decode bytes) := by
    intro bytes
    clear waits op
    simp only [Completes]
    generalize r.request.ticket? = asked at kind ⊢
    generalize r.command = command at kind ⊢
    cases asked
    · cases command <;> (dsimp only at kind; subst kind; exact Iff.rfl)
    · dsimp only at kind; subst kind; exact Iff.rfl
  rw [free,← op,← serial]
  clear op kind plain
  constructor
  · intro got
    simp only [State.receive,waits,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at got
    split at got
    · contradiction
    rename_i reply read
    obtain ⟨record,fits⟩ := (Transfer.decode_iff lim b reply).1 read
    rcases reply with ⟨o,n,outcome⟩
    dsimp only at got
    split at got
    · first | contradiction | (split at got <;> contradiction)
    split at got
    · contradiction
    split at got
    · contradiction
    split at got
    · cases got
    split at got
    · contradiction
    rename_i n_ o_
    have n_ : n = waiting.serial := by simpa using n_
    have o_ : o = p.op := by simpa using o_
    subst n_ o_
    refine ⟨outcome,record,fits,?_⟩
    split at got
    · cases got; exact ⟨rfl,rfl⟩
    · cases got; exact ⟨rfl,rfl⟩
    · rw [means]
      split at got
      · cases got; exact ⟨rfl,rfl⟩
      all_goals
        split at got
        · contradiction
        · cases got
          obtain ⟨valid,text⟩ := clip_text (by assumption)
          exact ⟨⟨valid,by rw [text]⟩,rfl⟩
  · rintro ⟨outcome,rfl,fits,means',rfl⟩
    have read := (Transfer.decode_iff lim _ _).2 ⟨rfl,fits⟩
    generalize Transfer.Reply.record _ = b at read
    have same : ¬ waiting.serial < waiting.serial := UInt64.lt_irrefl _
    have small := fits.2.2.1
    simp only [Transfer.Reply.payload] at small
    simp only [State.receive,read,waits,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    cases outcome with
    | cancelled | failed =>
      cases means'
      cases p <;> simp [Pending.op,same]
    | success bytes =>
      rw [means] at means'
      cases p with
      | copy => cases means'; simp [Pending.op,same]
      | paste k | field ticket =>
        obtain ⟨valid,rfl⟩ := means'
        obtain ⟨q,ok,text⟩ := clip_ok (lim := lim) small valid
        simp [Pending.op,same,ok,text]

/-- The answers that have no effect: those of an older transaction of this service. -/
theorem State.receive_old {μ ε : Type} {lim : Limits} {s waiting done : State μ lim}
    {c : Transfer.Clock lim} {r : Commands.Receipt μ ε} {packet : Transfer.Packet}
    (h : s.dispatch c r = .ok (waiting,packet)) (b : ByteArray) :
    waiting.receive b = .ok (done,none) ↔ done = waiting ∧ ∃ reply, Transfer.decode lim b = .ok reply ∧
      (∀ mode, reply.op ≠ .panel mode) ∧ reply.serial < packet.serial := by
  obtain ⟨_,_,p,waits,_⟩ := State.dispatch_waits h
  rw [← (State.dispatch_submit h).2.1]
  simp only [State.receive,waits,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  constructor
  · intro got
    repeat' split at got
    all_goals first | contradiction | (cases got; done) | skip
    all_goals cases got
    rename_i v read _ plain _ high other
    exact ⟨rfl,v,read,fun mode e => plain mode e,
      UInt64.lt_of_le_of_ne (UInt64.not_lt.1 high) (by simpa using other)⟩
  · rintro ⟨rfl,reply,read,plain,old⟩
    have low : ¬ reply.serial > done.serial := fun hi => UInt64.lt_asymm old hi
    have other : reply.serial ≠ done.serial := UInt64.ne_of_lt old
    rcases reply with ⟨_ | _ | mode,serial,outcome⟩
    · simp [read,low,other]
    · simp [read,low,other]
    · exact absurd rfl (plain mode)

/-- Whatever was asked for, the slot can be finished by a refusal, by a cancellation and by a success without
bytes: each has a record that the slot takes. So no limit that lets a request out closes the way back. -/
theorem State.receive_exists {μ ε : Type} {lim : Limits} {s waiting : State μ lim}
    {c : Transfer.Clock lim} {r : Commands.Receipt μ ε} {packet : Transfer.Packet}
    (h : s.dispatch c r = .ok (waiting,packet)) (outcome : Transfer.Outcome)
    (plain : outcome = .failed ∨ outcome = .cancelled ∨ outcome = .success .empty) :
    ∃ done result, waiting.receive (⟨packet.op,packet.serial,outcome⟩ : Transfer.Reply).record =
      .ok (done,some result) ∧ Completes r outcome result ∧ done.busy = false := by
  obtain ⟨alive,room,_⟩ := State.dispatch_waits h
  have most : 32 ≤ Limits.default.displayReply := by decide
  have fits : (⟨packet.op,packet.serial,outcome⟩ : Transfer.Reply).Fits lim := by
    have none_ : (⟨packet.op,packet.serial,outcome⟩ : Transfer.Reply).payload.size = 0 := by
      rcases plain with rfl | rfl | rfl <;> rfl
    simp only [Transfer.Reply.Fits,none_]
    exact ⟨alive,fun _ => trivial,Nat.zero_le _,Nat.zero_le _,room,most⟩
  obtain ⟨result,means⟩ : ∃ result, Completes r outcome result := by
    rcases plain with rfl | rfl | rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · have valid : Utf8.validate .empty = true := by decide
      simp only [Completes]
      split
      · exact ⟨_,valid,rfl⟩
      · exact ⟨_,valid,rfl⟩
      · exact ⟨_,rfl⟩
  have got := (State.receive_iff h _ result (done := (waiting.cancel waiting.serial).1)).2
    ⟨outcome,rfl,fits,means,rfl⟩
  exact ⟨_,result,got,means,State.receive_free got⟩

/-- The bytes that this reply makes the slot read as a text: those of a success for a read that waits. -/
def State.reads {μ : Type} {lim : Limits} (s : State μ lim) (reply : Transfer.Reply) : Option ByteArray :=
  match s.pending,reply.outcome with
  | some (.paste _),.success bytes | some (.field _),.success bytes =>
    if reply.op = .read ∧ reply.serial = s.serial then some bytes else none
  | _,_ => none

/-- What the slot does with a reply when its text is known (`none` if `reads` gives no bytes). Here is no pass over any
bytes. -/
def State.finish {μ : Type} {lim : Limits} (s : State μ lim) (reply : Transfer.Reply) (text : Option String) :
    Result (State μ lim × Option (Completion μ)) := do
  if reply.op matches .panel _ then throw (.protocol "pasteboard" "unexpected service")
  if reply.serial > s.serial then throw (.protocol "pasteboard" "future reply")
  let some p := s.pending | return (s,none)
  if reply.serial != s.serial then return (s,none)
  if reply.op != p.op then throw (.protocol "pasteboard" "operation mismatch")
  let done : State μ lim := ⟨s.serial,none⟩
  match reply.outcome,p,text with
  | .cancelled,_,_ => return (done,some .cancelled)
  | .failed,_,_ => return (done,some .failed)
  | .success _,.copy,_ => return (done,some .copied)
  | .success _,.paste k,some t => return (done,some (.pasted (k t)))
  | .success _,.field ticket,some t => return (done,some (.field ticket t))
  | .success _,_,none => return (s,none)

/-- `State.receive` in its steps: the reply, the text if there is one, and the rest. So its passes over the bytes are those of
`Transfer.decode` and one `Clipboard.decode`. -/
theorem State.receive_steps {μ : Type} {lim : Limits} (s : State μ lim) (b : ByteArray) :
    s.receive b = (do
      let reply ← Transfer.decode lim b
      let text ← match s.reads reply with
        | none => pure none
        | some bytes => (fun p => some p.text) <$> Clipboard.decode lim bytes
      s.finish reply text) := by
  unfold State.receive
  cases Transfer.decode lim b with
  | error => rfl
  | ok reply =>
    obtain ⟨op,serial,outcome⟩ := reply
    obtain ⟨last,pending⟩ := s
    simp only [bind,Except.bind,pure,Except.pure,State.reads,State.finish]
    by_cases order : serial > last
    · have other : serial ≠ last := by rintro rfl; exact UInt64.lt_irrefl _ order
      cases op <;> cases pending with
      | none => cases outcome <;> simp [order]
      | some p => cases p <;> cases outcome <;> simp [order,other]
    · by_cases same : serial = last
      · subst same
        cases op <;> cases pending with
        | none => cases outcome <;> simp
        | some p =>
          cases p <;> cases outcome <;> simp [Pending.op] <;>
            (rename_i bytes; cases Clipboard.decode lim bytes <;> first | rfl | simp [Functor.map,Except.map])
      · cases op <;> cases pending with
        | none => cases outcome <;> simp [order]
        | some p => cases p <;> cases outcome <;> simp [order,same]

/-- The text comes from the payload. -/
theorem State.reads_payload {μ : Type} {lim : Limits} {s : State μ lim} {reply : Transfer.Reply} {bytes : ByteArray}
    (h : s.reads reply = some bytes) : bytes = reply.payload := by
  obtain ⟨op,serial,outcome⟩ := reply
  unfold State.reads at h
  split at h <;> first | contradiction | skip
  all_goals
    rename_i same
    dsimp only at same
    subst same
    split at h
    · cases h; rfl
    · contradiction

end LeanGtk.Mac.Pasteboard

import LeanGtk.App.Clipboard
import LeanGtk.Backend.X11.Wire.Reply

/-! # Bounded selection conversion (Plan.md §4.10 B-7, §4.11 C-1)

[ICCCM §§2.6–2.7](https://www.x.org/releases/X11R7.7/doc/xorg-docs/icccm/icccm.html).
Each pending conversion belongs to one requestor property. Reserve that
slot until completion or cancellation. The session matches notifications,
reads whole properties and provides the payload budget after wire overhead.
Drop pending state on refusal, error, timeout, peer loss or cancellation.
-/

namespace LeanGtk.X11.Selection
open Clipboard Bytes Wire

variable {lim : Limits}

/-- The non-core atoms interned by the session, in the order of atomNames. -/
structure Atoms where
  clipboard : UInt32
  targets : UInt32
  utf8 : UInt32
  incr : UInt32
  deriving DecidableEq, Repr

/-- PRIMARY and ATOM are predefined as 1 and 4. -/
def atomNames : List ByteArray :=
  ["CLIPBOARD","TARGETS","UTF8_STRING","INCR"].map String.toUTF8

/-- Resolve the selection independently of the conversion target. -/
def Atoms.selection (a : Atoms) : Channel → UInt32
  | .clipboard => a.clipboard
  | .primary => 1

/-- Supported conversion targets. INCR is a transport type. -/
inductive Target where
  | targets | utf8
  deriving DecidableEq, Repr

/-- Resolve the target for ConvertSelection or SelectionNotify. -/
def Atoms.target (a : Atoms) : Target → UInt32
  | .targets => a.targets
  | .utf8 => a.utf8

/-- Conversion identity. A property of None must be resolved before use. -/
structure Id where
  channel : Channel
  target : Target
  requestor : UInt32
  property : UInt32
  deriving DecidableEq, Repr

private def check (a : Atoms) (id : Id) : Result Unit := do
  let atoms := [a.clipboard,a.targets,a.utf8,a.incr]
  if atoms.any (· ≤ 68) || !decide atoms.Nodup then
    throw (.protocol "X11" "invalid selection atoms")
  if id.requestor == 0 || id.property == 0 then
    throw (.invalidArgument "missing selection requestor or property")

/-- Independent contents after successful ownership requests. A pending
send retains its original snapshot when ownership subsequently changes. -/
structure Board (lim : Limits) where
  clipboard : Option (Payload lim) := none
  primary : Option (Payload lim) := none

/-- Replace the confirmed contents or clear the channel on SelectionClear. -/
def Board.set (board : Board lim) (c : Channel) (value : Option (Payload lim)) : Board lim :=
  match c with
  | .primary => {board with primary := value}
  | .clipboard => {board with clipboard := value}

private def format : Target → UInt8
  | .targets => 32
  | .utf8 => 8

private def propertyType (a : Atoms) : Target → UInt32
  | .targets => 4
  | .utf8 => a.utf8

/-- An incremental sender waiting for the next deletion acknowledgement. -/
structure Sender (lim : Limits) where
  private mk ::
  id : Id
  typeAtom : UInt32
  bytes : ByteArray
  offset : Nat
  chunk : Nat
  bounded : bytes.size ≤ lim.clipboard
  cursor : offset ≤ bytes.size
  positive : 0 < chunk
  fits : chunk ≤ lim.displayReply

/-- One property write. Send SelectionNotify only after the first write
succeeds. A pending sender waits for PropertyNotify(Deleted). -/
structure Write (lim : Limits) where
  typeAtom : UInt32
  format : UInt8
  bytes : ByteArray
  pending : Option (Sender lim)
  bounded : bytes.size ≤ lim.clipboard
  fits : bytes.size ≤ lim.displayReply

/-- Convert a supported request using the current channel. The caller
supplies the negotiated maximum property payload, excluding headers. -/
def Board.offer (board : Board lim) (a : Atoms) (id : Id) (capacity : Nat) :
    Result (Write lim) := do
  check a id
  let some p := (if id.channel == .primary then board.primary else board.clipboard)
    | throw (.notFound "selection owner")
  let bytes := match id.target with
    | .utf8 => p.bytes
    | .targets => ((Writer.empty 8).u32le a.targets |>.u32le a.utf8).bytes
  let cap := min capacity lim.displayReply
  let ty := propertyType a id.target
  let fmt := format id.target
  if h : bytes.size ≤ lim.clipboard then
    if small : bytes.size ≤ cap then
      return ⟨ty,fmt,bytes,none,h,by unfold cap at small; omega⟩
    else if header : 4 ≤ cap then
      if bytes.size > 0xffffffff then throw (.unsupported "selection exceeds INCR size field")
      let chunk := if id.target == .targets then cap / 4 * 4 else cap
      let state : Sender lim := ⟨id,ty,bytes,0,chunk,h,Nat.zero_le _,
        by unfold chunk; split <;> omega,by unfold chunk cap; split <;> omega⟩
      let hint := ((Writer.empty 4).u32le bytes.size.toUInt32).bytes
      have len : hint.size = 4 := rfl
      return ⟨a.incr,32,hint,some state,by omega,by unfold cap at header; omega⟩
    throw (.invalidArgument "selection property cannot hold INCR header")
  throw (.limitExceeded .clipboard bytes.size lim.clipboard)

/-- One matching deletion releases exactly one chunk. The last data chunk
also waits for deletion, then sends the zero-length terminator. -/
def Sender.deleted (s : Sender lim) (window property : UInt32) : Result (Write lim) := do
  if (window,property) != (s.id.requestor,s.id.property) then
    throw (.protocol "X11" "unexpected selection deletion")
  if s.offset == s.bytes.size then
    return ⟨s.typeAtom,format s.id.target,.empty,none,by simp,by simp⟩
  let stop := min (s.offset + s.chunk) s.bytes.size
  let data := s.bytes.extract s.offset stop
  let next := {s with offset := stop, cursor := Nat.min_le_right ..}
  have bound := s.bounded
  have fits := s.fits
  return ⟨s.typeAtom,format s.id.target,data,some next,
    by simp only [data,stop,ByteArray.size_extract]; omega,
    by simp only [data,stop,ByteArray.size_extract]; omega⟩

/-- A successful deletion either emits the terminator at the exact end
or forwards a nonempty contiguous slice and strictly reduces remaining work. -/
theorem Sender.progress (s : Sender lim) (window property : UInt32) (w : Write lim)
    (ok : s.deleted window property = .ok w) :
    (window,property) = (s.id.requestor,s.id.property) ∧ w.bytes.size ≤ s.chunk ∧
    match w.pending with
    | none => s.offset = s.bytes.size ∧ w.bytes.size = 0
    | some t =>
      t.id = s.id ∧ t.bytes = s.bytes ∧ t.offset = s.offset + w.bytes.size ∧
      w.bytes = s.bytes.extract s.offset t.offset ∧
      t.bytes.size - t.offset < s.bytes.size - s.offset := by
  simp only [deleted,pure,Except.pure] at ok
  split at ok
  · contradiction
  next matched =>
    refine ⟨by simpa using matched,?_⟩
    have := s.cursor
    have := s.positive
    split at ok
    · next h => cases ok; simp [beq_iff_eq.mp h]
    · rename_i ne
      simp only [beq_iff_eq] at ne
      cases ok
      simp only [ByteArray.size_extract]
      exact ⟨by omega,trivial,trivial,by omega,trivial,by omega⟩

/-- Property value returned by a whole-property read of this write. -/
def Write.reply (w : Write lim) : ReplyData := .property w.format w.typeAtom 0 w.bytes

/-- Expect a SelectionNotify first and then only PropertyNotify(NewValue). -/
inductive Change where
  | notify | chunk
  deriving DecidableEq, Repr

/-- Only a complete conversion is available to the caller. -/
inductive Delivery (lim : Limits) where
  | text (value : Payload lim)
  | targets (offersUtf8 : Bool)

/-- Reassembly state. An INCR announcement supplies a lower bound,
never an allocation size. -/
structure Receiver (lim : Limits) where
  private mk ::
  atoms : Atoms
  id : Id
  lower : Option Nat
  bytes : ByteArray
  bounded : bytes.size ≤ lim.clipboard

/-- Begin a conversion with an empty property on the requestor. -/
def Receiver.start (lim : Limits) (a : Atoms) (id : Id) : Result (Receiver lim) := do
  check a id
  return ⟨a,id,none,.empty,by simp⟩

/-- Upper bound on transitions returning another pending receiver. -/
def Receiver.remaining (s : Receiver lim) : Nat :=
  if s.lower.isSome then lim.clipboard - s.bytes.size else lim.clipboard + 1

/-- A successful read either consumes fuel or completes the conversion.
The initial INCR marker contributes no data bytes. -/
inductive Read (s : Receiver lim) (data : ByteArray) where
  | more (next : Receiver lim) (same : next.id = s.id)
      (progress : next.remaining < s.remaining)
      (exact : next.bytes = if s.lower.isSome then s.bytes ++ data else ByteArray.empty)
  | done (value : Delivery lim)
      (exact : ∀ p, value = .text p → p.bytes = s.bytes ++ data ∧ s.id.target = .utf8)

/-- The bytes of a GetProperty reply. All other replies are rejected. -/
def dataOf : ReplyData → ByteArray
  | .property _ _ _ b => b
  | _ => .empty

private def offers (a : Atoms) (bytes : ByteArray) : Decoder Bool := do
  let mut found := false
  for _ in [:bytes.size / 4] do
    let atom ← Reader.u32le
    if atom == 0 then throw (.protocol "X11" "null TARGETS item")
    found := found || atom == a.utf8
  return found

private def Receiver.read (s : Receiver lim) (change : Change) (reply : ReplyData) :
    Result (Read s (dataOf reply)) := do
  if (change == .chunk) != s.lower.isSome then
    throw (.protocol "X11" "unexpected selection phase")
  let .property fmt ty 0 _ := reply | throw (.protocol "X11" "expected a whole property")
  let b := dataOf reply
  lim.check .displayReply b.size
  if ty == s.atoms.incr then
    if first : s.lower = none then
      if fmt != 32 || b.size != 4 then throw (.protocol "X11" "invalid INCR size")
      let (hint,_) ← Reader.u32le (Reader.ofBytes b "INCR")
      lim.check .clipboard hint.toNat
      let next : Receiver lim := ⟨s.atoms,s.id,some hint.toNat,.empty,by simp⟩
      return .more next rfl (by simp [remaining,next,first]) (by simp [first,next])
    throw (.protocol "X11" "nested INCR")
  if fmt != format s.id.target || ty != propertyType s.atoms s.id.target ||
      (s.id.target == .targets && b.size % 4 != 0) then
    throw (.protocol "X11" "invalid selection property type or format")
  if size : s.bytes.size + b.size ≤ lim.clipboard then
    let bytes := s.bytes ++ b
    if pending : s.lower.isSome ∧ b.size > 0 then
      let next := {s with bytes, bounded := by simpa [bytes] using size}
      return .more next rfl
        (by simp [remaining,next,pending.1,bytes]; have := pending.2; omega)
        (by simp [next,pending.1,bytes,b])
    if bytes.size < s.lower.getD 0 then throw (.protocol "X11" "short INCR transfer")
    match target : s.id.target with
    | .targets =>
      let (found,_) ← offers s.atoms bytes (Reader.ofBytes bytes "TARGETS")
      return .done (.targets found) (by intro p eq; contradiction)
    | .utf8 =>
      match h : Clipboard.decode lim bytes with
      | .error err => throw err
      | .ok p =>
        return .done (.text p) (by intro x eq; cases eq; exact ⟨decode_bytes _ _ h,target⟩)
  throw (.limitExceeded .clipboard (s.bytes.size + b.size) lim.clipboard)

/-- Feed one complete property fetched with deletion enabled. Any failure
ends this conversion. Only a successful pending result waits for new data. -/
def Receiver.step (s : Receiver lim) (id : Id) (change : Change) (reply : ReplyData) :
    Result (Read s (dataOf reply)) :=
  if id = s.id then s.read change reply
  else .error (.protocol "X11" "mismatched selection identity")

end LeanGtk.X11.Selection

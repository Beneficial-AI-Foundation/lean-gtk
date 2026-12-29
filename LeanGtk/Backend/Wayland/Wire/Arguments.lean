import LeanGtk.Backend.Wayland.Wire.Frame

/-! # Wayland argument codec (Plan.md §3.4, §4.10 B-1/B-2)

[Wire format](https://wayland.freedesktop.org/docs/book/Protocol.html#wire-format).
The client selects a schema by object, opcode and interface version. FD
arguments are positions in the descriptor queue, in wire order, with no
inline bytes. The transport may receive them before or after the message.
Padding bytes are unspecified on input and always zero on output.
-/

namespace LeanGtk.Wayland.Wire
open Bytes

/-- Argument layout supplied by the interface definition. Dynamic new_id
includes an interface string and version, as in wl_registry.bind. -/
inductive ArgType where
  | int | uint | fixed | array | fd | newId | dynamicId
  | object (nullable : Bool)
  | string (nullable : Bool)
  deriving DecidableEq, Repr

/-- Fixed is the signed numerator in units of 1/256. An object ID of zero
denotes null on a nullable argument. FD slots are zero-based per message. -/
inductive Arg where
  | int (value : Int32)
  | uint (value : UInt32)
  | fixed (raw : Int32)
  | array (bytes : ByteArray)
  | fd (slot : Nat)
  | newId (id : UInt32)
  | dynamicId (name : String) (version id : UInt32)
  | object (id : UInt32)
  | string (value : Option String)
  deriving DecidableEq

/-- Object, opcode and ordered parameters of one request or event. -/
structure Schema where
  objectId : UInt32
  opcode : UInt16
  types : List ArgType
  deriving DecidableEq, Repr

/-- Number of ancillary slots to consume from the queue, independent of bytes. -/
def Schema.slots (s : Schema) : Nat := s.types.count .fd

namespace Arguments

private def bad (pos : Nat) (why : String) := Error.malformed "Wayland arguments" pos why

/-- A word that must not be zero. -/
def nonzero (e : Endian) (r : Reader) : Result (UInt32 × Reader) := do
  let (n,next) ← e.read32 r
  if n == 0 then throw (bad r.pos "expected nonzero word")
  return (n,next)

/-- This many bytes and their padding. -/
def data (r : Reader) (n : Nat) : Result (ByteArray × Reader) := do
  let (b,next) ← r.bytesN n
  let (_,done) ← next.align 4
  return (b,done)

/-- A string with its length and its terminator. Length zero is null. -/
def text (e : Endian) (r : Reader) (nullable : Bool) :
    Result (Option String × Reader) := do
  let (n,start) ← e.read32 r
  if n == 0 then
    if nullable then return (none,start)
    throw (bad r.pos "null string")
  let (b,after) ← start.bytesN (n.toNat-1)
  let (z,last) ← after.u8
  if z != 0 || b.data.contains 0 then throw (bad start.pos "invalid string terminator")
  let some s := String.fromUTF8? b | throw (bad start.pos "invalid UTF-8")
  let (_,done) ← last.align 4
  return (some s,done)

/-- One argument of this type. `slot` numbers the descriptors. -/
def one (e : Endian) (t : ArgType) (slot : Nat) (r : Reader) :
    Result (Arg × Reader) := do
  match t with
  | .fd => return (.fd slot,r)
  | .string nullable =>
    let (s,next) ← text e r nullable
    return (.string s,next)
  | .array =>
    let (n,start) ← e.read32 r
    let (b,next) ← data start n.toNat
    return (.array b,next)
  | .dynamicId =>
    let (some name,a) ← text e r false | throw (bad r.pos "missing interface")
    if name.isEmpty then throw (bad r.pos "empty interface")
    let (version,b) ← nonzero e a
    let (id,next) ← nonzero e b
    return (.dynamicId name version id,next)
  | .newId =>
    let (id,next) ← nonzero e r
    return (.newId id,next)
  | .object nullable =>
    let (id,next) ← if nullable then e.read32 r else nonzero e r
    return (.object id,next)
  | .int | .uint | .fixed =>
    let (x,next) ← e.read32 r
    return (if t == .int then .int x.toInt32 else if t == .fixed then .fixed x.toInt32 else .uint x,next)

/-- The arguments of a body in order, and the reader after them. -/
def parse (e : Endian) (s : Schema) (f : Frame) : Result (List Arg × Reader) := do
  if f.objectId != s.objectId || f.opcode != s.opcode then throw (bad 0 "wrong object or opcode")
  let mut slot := 0
  let mut args := []
  let mut r := Reader.ofBytes f.body "Wayland arguments"
  for t in s.types do
    let (x,next) ← one e t slot r
    if t == .fd then slot := slot + 1
    args := x::args
    r := next
  return (args.reverse,r)

/-- FD slots are consecutive from zero, including when ordinary arguments
separate them. Their number must agree with the interface schema. -/
def ordered (args : List Arg) (count : Nat) : Bool := Id.run do
  let mut next := 0
  for x in args do
    if let .fd n := x then
      if n != next then return false
      next := next + 1
  return next == count

/-- Read a framed body with an exact argument count and no trailing bytes.
No access to ancillary data is needed to check slot numbering. -/
def unpack (lim : Limits) (e : Endian) (s : Schema) (f : Frame) : Result (List Arg) :=
  match f.header.check lim 0 with
  | .error err => .error err
  | .ok () => match lim.check .nodes s.types.length with
    | .error err => .error err
    | .ok () => match parse e s f with
      | .error err => .error err
      | .ok (args,r) =>
        if r.pos = f.body.size ∧ args.length = s.types.length ∧ s.slots ≤ args.length ∧
            ordered args s.slots = true ∧ f.objectId = s.objectId ∧ f.opcode = s.opcode then
          .ok args
        else .error (bad r.pos "trailing bytes or invalid arguments")

/-- Successful typed decoding consumes the exact argument buffer and
accounts for every descriptor within the argument budget. -/
def Consumed (lim : Limits) (e : Endian) (s : Schema) (f : Frame) (args : List Arg) : Prop :=
  f.header.Valid lim ∧ f.objectId = s.objectId ∧ f.opcode = s.opcode ∧
  s.slots ≤ args.length ∧ args.length = s.types.length ∧ args.length ≤ lim.nodes ∧
  ordered args s.slots = true ∧ ∃ r, parse e s f = .ok (args,r) ∧ r.pos = f.body.size

/-- All body validation checks survive the successful result. -/
theorem unpack_ok {lim : Limits} {e : Endian} {s : Schema} {f : Frame} {args : List Arg}
    (ok : unpack lim e s f = .ok args) : Consumed lim e s f args := by
  unfold unpack at ok
  split at ok <;> try contradiction
  rename_i hv
  split at ok <;> try contradiction
  rename_i hl
  split at ok <;> try contradiction
  rename_i xs r hr
  split at ok <;> try contradiction
  next h =>
    cases ok
    obtain ⟨pos,len,count,ord,obj,op⟩ := h
    exact ⟨(Frame.Header.check_iff ..).mp hv,obj,op,count,len,
      len.symm ▸ (Limits.check_eq_ok_iff ..).mp hl,ord,r,hr,pos⟩

private def checkSize (lim : Limits) (n : Nat) : Result Unit := do
  lim.check .displayReply (8+n)
  if 8+n > 65532 then throw (.invalidArgument "oversized Wayland frame")

private def putText (lim : Limits) (e : Endian) (w : Writer) (str : String) : Result Writer := do
  let n := str.utf8ByteSize + 1
  checkSize lim (w.size+4+n)
  return (((e.write32 w n.toUInt32).append str.toUTF8).u8 0).align 4

private def put (lim : Limits) (e : Endian) (w : Writer) (arg : Arg) : Result Writer := do
  match arg with
  | .fd _ => return w
  | .string none => return e.write32 w 0
  | .string (some str) => putText lim e w str
  | .array b =>
    checkSize lim (w.size+4+b.size)
    return ((e.write32 w b.size.toUInt32).append b).align 4
  | .dynamicId name ver id =>
    let w ← putText lim e w name
    return e.write32 (e.write32 w ver) id
  | .object x | .newId x | .uint x => return e.write32 w x
  | .int x | .fixed x => return e.write32 w x.toUInt32

private def marshal (lim : Limits) (e : Endian) (s : Schema) (args : List Arg) : Result Frame := do
  lim.check .nodes args.length
  let mut w := Writer.empty 0
  for x in args do
    w ← put lim e w x
    checkSize lim w.size
  return ⟨s.objectId,s.opcode,w.bytes⟩

/-- Check the emitted argument bytes against the schema before release.
This catches type mismatches even when two layouts have identical bytes. -/
def pack (lim : Limits) (e : Endian) (s : Schema) (args : List Arg) : Result Frame :=
  match marshal lim e s args with
  | .error err => .error err
  | .ok f => match unpack lim e s f with
    | .error err => .error err
    | .ok actual =>
      if actual == args then .ok f
      else .error (.invalidArgument "wrong Wayland argument types or slots")

/-- The checked writer preserves typed values and descriptor order. -/
theorem unpack_pack {lim : Limits} {e : Endian} {s : Schema} {f : Frame} {args : List Arg}
    (ok : pack lim e s args = .ok f) : unpack lim e s f = .ok args := by
  unfold pack at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next actual h =>
    split at ok <;> try contradiction
    next eq =>
      cases ok
      rw [← eq_of_beq eq]
      exact h

/-- Serialize one request. Send the schema's slots separately in order. -/
def encode (lim : Limits) (e : Endian) (s : Schema) (args : List Arg) : Result ByteArray := do
  Frame.encode lim e (← pack lim e s args)

/-- Strict single-message decoding takes exactly the accompanying FD count. -/
def decode (lim : Limits) (e : Endian) (s : Schema) (b : ByteArray) (fds : Nat := 0) :
    Result (List Arg) := do
  if fds ≠ s.slots then throw (bad 0 "wrong ancillary descriptor count")
  unpack lim e s (← Frame.decode lim e b)

/-- Offsets are absolute. Descriptor counts are relative to the queue
head and remain independent of receive boundaries. -/
inductive Scan where
  | needBytes (endOffset : Nat)
  | needFDs (totalRequired : Nat)
  | done (args : List Arg) (next usedFDs : Nat)
  deriving DecidableEq

/-- A short descriptor queue consumes neither bytes nor slots. Surplus
descriptors are left for the next frame, even if received in this read. -/
def scan (lim : Limits) (e : Endian) (s : Schema) (b : ByteArray)
    (start : Nat := 0) (available : Nat := 0) : Result Scan := do
  match ← Frame.scan lim e b start with
  | .need n => return .needBytes n
  | .done f next =>
    let args ← unpack lim e s f
    if available < s.slots then return .needFDs s.slots
    return .done args next s.slots

/-- A frame either advances by its full extent and exact slot count, or
requires strictly more bytes or slots within the appropriate limit. -/
def Progress (lim : Limits) (e : Endian) (s : Schema) (b : ByteArray)
    (start available : Nat) : Scan → Prop
  | .needBytes n => Frame.Progress lim e b start (.need n)
  | .needFDs n => available < n ∧ n = s.slots ∧ n ≤ lim.nodes ∧
    ∃ f next args, Frame.Progress lim e b start (.done f next) ∧ Consumed lim e s f args
  | .done args next n => n = s.slots ∧ n ≤ available ∧
    ∃ f, Frame.Progress lim e b start (.done f next) ∧ Consumed lim e s f args

/-- Progress and resource bounds with an arbitrary descriptor queue. -/
theorem scan_progress {lim : Limits} {e : Endian} {s : Schema} {b : ByteArray}
    {start available : Nat} {res : Scan} (ok : scan lim e s b start available = .ok res) :
    Progress lim e s b start available res := by
  simp only [scan,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i raw hr
  cases raw with
  | need => cases ok; exact Frame.scan_progress hr
  | done f next =>
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i args h
    have valid := unpack_ok h
    split at ok
    · cases ok
      exact ⟨by assumption,rfl,Nat.le_trans valid.2.2.2.1 valid.2.2.2.2.2.1,
        f,next,args,Frame.scan_progress hr,valid⟩
    · cases ok
      exact ⟨rfl,by omega,f,Frame.scan_progress hr,valid⟩

/-- Exact decoding accounts for every descriptor and the complete frame. -/
theorem decode_ok {lim : Limits} {e : Endian} {s : Schema} {b : ByteArray}
    {fds : Nat} {args : List Arg} (ok : decode lim e s b fds = .ok args) :
    Progress lim e s b 0 fds (.done args b.size fds) := by
  simp only [decode,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next f hf => exact ⟨by omega,Nat.le_refl _,f,Frame.decode_ok hf,unpack_ok ok⟩

/-- Both decoders recover successful writes, even before additional
frames and with extra queued descriptors in the streaming case. -/
theorem encoded {lim : Limits} {e : Endian} {s : Schema} {b : ByteArray} {args : List Arg}
    (ok : encode lim e s args = .ok b) :
    (∃ f, Frame.encode lim e f = .ok b ∧ Consumed lim e s f args) ∧
    (∀ tail extra, scan lim e s (b ++ tail) 0 (s.slots+extra) =
      .ok (.done args b.size s.slots)) ∧ decode lim e s b s.slots = .ok args := by
  simp only [encode,bind,Except.bind] at ok
  split at ok <;> try contradiction
  next f hf =>
    have round := unpack_pack hf
    refine ⟨⟨f,ok,unpack_ok round⟩,fun tail extra => ?_,?_⟩
    · simp [scan,bind,Except.bind,pure,Except.pure,Frame.scan_encode ok,round]
    · simp [decode,bind,Except.bind,Frame.decode_encode ok,round]

end Arguments
end LeanGtk.Wayland.Wire

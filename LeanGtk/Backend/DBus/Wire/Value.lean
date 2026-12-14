import LeanGtk.Backend.DBus.Wire.Frame
import LeanGtk.Backend.DBus.Wire.Signature
import Std.Data.TreeSet.Basic

/-! # Checked D-Bus values (Plan.md §3.7, §4.10 B-1/B-2)

[Marshalling](https://dbus.freedesktop.org/doc/dbus-specification.html#message-protocol-marshaling).
A body or the elements of the header field array begin at an eight-byte
boundary. All subreaders keep offsets relative to that same origin. Enforce
byte, value-count and nesting budgets independently. The encoder reads
back its result before release. This proves exact recovery on success,
without claiming that every valid argument fits the caller's budget.
-/

namespace LeanGtk.DBus.Wire
open Bytes

/-- Basic values. Preserve all IEEE binary64 bit patterns, including signed
zero and NaN payloads. A UNIX_FD is only an index into the message's
separately negotiated ancillary data. The message layer checks that index. -/
inductive Atom where
  | byte (x : UInt8)
  | boolean (x : Bool)
  | int16 (x : Int16)
  | uint16 (x : UInt16)
  | int32 (x : Int32)
  | uint32 (x : UInt32)
  | int64 (x : Int64)
  | uint64 (x : UInt64)
  | double (bits : UInt64)
  | string (text : String)
  | objectPath (path : String)
  | signature (text : String)
  | unixFd (index : UInt32)
  deriving DecidableEq, Repr, Ord

/-- A signature supplies static types, even for empty arrays. Variant tags
supply one complete dynamic type. Dictionaries retain entry order. -/
inductive Value where
  | atom (a : Atom)
  | array (items : List Value)
  | record (fields : List Value)
  | dict (entries : List (Atom × Value))
  | variant (tag : String) (body : Value)

namespace Value

mutual
/-- Structural equality with exact comparison of every scalar's wire value. -/
def same : Value → Value → Bool
  | .atom a,.atom b => a == b
  | .record xs,.record ys | .array xs,.array ys => sameList xs ys
  | .dict xs,.dict ys => sameEntries xs ys
  | .variant s a,.variant t b => s == t && same a b
  | _,_ => false
termination_by a _ => sizeOf a

/-- Compare bodies in wire order. -/
def sameList : List Value → List Value → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && sameList xs ys
  | _,_ => false
termination_by a _ => sizeOf a

/-- Compare ordered dictionary keys and values. -/
def sameEntries : List (Atom × Value) → List (Atom × Value) → Bool
  | [],[] => true
  | (k,x)::xs,(l,y)::ys => k == l && same x y && sameEntries xs ys
  | _,_ => false
termination_by a _ => sizeOf a
end

mutual
/-- Successful comparison identifies the exact value. -/
theorem eq_of_same (a b : Value) (h : same a b = true) : a = b := by
  cases a <;> cases b <;> rw [same.eq_def] at h <;> try contradiction
  · exact congrArg atom (eq_of_beq h)
  · exact congrArg array (eq_of_sameList _ _ h)
  · exact congrArg record (eq_of_sameList _ _ h)
  · exact congrArg dict (eq_of_sameEntries _ _ h)
  · obtain ⟨s,v⟩ := Bool.and_eq_true_iff.mp h
    rw [eq_of_beq s,eq_of_same _ _ v]
termination_by sizeOf a

/-- Successful body comparison identifies the ordered argument list. -/
theorem eq_of_sameList (a b : List Value) (h : sameList a b = true) : a = b := by
  cases a <;> cases b <;> rw [sameList.eq_def] at h <;> try contradiction
  · obtain ⟨x,xs⟩ := Bool.and_eq_true_iff.mp h
    rw [eq_of_same _ _ x,eq_of_sameList _ _ xs]
termination_by sizeOf a

/-- Successful dictionary comparison preserves keys, values and order. -/
theorem eq_of_sameEntries (a b : List (Atom × Value)) (h : sameEntries a b = true) :
    a = b := by
  cases a <;> cases b <;> rw [sameEntries.eq_def] at h <;> try contradiction
  · rename_i x xs y ys
    cases x
    cases y
    dsimp only at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1.1,eq_of_same _ _ h.1.2,eq_of_sameEntries _ _ h.2]
termination_by sizeOf a
end

/-- A dictionary contributes both its array and an entry container. All
dynamic variant layers share the enclosing depth budget. -/
def within (level : Nat) (v : Value) : Bool :=
  match v with
  | .atom _ => true
  | .array xs | .record xs => level > 0 && xs.all (within (level-1))
  | .dict entries => level ≥ 2 && entries.all (fun e => within (level-2) e.2)
  | .variant _ body => level > 0 && within (level-1) body
termination_by sizeOf v
decreasing_by
  all_goals simp <;> try omega
  all_goals
    rename_i h
    have hh := List.sizeOf_lt_of_mem h
    first | omega | (cases e; simp at *; omega)


private def bad (r : Reader) (why : String) := Error.malformed r.source r.pos why

private def checkSize (lim : Limits) (n : Nat) : Result Unit := do
  lim.check .displayReply n
  if n > 134217728 then throw (.invalidArgument "oversized D-Bus payload")

private def pad (r : Reader) (k : Nat) : Result Reader := do
  let (p,s) ← r.bytesN (Reader.padTo r.pos k)
  if p.data.any (· != 0) then throw (bad r "nonzero D-Bus alignment")
  return s

private def read64 (order : Endian) (r : Reader) : Result (UInt64 × Reader) := do
  let (x,r) ← order.read32 r
  let (y,r) ← order.read32 r
  let (hi,lo) := if order == .little then (y,x) else (x,y)
  return ((hi.toUInt64 <<< 32) ||| lo.toUInt64,r)

private def scalar (order : Endian) (t : Basic) (r : Reader) : Result (Atom × Reader) := do
  match t with
  | .byte =>
    let (x,r) ← r.u8
    return (.byte x,r)
  | .boolean =>
    let (x,s) ← order.read32 r
    if x > 1 then throw (bad r "invalid D-Bus boolean")
    return (.boolean (x == 1),s)
  | .int16 | .uint16 =>
    let (x,s) ← if order == .little then r.u16le else r.u16be
    return (if t == .int16 then .int16 x.toInt16 else .uint16 x,s)
  | .int32 | .uint32 | .unixFd =>
    let (x,s) ← order.read32 r
    return (if t == .int32 then .int32 x.toInt32 else if t == .unixFd then .unixFd x else .uint32 x,s)
  | .double | .int64 | .uint64 =>
    let (x,s) ← read64 order r
    return (if t == .double then .double x else if t == .int64 then .int64 x.toInt64 else .uint64 x,s)
  | .signature =>
    let (sig,s) ← Signature.read r
    let some text := String.fromUTF8? sig.bytes | throw (bad r "invalid signature bytes")
    return (.signature text,s)
  | .string | .objectPath =>
    let (n,a) ← order.read32 r
    let (data,b) ← a.bytesN n.toNat
    let (z,c) ← b.u8
    if z != 0 || data.data.contains 0 then throw (bad a "invalid D-Bus string terminator")
    let some text := String.fromUTF8? data | throw (bad a "invalid D-Bus UTF-8")
    if t == .string then return (.string text,c)
    if !validObjectPath text then throw (bad a "invalid D-Bus object path")
    return (.objectPath text,c)

private structure Input where
  reader : Reader
  nodes : Nat := 0

private abbrev Read := Ty → Input → Result (Value × Input)

-- A successful iteration must consume bytes in the same array window.
private def elements (readOne : Read) (t : Ty) (s : Input) (rev : List Value := []) :
    Result (List Value × Input) := do
  if s.reader.atEnd then return (rev.reverse,s)
  let (v,next) ← readOne t s
  if _h : next.reader.remaining < s.reader.remaining then elements readOne t next (v::rev)
  else throw (bad s.reader "non-advancing D-Bus element")
termination_by s.reader.remaining

private def sequence (readOne : Read) (ts : List Ty) (s : Input) :
    Result (List Value × Input) := do
  let mut rev := []
  let mut state := s
  for t in ts do
    let (v,next) ← readOne t state
    rev := v::rev
    state := next
  return (rev.reverse,state)

private def readArray (order : Endian) (readOne : Read) (element : Ty) (s : Input) :
    Result (List Value × Input) := do
  let (n,a) ← order.read32 s.reader
  if n.toNat > 67108864 then throw (bad s.reader "oversized D-Bus array")
  let aligned ← pad a element.alignment
  let (sub,after) ← aligned.slice n.toNat
  let (items,final) ← elements readOne element {s with reader := sub}
  return (items,{final with reader := after})

private def pairs (items : List Value) : Result (List (Atom × Value)) := do
  let mut seen : Std.TreeSet Atom := ∅
  let mut rev := []
  for item in items do
    let .record [.atom key,v] := item | throw (.invalidArgument "invalid D-Bus dictionary entry")
    if seen.contains key then throw (.invalidArgument "duplicate D-Bus dictionary key")
    seen := seen.insert key
    rev := (key,v)::rev
  return rev.reverse

-- Each recursive descent spends one level. For dictionaries the array's
-- element is a record, spending another level for the entry and its key.
private def readAt (lim : Limits) (order : Endian) (levels : Nat) (t : Ty) (s : Input) :
    Result (Value × Input) := do
  lim.check .nodes (s.nodes+1)
  let r ← pad s.reader t.alignment
  let s : Input := ⟨r,s.nodes+1⟩
  match t with
  | .basic k =>
    let (a,r) ← scalar order k r
    return (.atom a,{s with reader := r})
  | _ =>
    let n+1 := levels | throw (bad r "D-Bus nesting limit")
    let child := readAt lim order n
    match t with
    | .variant =>
      let (sig,after) ← Signature.read r
      let nested ← sig.single
      if !nested.bounded 32 32 n then throw (bad r "nested variant signature too deep")
      let some tag := String.fromUTF8? sig.bytes | throw (bad r "invalid variant signature")
      let (body,done) ← child nested {s with reader := after}
      return (.variant tag body,done)
    | .record first rest =>
      let (args,done) ← sequence child (first::rest) s
      return (.record args,done)
    | .array t =>
      let (items,done) ← readArray order child t s
      return (.array items,done)
    | .dict k t =>
      let (items,done) ← readArray order child (.record (.basic k) [t]) s
      return (.dict (← pairs items),done)
    | .basic _ => throw (bad r "unexpected basic type")
termination_by levels

private def finish (r : Reader) (lim : Limits) (v : Value) (next : Input) :
    Result (Value × Reader) :=
  let n := next.reader.pos - r.pos
  if h : 0 < n ∧ r.pos + n ≤ r.stop ∧ n ≤ lim.displayReply ∧
      next.nodes ≤ lim.nodes ∧ within 64 v = true then
    .ok (v,r.advance n h.2.1)
  else .error (bad r "invalid D-Bus value extent")

/-- Decode one argument in a message-relative bounded reader. Its leading
padding is included in the successful cursor step. -/
def read (lim : Limits) (order : Endian) (t : Ty) (r : Reader) : Result (Value × Reader) :=
  match checkSize lim r.remaining with
  | .error e => .error e
  | .ok _ => if !t.bounded then .error (bad r "D-Bus value type too deep")
    else match readAt lim order 64 t ⟨r,0⟩ with
      | .error e => .error e
      | .ok (v,next) => finish r lim v next

private def fieldType : Ty := .record (.basic .byte) [.variant]

private def readAll (lim : Limits) (order : Endian) (sig : Option Signature) (data : ByteArray) :
    Result (List Value × Input) := do
  checkSize lim data.size
  let start : Input := ⟨.ofBytes data "D-Bus",0⟩
  match sig with
  | some types => sequence (readAt lim order 64) types.types start
  | none =>
    if data.size > 67108864 then throw (bad start.reader "oversized D-Bus header fields")
    elements (readAt lim order 63) fieldType start

private def checkedRead (lim : Limits) (order : Endian) (sig : Option Signature) (data : ByteArray) :
    Result (List Value) :=
  match readAll lim order sig data with
  | .error e => .error e
  | .ok (vs,next) =>
    if next.reader.pos = data.size ∧ data.size ≤ lim.displayReply ∧ next.nodes ≤ lim.nodes ∧
        vs.length ≤ next.nodes ∧ vs.all (within (sig.elim 63 (fun _ => 64))) = true then
      .ok vs
    else .error (bad next.reader "trailing data or invalid D-Bus value limits")

/-- Decode exactly a complete frame body. The empty signature consumes zero bytes. -/
def decode (lim : Limits) (order : Endian) (sig : Signature) (data : ByteArray) :=
  checkedRead lim order (some sig) data

/-- Decode the raw array elements of Frame.fields with an enclosing array
level already charged. Each element is a record containing a byte and a variant. -/
def decodeFields (lim : Limits) (order : Endian) (data : ByteArray) :=
  checkedRead lim order none data

/-- The successful cursor covers a nonempty window inside the caller's limits. -/
theorem read_step {lim : Limits} {order : Endian} {t : Ty} {r s : Reader} {v : Value}
    (h : read lim order t r = .ok (v,s)) :
    within 64 v = true ∧ ∃ n, 0 < n ∧ n ≤ lim.displayReply ∧ r.pos+n ≤ r.stop ∧ r.Step n s := by
  unfold read at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  unfold finish at h
  dsimp only at h
  split at h <;> try contradiction
  next ok =>
    cases h
    exact ⟨ok.2.2.2.2,_,ok.1,ok.2.2.1,ok.2.1,⟨rfl,rfl,rfl,rfl⟩⟩

/-- The exact body and header decoders consume the whole buffer, with
a common byte and node budget across all fields. -/
def Consumed (lim : Limits) (order : Endian) (sig : Option Signature) (data : ByteArray)
    (vs : List Value) : Prop :=
  data.size ≤ lim.displayReply ∧ vs.length ≤ lim.nodes ∧
  vs.all (within (sig.elim 63 (fun _ => 64))) = true ∧
  ∃ next, readAll lim order sig data = .ok (vs,next) ∧ next.reader.pos = data.size ∧
    next.nodes ≤ lim.nodes

/-- Readback evidence common to both kinds of payload. -/
theorem consumed {lim : Limits} {order : Endian} {sig : Option Signature} {data : ByteArray}
    {vs : List Value} (h : checkedRead lim order sig data = .ok vs) :
    Consumed lim order sig data vs := by
  unfold checkedRead at h
  split at h <;> try contradiction
  next nextVs next e =>
    split at h <;> try contradiction
    next ok =>
      cases h
      obtain ⟨pos,sz,nodes,len,depth⟩ := ok
      exact ⟨sz,Nat.le_trans len nodes,depth,next,e,pos,nodes⟩

private def write64 (e : Endian) (w : Writer) (x : UInt64) : Writer :=
  let lo := x.toUInt32
  let hi := (x >>> 32).toUInt32
  if e == .little then (w.u32le lo).u32le hi else (w.u32be hi).u32be lo

private def putAtom (lim : Limits) (e : Endian) (w : Writer) (a : Atom) : Result Writer := do
  match a with
  | .byte x => return w.u8 x
  | .boolean x => return e.write32 w (if x then 1 else 0)
  | .int16 x => return if e == .little then w.i16le x else w.i16be x
  | .uint16 x => return if e == .little then w.u16le x else w.u16be x
  | .int32 x => return e.write32 w x.toUInt32
  | .uint32 x | .unixFd x => return e.write32 w x
  | .int64 x => return write64 e w x.toUInt64
  | .uint64 x | .double x => return write64 e w x
  | .signature s => return w.append (← Signature.ofString s).encode
  | .string s | .objectPath s =>
    checkSize lim (w.size + 5 + s.utf8ByteSize)
    return ((e.write32 w s.utf8ByteSize.toUInt32).append s.toUTF8).u8 0

private abbrev Put := Ty → Value → Writer → Result Writer

private def mismatch := Error.invalidArgument "D-Bus signature/value mismatch"

private def putSeq (put : Put) (ts : List Ty) (vs : List Value) (w : Writer) :
    Result Writer := do
  match ts,vs with
  | [],[] => return w
  | t::ts,v::vs => putSeq put ts vs (← put t v w)
  | _,_ => throw mismatch

-- The first alignment gap is outside the length. Backpatch just the
-- reserved word so nested arrays never require intermediate payloads.
private def putArray {α : Type} (e : Endian) (w : Writer) (k : Nat) (xs : List α)
    (put : α → Writer → Result Writer) : Result Writer := do
  let pos := w.size
  let start := (w.zeros 4).align k
  let base := start.size
  let mut out := start
  for x in xs do
    out ← put x out
  let n := out.size - base
  if n > 67108864 then throw (.invalidArgument "oversized D-Bus array")
  let len := e.write32 (.empty 4) n.toUInt32
  return ⟨len.bytes.copySlice 0 out.bytes pos 4⟩

private def putAt (lim : Limits) (e : Endian) (levels : Nat) (t : Ty) (v : Value)
    (w : Writer) : Result Writer := do
  let w := w.align t.alignment
  checkSize lim w.size
  match t,v with
  | .basic _,.atom a =>
    let done ← putAtom lim e w a
    checkSize lim done.size
    return done
  | _,_ =>
    let n+1 := levels | throw (.invalidArgument "D-Bus nesting limit")
    let child := putAt lim e n
    match t,v with
    | .variant,.variant tag body =>
      let sig ← Signature.ofString tag
      child (← sig.single) body (w.append sig.encode)
    | .array t,.array xs => putArray e w t.alignment xs (child t)
    | .dict k t,.dict xs =>
      putArray e w 8 xs fun (key,x) => child (.record (.basic k) [t]) (.record [.atom key,x])
    | .record t ts,.record xs => putSeq child (t::ts) xs w
    | _,_ => throw mismatch
termination_by levels

private def marshal (lim : Limits) (e : Endian) (sig : Option Signature) (vs : List Value) :
    Result ByteArray := do
  match sig with
  | some types => return (← putSeq (putAt lim e 64) types.types vs (.empty 0)).bytes
  | none =>
    let mut w := Writer.empty 0
    for v in vs do
      w ← putAt lim e 63 fieldType v w
    return w.bytes

private def checkedWrite (lim : Limits) (e : Endian) (sig : Option Signature) (vs : List Value) :
    Result ByteArray :=
  match marshal lim e sig vs with
  | .error err => .error err
  | .ok b => match checkedRead lim e sig b with
    | .error err => .error err
    | .ok actual => if sameList actual vs then .ok b else .error mismatch

/-- Encode a complete message body. Readback verifies the static type of
each atom, paths, dictionary uniqueness and the shared resource budget. -/
def encode (lim : Limits) (e : Endian) (sig : Signature) (vs : List Value) :=
  checkedWrite lim e (some sig) vs

/-- Encode only the elements of the header array, excluding framing padding. -/
def encodeFields (lim : Limits) (e : Endian) (vs : List Value) :=
  checkedWrite lim e none vs

private theorem recover {lim : Limits} {e : Endian} {sig : Option Signature} {vs : List Value}
    {b : ByteArray} (h : checkedWrite lim e sig vs = .ok b) : checkedRead lim e sig b = .ok vs := by
  unfold checkedWrite at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next actual ok =>
    split at h <;> try contradiction
    next eq =>
      cases h
      rw [← eq_of_sameList _ _ eq]
      exact ok

/-- Body readback preserves all arguments, including dynamic variant tags. -/
theorem decode_encode {lim : Limits} {e : Endian} {sig : Signature} {vs : List Value}
    {b : ByteArray} (h : encode lim e sig vs = .ok b) : decode lim e sig b = .ok vs :=
  recover h

/-- Header readback preserves the ordered field sequence. -/
theorem fields_roundtrip {lim : Limits} {e : Endian} {vs : List Value} {b : ByteArray}
    (h : encodeFields lim e vs = .ok b) : decodeFields lim e b = .ok vs :=
  recover h

end Value
end LeanGtk.DBus.Wire

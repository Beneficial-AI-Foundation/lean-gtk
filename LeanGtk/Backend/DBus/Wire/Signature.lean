import LeanGtk.Core.Bytes.Lemmas

/-! # D-Bus wire signatures (Plan.md §4.10 B-1/B-2)

Reference: https://dbus.freedesktop.org/doc/dbus-specification.html
(Type System, Marshalling, Valid Names). The parser folds at most 255
bytes. It never recurses on an advertised body or array length. Empty
message signatures are legal. Variant payloads require one complete type.
The value decoder must additionally count dynamic variant nesting.
-/

namespace LeanGtk.DBus.Wire
open Bytes

/-- A basic type, including all three string-like types. These alone can be keys. -/
inductive Basic where
  | byte | boolean | int16 | uint16 | int32 | uint32 | int64 | uint64 | double
  | string | objectPath | signature | unixFd
  deriving DecidableEq, Repr

/-- ASCII type tag. The UNIX_FD tag names an index, never a host resource. -/
def Basic.code : Basic → UInt8
  | .byte => 121 | .boolean => 98 | .int16 => 110 | .uint16 => 113
  | .int32 => 105 | .uint32 => 117 | .int64 => 120 | .uint64 => 116
  | .double => 100 | .string => 115 | .objectPath => 111 | .signature => 103
  | .unixFd => 104

/-- Recognize only the basic tags allocated by the wire protocol. -/
def Basic.decode : UInt8 → Option Basic
  | 121 => some .byte | 98 => some .boolean | 110 => some .int16 | 113 => some .uint16
  | 105 => some .int32 | 117 => some .uint32 | 120 => some .int64 | 116 => some .uint64
  | 100 => some .double | 115 => some .string | 111 => some .objectPath
  | 103 => some .signature | 104 => some .unixFd | _ => none

/-- Required byte alignment from the start of the enclosing message. -/
def Basic.alignment : Basic → Nat
  | .byte | .signature => 1
  | .int16 | .uint16 => 2
  | .int64 | .uint64 | .double => 8
  | _ => 4

/-- A complete type. A record is nonempty. A dictionary represents the
whole array `a{kv}`, so a bare entry cannot occur in the type tree. -/
inductive Ty where
  | basic (kind : Basic)
  | variant
  | array (element : Ty)
  | dict (key : Basic) (value : Ty)
  | record (first : Ty) (rest : List Ty)

/-- Alignment of the outer type, including the length prefix of an array. -/
def Ty.alignment : Ty → Nat
  | .basic k => k.alignment
  | .array _ | .dict .. => 4
  | .variant => 1
  | .record .. => 8

/-- Required after the four-byte array length even when the array is empty. -/
def Ty.elementAlignment : Ty → Option Nat
  | .array t => some t.alignment
  | .dict .. => some 8
  | _ => none

/-- One of the four supported protocol alignments. -/
theorem Ty.alignment_valid (t : Ty) : t.alignment ∈ [1,2,4,8] := by
  cases t with
  | basic k => cases k <;> decide
  | _ => simp [alignment]

mutual
/-- Canonical type spelling, without length byte or terminator. -/
def Ty.codes : Ty → List UInt8
  | .basic k => [k.code]
  | .variant => [118]
  | .array t => 97 :: t.codes
  | .dict k v => 97 :: 123 :: k.code :: (v.codes ++ [125])
  | .record f fs => 40 :: (f.codes ++ typeCodes fs ++ [41])

/-- Concatenate complete types in wire order. -/
def typeCodes : List Ty → List UInt8
  | [] => []
  | t::ts => t.codes ++ typeCodes ts
end

-- Derivation for nested lists generates partial helpers. Use the total
-- canonical spelling for comparison and diagnostics instead.
instance : BEq Ty where
  beq a b := a.codes == b.codes

instance : Repr Ty where
  reprPrec t _ := repr (String.ofList (t.codes.map (fun b => Char.ofNat b.toNat)))

/-- Static nesting budget. Each array takes one array level, each struct
one parenthesis level, and a dictionary array contains a second container
for the entry itself. Count variants when decoding their actual contents. -/
def Ty.bounded (t : Ty) (arrays records : Nat := 32) (depth : Nat := 64) : Bool :=
  match t with
  | .basic _ | .variant => true
  | .array v => arrays > 0 && depth > 0 && v.bounded (arrays-1) records (depth-1)
  | .dict _ v => arrays > 0 && depth ≥ 2 && v.bounded (arrays-1) records (depth-2)
  | .record f fs =>
    records > 0 && depth > 0 && f.bounded arrays (records-1) (depth-1) &&
      fs.all (fun v => v.bounded arrays (records-1) (depth-1))

/-- The public representation records both checks independently of parsing. -/
structure Signature where
  types : List Ty
  size_le : (typeCodes types).length ≤ 255
  bounded : types.all (fun t => t.bounded) = true
  deriving Repr

namespace Signature

/-- Check locally constructed signatures against the same limits as received ones. -/
def ofTypes (ts : List Ty) : Result Signature :=
  if h : (typeCodes ts).length ≤ 255 then
    if ok : ts.all (fun t => t.bounded) then .ok ⟨ts,h,ok⟩
    else .error (.invalidArgument "D-Bus signature depth")
  else .error (.invalidArgument "D-Bus signature length")

/-- The bytes inside a SIGNATURE, excluding the length and trailing zero. -/
def bytes (s : Signature) : ByteArray := ⟨(typeCodes s.types).toArray⟩

/-- Require exactly one type, as for the type tag of a VARIANT. -/
def single (s : Signature) : Result Ty :=
  match s.types with
  | [t] => .ok t
  | _ => .error (.invalidArgument "expected one complete D-Bus type")

private inductive Stack where
  | collect (outer : Option Stack) (rev : List Ty)
  | array (outer : Stack)
  | key (outer : Stack)
  | value (outer : Stack) (key : Basic)
  | closeDict (outer : Stack) (key : Basic) (value : Ty)
  | bad

private def Stack.add (s : Stack) (t : Ty) : Stack :=
  match s with
  | .collect parent rev => .collect parent (t :: rev)
  | .array parent => parent.add (.array t)
  | .key parent => match t with
    | .basic k => .value parent k
    | _ => .bad
  | .value parent k => .closeDict parent k t
  | _ => .bad

private def step (s : Stack) : UInt8 → Stack
  | 97 => .array s
  | 40 => .collect (some s) []
  | 123 => match s with
    | .array p => .key p
    | _ => .bad
  | 125 => match s with
    | .closeDict p k v => p.add (.dict k v)
    | _ => .bad
  | 41 => match s with
    | .collect (some p) rev => match rev.reverse with
      | t::ts => p.add (.record t ts)
      | [] => .bad
    | _ => .bad
  | 118 => s.add .variant
  | c => match Basic.decode c with
    | some k => s.add (.basic k)
    | none => .bad

/-- The types that a text spells, before the check of the length and the nesting. One step for each byte, and at
most one type is made or closed in it (`scan_size`). -/
def scan (data : ByteArray) : Option (List Ty) :=
  match data.data.toList.foldl step (.collect none []) with
  | .collect none rev => some rev.reverse
  | _ => none

/-- Parse just the signature text, checking the byte cap before making a list. -/
def parse (data : ByteArray) : Result Signature :=
  if data.size > 255 then .error (.invalidArgument "D-Bus signature length")
  else match scan data with
    | none => .error (.invalidArgument "malformed D-Bus signature")
    | some ts => match ofTypes ts with
      | .error e => .error e
      | .ok s => if s.bytes == data then .ok s
        else .error (.invalidArgument "noncanonical D-Bus signature")

/-- Parse a literal protocol signature without first allocating unbounded bytes. -/
def ofString (text : String) : Result Signature :=
  if text.utf8ByteSize ≤ 255 then parse text.toUTF8
  else .error (.invalidArgument "D-Bus signature length")


-- The bytes that a state has read, counted by what it holds.
private def Stack.size : Stack → Nat
  | .collect none rev => (typeCodes rev).length
  | .collect (some outer) rev => outer.size + 1 + (typeCodes rev).length
  | .array outer => outer.size + 1
  | .key outer => outer.size + 2
  | .value outer _ => outer.size + 3
  | .closeDict outer _ v => outer.size + 3 + v.codes.length
  | .bad => 0

private theorem codes_reverse (ts : List Ty) : (typeCodes ts.reverse).length = (typeCodes ts).length := by
  have join : ∀ xs ys : List Ty, (typeCodes (xs ++ ys)).length = (typeCodes xs).length + (typeCodes ys).length := by
    intro xs ys
    induction xs with
    | nil => simp [typeCodes]
    | cons x xs ih => simp [typeCodes,ih]; omega
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [join,ih,typeCodes]; omega

private theorem add_size (s : Stack) (t : Ty) : (s.add t).size ≤ s.size + t.codes.length := by
  fun_induction Stack.add s t with
  | case1 t parent rev => cases parent <;> simp [Stack.size,typeCodes] <;> omega
  | case2 t parent ih => simp [Stack.size,Ty.codes] at *; omega
  | case3 => simp [Stack.size,Ty.codes]
  | case4 => simp [Stack.size]
  | case5 => simp [Stack.size]
  | case6 => simp [Stack.size]

private theorem step_size (s : Stack) (c : UInt8) : (step s c).size ≤ s.size + 1 := by
  unfold step
  repeat' split
  all_goals first
    | (refine Nat.le_trans (add_size ..) ?_; simp [Ty.codes]; done)
    | (simp [Stack.size,typeCodes]; done)
    | (simp [Stack.size]; omega)
    | skip
  · rename_i outer k v
    have := add_size outer (.dict k v)
    simp [Stack.size,Ty.codes] at *
    omega
  · rename_i outer rev _ t ts e
    have := add_size outer (.record t ts)
    have := codes_reverse rev
    rw [e] at this
    simp [Stack.size,Ty.codes,typeCodes] at *
    omega

/-- The types that a text spells have together no more codes than the text has bytes, for any bytes. Each level of a
type has a code of its own, so this also bounds the levels, before the nesting is checked. -/
theorem scan_size {data : ByteArray} {ts : List Ty} (ok : scan data = some ts) :
    (typeCodes ts).length ≤ data.size := by
  have all : ∀ (bs : List UInt8) (s : Stack), (bs.foldl step s).size ≤ s.size + bs.length := by
    intro bs
    induction bs with
    | nil => intro s; exact Nat.le_refl _
    | cons b bs ih =>
      intro s
      have := ih (step s b)
      have := step_size s b
      rw [List.foldl_cons,List.length_cons]
      omega
  have := all data.data.toList (.collect none [])
  unfold scan at ok
  split at ok <;> try contradiction
  rename_i rev e
  cases ok
  rw [e] at this
  rw [codes_reverse]
  simpa [Stack.size,typeCodes] using this

private theorem step_basic (s : Stack) (k : Basic) :
    step s k.code = s.add (.basic k) := by cases k <;> rfl

mutual
private theorem code_fold (t : Ty) (s : Stack) :
    t.codes.foldl step s = s.add t := by
  cases t with
  | basic k => exact step_basic s k
  | variant => rfl
  | array t =>
    change t.codes.foldl step (.array s) = _
    rw [code_fold]
    rfl
  | dict k t =>
    change (k.code :: (t.codes ++ [125])).foldl step (.key s) = _
    rw [List.foldl_cons,step_basic,List.foldl_append,code_fold]
    rfl
  | record t ts =>
    change (t.codes ++ typeCodes ts ++ [41]).foldl step (.collect (some s) []) = _
    rw [List.foldl_append,List.foldl_append,code_fold,Stack.add,codes_fold]
    simp only [List.foldl_cons,List.foldl_nil,step,List.reverse_append,List.reverse_reverse,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
termination_by sizeOf t

private theorem codes_fold (ts : List Ty) (parent : Option Stack) (rev : List Ty) :
    (typeCodes ts).foldl step (.collect parent rev) =
      .collect parent (ts.reverse ++ rev) := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    rw [typeCodes,List.foldl_append,code_fold,Stack.add,codes_fold]
    simp
termination_by sizeOf ts
end

/-- Every spelling formed by the grammar is recognized, including nested types. -/
private theorem scan_bytes (s : Signature) : scan s.bytes = some s.types := by
  simp [scan,bytes,codes_fold]

/-- Exact size bound for the byte preceding the text. -/
theorem size_bytes (s : Signature) : s.bytes.size ≤ 255 := by
  simpa [bytes,ByteArray.size] using s.size_le

/-- Canonical printing followed by parsing recovers the original type tree. -/
theorem parse_bytes (s : Signature) : parse s.bytes = .ok s := by
  simp [parse,Nat.not_lt_of_ge s.size_bytes,scan_bytes,ofTypes,s.size_le,s.bounded]

/-- No other spelling of the same type tree can be accepted. -/
theorem bytes_parse {data : ByteArray} {s : Signature} (h : parse data = .ok s) :
    s.bytes = data := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  next eq =>
    cases h
    exact eq_of_beq eq

private def octet (b : UInt8) : ByteArray := ByteArray.empty.push b

/-- Encode a full SIGNATURE field including the one-byte length and NUL. -/
def encode (s : Signature) : ByteArray :=
  octet s.bytes.size.toUInt8 ++ s.bytes ++ octet 0

/-- The footprint is independent of byte order, including at unaligned offsets. -/
theorem size_encode (s : Signature) : s.encode.size = s.bytes.size + 2 := by
  simp [encode,octet]
  omega

/-- Consume one field from a bounded message cursor. Do not consume any
padding for the next value. Protocol errors carry absolute positions. -/
def read (r : Reader) : Result (Signature × Reader) :=
  match r.u8 with
  | .error e => .error e
  | .ok (n,a) => match a.bytesN n.toNat with
    | .error e => .error e
    | .ok (data,b) => match b.u8 with
      | .error e => .error e
      | .ok (z,c) =>
        if z != 0 then .error (.malformed r.source b.pos "missing D-Bus signature terminator")
        else match parse data with
          | .error _ => .error (.malformed r.source a.pos "invalid D-Bus signature")
          | .ok s => .ok (s,c)

private theorem read_length {a b : Reader} {n : Nat} {data : ByteArray}
    (h : a.bytesN n = .ok (data,b)) : data.size = n := by
  unfold Reader.bytesN Reader.take at h
  split at h
  · cases h
    rw [ByteArray.size_extract]
    have := a.stop_le_size
    omega
  · contradiction

/-- Exact advancement for arbitrary successful reads. -/
theorem read_step {r next : Reader} {s : Signature} (h : read r = .ok (s,next)) :
    r.Step s.encode.size next := by
  unfold read at h
  split at h <;> try contradiction
  rename_i n a ha
  split at h <;> try contradiction
  rename_i data b hb
  split at h <;> try contradiction
  rename_i z c hc
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i result hr
  cases h
  have x := Reader.u8_step ha
  have y := Reader.bytesN_step hb
  have z := Reader.u8_step hc
  rw [size_encode,bytes_parse hr,read_length hb]
  exact ⟨z.bytes.trans (y.bytes.trans x.bytes),by rw [z.pos,y.pos,x.pos]; omega,
    z.stop.trans (y.stop.trans x.stop),z.source.trans (y.source.trans x.source)⟩

private def cursor (pre post : ByteArray) (src : String) : Reader :=
  ⟨pre ++ post,pre.size,(pre ++ post).size,src,by simp,Nat.le_refl _⟩

private theorem cursor_at (pre post : ByteArray) (src : String) :
    Reader.ofBytesAt (pre ++ post) pre.size src = cursor pre post src := by
  simp [Reader.ofBytesAt,cursor]

private theorem at_byte (pre post : ByteArray) (src : String) (x : UInt8) :
    (cursor pre (octet x ++ post) src).u8 = .ok (x,cursor (pre ++ octet x) post src) := by
  have ok : ((Writer.mk pre).u8 x).Extends (cursor pre (octet x ++ post) src).bytes := by
    have hp : pre ++ octet x = pre.push x := by
      apply ByteArray.ext
      simp [octet]
    change Writer.Extends _ (pre ++ (octet x ++ post))
    rw [← ByteArray.append_assoc,hp]
    unfold Writer.Extends Writer.size Writer.u8
    refine ⟨by simp,fun i hi => ?_⟩
    change (pre.push x ++ post)[i]? = (pre.push x)[i]?
    change i < (pre.push x).size at hi
    generalize pre.push x = b at *
    simp [hi,show i < b.size + post.size by omega,ByteArray.getElem_append_left]
  rw [Reader.u8_write (w := ⟨pre⟩) (x := x) rfl (by simp [Writer.size,cursor,octet]) ok]
  simp [Reader.advance,cursor,ByteArray.append_assoc,octet]

private theorem at_text (pre data post : ByteArray) (src : String) :
    (cursor pre (data ++ post) src).bytesN data.size =
      .ok (data,cursor (pre ++ data) post src) := by
  rw [Reader.bytesN,Reader.take_pos _ _ _ (by simp [cursor])]
  have hex : (pre ++ (data ++ post)).extract pre.size (pre.size + data.size) = data := by
    simpa only [Nat.add_zero] using ((ByteArray.extract_append_size_add
      (a := pre) (b := data ++ post) (i := 0) (j := data.size)).trans
      (ByteArray.extract_append_eq_left rfl))
  simp only [Reader.advance,cursor,ByteArray.append_assoc,hex,ByteArray.size_append]

/-- Arbitrary preceding and following bytes cannot change the decoded field. -/
theorem read_encode (s : Signature) (pre post : ByteArray) (src : String) :
    read (Reader.ofBytesAt (pre ++ s.encode ++ post) pre.size src) =
      .ok (s,Reader.ofBytesAt (pre ++ s.encode ++ post) (pre ++ s.encode).size src) := by
  have exactSize : s.bytes.size.toUInt8.toNat = s.bytes.size := by
    have := s.size_bytes
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [cursor_at,ByteArray.append_assoc,cursor_at]
  simp only [read,encode,ByteArray.append_assoc,at_byte,exactSize,at_text,
    parse_bytes,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]

end Signature


private def wordChar (c : Char) : Bool := c.isAlpha || c.isDigit || c == '_'

private def component (s : String) (digitFirst dash : Bool) : Bool :=
  match s.toList with
  | [] => false
  | c::cs => (digitFirst || !c.isDigit) &&
    (c::cs).all (fun x => wordChar x || (dash && x == '-'))

private def dotted (s : String) (digitFirst dash : Bool) : Bool :=
  let parts := s.splitOn "."
  parts.length ≥ 2 && parts.all fun p => component p digitFirst dash

/-- Method or signal name, with no dots or hyphens. -/
def validMember (s : String) : Bool :=
  s.utf8ByteSize ≤ 255 && component s false false

/-- Interface names contain at least two nonempty identifiers. -/
def validInterface (s : String) : Bool :=
  s.utf8ByteSize ≤ 255 && dotted s false false

/-- Error names have exactly the interface-name syntax. -/
def validErrorName (s : String) : Bool := validInterface s

/-- A unique connection name includes a leading colon in its byte count. -/
def validUniqueName (s : String) : Bool :=
  s.utf8ByteSize ≤ 255 && s.startsWith ":" && dotted (s.drop 1).toString true true

/-- A well-known name allows hyphens but disallows digit-leading components. -/
def validWellKnownName (s : String) : Bool :=
  s.utf8ByteSize ≤ 255 && dotted s false true

/-- Sender and destination name syntax, independent of ownership policy. -/
def validBusName (s : String) : Bool := validUniqueName s || validWellKnownName s

/-- Paths have no 255-byte cap. Validate in one pass without constructing
a list of path components. The enclosing value codec bounds input length. -/
def validObjectPath (s : String) : Bool := Id.run do
  if s == "/" then return true
  if !s.startsWith "/" then return false
  let mut first := true
  let mut empty := true
  for c in s do
    if first then first := false
    else if c == '/' then
      if empty then return false
      empty := true
    else
      if !wordChar c then return false
      empty := false
  return !empty

end LeanGtk.DBus.Wire

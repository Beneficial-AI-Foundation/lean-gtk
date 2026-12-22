import LeanGtk.Backend.Pulse.Wire.Value
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# Sound-server tagged values (Plan.md §4.15 M-6; §4.10 B-1, B-2)

Whole control payloads written by hand from `docs/sound-protocol.md` (sections 5 to 7), each
cut at every length; every tag byte; counts and lengths beyond the payload; what the encoder
refuses; the receive limit; the typed readers; and property tests against a reference encoder
and a reference decoder written on lists of byte values.
-/

namespace Tests.Pulse.Value
open LeanGtk LeanGtk.Pulse.Wire Tests.Kit

private def lim : Limits := .default

/-- The largest 32-bit word: "none" and "server default" in many fields. -/
private def none32 : Nat := 4294967295

private def bytes (xs : List Nat) : ByteArray := ⟨(xs.map UInt8.ofNat).toArray⟩

private def ascii (s : String) : List Nat := s.toList.map Char.toNat

private def be32 (n : Nat) : List Nat :=
  [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]

private def isErr {α : Type} (r : Result α) : Bool := !r.isOk

private def malformedAt {α : Type} (r : Result α) (offset : Nat) : Bool :=
  match r with
  | .error (.malformed s o _) => s == Frame.source && o == offset
  | _ => false

private def invalidArg {α : Type} (r : Result α) : Bool :=
  match r with
  | .error (.invalidArgument _) => true
  | _ => false

private def overLimit {α : Type} (r : Result α) (value bound : Nat) : Bool :=
  match r with
  | .error e => e == .limitExceeded .audioReply value bound
  | .ok _ => false

private def protocolErr {α : Type} (r : Result α) : Bool :=
  match r with
  | .error (.protocol s _) => s == Frame.source
  | _ => false

/-! ## Literal payloads -/

private def cookie : List Nat := (List.range 256).map fun i => (i * 7 + 3) % 256

/-- Auth (section 6.4): command 8, tag 1, version 13, a 256-byte cookie. -/
private def auth : ByteArray × List Value :=
  (bytes ([76,0,0,0,8, 76,0,0,0,1, 76,0,0,0,13, 120,0,0,1,0] ++ cookie),
   [.u32 8, .u32 1, .u32 13, .bytes (bytes cookie)])

/-- Set client name (section 6.5): one text property, its zero byte counted twice. -/
private def setName : ByteArray × List Value :=
  (bytes ([76,0,0,0,9, 76,0,0,0,2, 80, 116] ++ ascii "application.name" ++
     [0, 76,0,0,0,5, 120,0,0,0,5] ++ ascii "demo" ++ [0, 78]),
   [.u32 9, .u32 2, .props [.text "application.name" "demo"]])

/-- Create playback stream (section 6.6), all 21 fields: 48 kHz signed 16-bit stereo. -/
private def create : ByteArray × List Value :=
  (bytes ([76,0,0,0,3, 76,0,0,0,3, 97,3,2,0,0,187,128, 109,2,1,2, 76,255,255,255,255, 78,
      76,255,255,255,255, 48, 76,0,0,37,128, 76,255,255,255,255, 76,255,255,255,255,
      76,0,0,0,0, 118,2,0,1,0,0,0,1,0,0, 48,48,48,48,48,48,48,48,48, 80, 116] ++
      ascii "media.name" ++ [0, 76,0,0,0,2, 120,0,0,0,2, 120,0, 78]),
   [.u32 3, .u32 3, .sampleSpec ⟨3, 2, 48000⟩, .channelMap (bytes [1, 2]), .u32 0xFFFFFFFF, .null,
    .u32 0xFFFFFFFF, .bool false, .u32 9600, .u32 0xFFFFFFFF, .u32 0xFFFFFFFF, .u32 0,
    .volumes [0x10000, 0x10000]] ++ List.replicate 9 (.bool false) ++
    [.props [.text "media.name" "x"]])

/-- Latency reply (section 6.10): nine fields, a negative read index and an all-ones
"underrun for". -/
private def latency : ByteArray × List Value :=
  (bytes [76,0,0,0,2, 76,0,0,0,7, 85,0,0,0,0,0,0,78,32, 85,0,0,0,0,0,0,0,0, 49,
      84,0,0,0,1,0,0,0,2, 84,0,0,0,3,0,0,0,4, 114,0,0,0,1,0,0,0,0,
      114,255,255,255,255,255,255,255,254, 82,255,255,255,255,255,255,255,255,
      82,0,0,0,0,0,0,1,0],
   [.u32 2, .u32 7, .usec 20000, .usec 0, .bool true, .time 1 2, .time 3 4, .s64 0x100000000,
    .s64 (-2), .u64 0xFFFFFFFFFFFFFFFF, .u64 256])

/-- Playback stream moved (section 7): the shape with a sink name. -/
private def moved : ByteArray × List Value :=
  (bytes ([76,0,0,0,78, 76,255,255,255,255, 76,0,0,0,5, 76,0,0,0,1, 116] ++ ascii "null" ++
      [0, 48]),
   [.u32 78, .u32 0xFFFFFFFF, .u32 5, .u32 1, .text "null", .bool false])

/-- Empty contents of every kind that can be empty. -/
private def empties : ByteArray × List Value :=
  (bytes [116,0, 120,0,0,0,0, 109,0, 118,0, 80,78],
   [.string .empty, .bytes .empty, .channelMap .empty, .volumes [], .props []])

/-- A property list with an empty key and value, then one with two entries. -/
private def lists : ByteArray × List Value :=
  (bytes [80, 116,0, 76,0,0,0,0, 120,0,0,0,0, 78, 49,
      80, 116,97,0, 76,0,0,0,2, 120,0,0,0,2, 0,78, 116,98,0, 76,0,0,0,1, 120,0,0,0,1, 80, 78],
   [.props [⟨.empty, .empty⟩], .bool true,
    .props [⟨bytes [97], bytes [0, 78]⟩, ⟨bytes [98], bytes [80]⟩]])

private def payloads : List (ByteArray × List Value) :=
  [auth, setName, create, latency, moved, empties, lists]

private def vectors : Bool :=
  payloads.all fun (b, vs) =>
    (Value.encodeAll lim vs).toOption == some b && (Value.decodeAll lim b).toOption == some vs &&
      Value.wireSizeAll vs == b.size && Value.layoutAll vs == b

/-- Every payload cut at every length: the cut decodes exactly when it ends between two
values, and then to the values before the cut. The first `n` values decode from every cut
that holds them. -/
private def cuts : Bool := Id.run do
  for (b, vs) in payloads do
    let ends := (List.range (vs.length + 1)).map fun n => Value.wireSizeAll (vs.take n)
    for n in [:b.size + 1] do
      let part := b.extract 0 n
      match ends.findIdx? (· == n) with
      | some k =>
        if (Value.decodeAll lim part).toOption != some (vs.take k) then return false
      | none =>
        if !isErr (Value.decodeAll lim part) then return false
      let whole := (ends.filter (· ≤ n)).length - 1
      if (Value.decodePrefix lim part whole).toOption != some (vs.take whole) then return false
    -- One value at a time, each cut at every length.
    for (v, i) in vs.zipIdx do
      let start := ends.getD i 0
      let stop := start + v.wireSize
      if (Value.decodeAt lim b start).toOption != some (v, stop) then return false
      for n in [start:stop] do
        if !isErr (Value.decodeAt lim (b.extract 0 n) start) then return false
  return true

/-! ## Tags, counts and lengths -/

/-- With enough zero bytes after it, a tag byte is accepted exactly when it is one of the
fourteen; the others, `0x00`, `B`, `V` and `f` among them, are malformed at their offset. -/
private def tags : Bool := Id.run do
  let known := ascii "LRrUTtN10xamv"
  for t in [:256] do
    let r := Value.decodeAt lim (bytes ([9, t] ++ List.replicate 16 0)) 1
    if known.contains t then
      if isErr r then return false
    else if t == 80 then
      -- A property list needs its own `N`: a zero byte is neither a key nor the end.
      if !malformedAt r 2 then return false
    else if !malformedAt r 1 then return false
  return true

private def oversized : Bool := Id.run do
  -- Lengths and counts beyond the bytes that remain.
  for xs in [[120,255,255,255,255,1,2,3], [120,128,0,0,0], [120,0,0,0,4,1,2,3], [109,255,1,2],
      [109,3,1,2], [118,255,0,0,0,1], [118,2,0,0,0,1,0,0,0], [116], [116,65,66,67],
      -- Property lists: no end, a value that runs out, a wrong tag inside, unequal lengths.
      [80], [80,116,97,0], [80,116,97], [80,116,97,0,76,255,255,255,255,120,255,255,255,255,1],
      [80,116,97,0,82,0,0,0,1,120,0,0,0,1,5,78], [80,116,97,0,76,0,0,0,1,116,0,0,0,1,5,78],
      [80,116,97,0,76,0,0,0,1,120,0,0,0,2,5,6,78], [80,116,97,0,76,0,0,0,2,120,0,0,0,1,5,78],
      [80,76,0,0,0,1,78], [80,80,78]] do
    let b := bytes xs
    if !isErr (Value.decodeAt lim b 0) || !isErr (Value.decodeAll lim b) ||
        !isErr (Value.decodePrefix lim b 1) then return false
  -- Start offsets at and past the end.
  return isErr (Value.decodeAt lim (bytes [78]) 1) && isErr (Value.decodeAt lim (bytes [78]) 9) &&
    (Value.decodeAll lim .empty).toOption == some [] &&
    (Value.decodePrefix lim (bytes [0]) 0).toOption == some []

/-- What the encoder refuses, and the largest counts it accepts. -/
private def refusals : Bool :=
  invalidArg (Value.encode lim (.string (bytes [65, 0, 66]))) &&
  invalidArg (Value.encode lim (.string (bytes [0]))) &&
  invalidArg (Value.encode lim (.props [.text "ok" "v", ⟨bytes [107, 0], .empty⟩])) &&
  invalidArg (Value.encode lim (.channelMap (bytes (List.replicate 256 0)))) &&
  invalidArg (Value.encode lim (.volumes (List.replicate 256 0))) &&
  (Value.encode lim (.channelMap (bytes (List.replicate 255 7)))).toOption ==
    some (bytes ([109, 255] ++ List.replicate 255 7)) &&
  (Value.encode lim (.volumes (List.replicate 255 1))).isOk &&
  -- The placement rule: a string or a null string right after a property list.
  invalidArg (Value.encodeAll lim [.props [], .text "x"]) &&
  invalidArg (Value.encodeAll lim [.u32 1, .props [], .null]) &&
  (Value.encodeAll lim [.props [], .u32 1, .text "x"]).isOk &&
  (Value.encodeAll lim [.props [], .props []]).isOk &&
  invalidArg (Value.encodeAll lim [.u32 1, .string (bytes [0])]) &&
  (Value.encodeAll lim []).toOption == some .empty

/-! ## The limit -/

private def lowered : Limits := { Limits.default with audioReply := 20 }

private def caps : Bool := Id.run do
  let cap := lim.audioReply
  let v : Value := .bytes (bytes (List.replicate (cap - 5) 7))
  let .ok b := Value.encode lim v | return false
  if b.size != cap || (Value.decodeAll lim b).toOption != some [v] then return false
  let big : Value := .bytes (bytes (List.replicate (cap - 4) 7))
  -- Long inputs keep the loops honest: one value per byte, and one long string.
  let nulls := bytes (List.replicate cap 78)
  let text := Value.string (bytes (List.replicate (cap - 2) 65))
  if (Value.decodeAll lim nulls).toOption.map List.length != some cap ||
      (Value.encode lim text).toOption.bind (fun b => (Value.decodeAll lim b).toOption) !=
        some [text] then return false
  let entries := Value.props (List.replicate 5000 ⟨.empty, .empty⟩)
  if (Value.encode lim entries).toOption.bind (fun b => (Value.decodeAll lim b).toOption) !=
      some [entries] then return false
  return overLimit (Value.encode lim big) (cap + 1) cap &&
    overLimit (Value.encodeAll lim [v, .null]) (cap + 1) cap &&
    overLimit (Value.decodeAll lim (nulls.push 78)) (cap + 1) cap &&
    overLimit (Value.decodePrefix lim (nulls.push 78) 1) (cap + 1) cap &&
    overLimit (Value.decodeAt lim (nulls.push 78) 0) (cap + 1) cap &&
    (Value.encodeAll lowered (List.replicate 4 (.u32 1))).isOk &&
    overLimit (Value.encodeAll lowered (List.replicate 4 (.u32 1) ++ [.null])) 21 20

/-! ## Typed readers -/

/-- The fields of the latency reply the client uses, read in order. -/
private def readLatency : Fields (UInt32 × Bool × Int64 × Int64) := do
  let _ ← Fields.u32
  let tag ← Fields.u32
  let _ ← Fields.usec
  let _ ← Fields.usec
  let playing ← Fields.bool
  let _ ← Fields.time
  let _ ← Fields.time
  return (tag, playing, ← Fields.s64, ← Fields.s64)

private def typed : Bool :=
  let junk := bytes [0, 255, 86]
  -- Unknown bytes after the fields that are read do not matter.
  (Fields.parse lim (latency.1 ++ junk) 9 readLatency).toOption ==
    some (7, true, 0x100000000, -2) &&
  isErr (Value.decodeAll lim (latency.1 ++ junk)) &&
  -- A missing field and a field of another kind are protocol errors.
  protocolErr (Fields.parse lim (bytes [76,0,0,0,2]) 9 readLatency) &&
  protocolErr (Fields.parse lim moved.1 6 readLatency) &&
  -- A malformed value among the counted fields is not hidden.
  malformedAt (Fields.parse lim (bytes [76,0,0,0,2, 86]) 2 readLatency) 5 &&
  ((Fields.string? [.null, .u32 1]).toOption == some (none, [.u32 1])) &&
  ((Fields.string? [.text "a"]).toOption == some (some (bytes [97]), [])) &&
  protocolErr (Fields.string [.null]) && protocolErr (Fields.u64 [.usec 1]) &&
  protocolErr (Fields.done [.null]) && (Fields.done []).isOk

/-! ## Properties -/

/-- The bytes of a value as the protocol document gives them. Takes sizes modulo the width of
their field, as the wire does. -/
private def model : Value → List Nat
  | .u32 x => 76 :: be32 x.toNat
  | .u64 x => 82 :: wide x
  | .s64 x => 114 :: wide x.toUInt64
  | .usec x => 85 :: wide x
  | .time a b => 84 :: (be32 a.toNat ++ be32 b.toNat)
  | .string s => 116 :: (list s ++ [0])
  | .null => [78]
  | .bool b => [if b then 49 else 48]
  | .bytes d => 120 :: (be32 d.size ++ list d)
  | .sampleSpec s => [97, s.format.toNat, s.channels.toNat] ++ be32 s.rate.toNat
  | .channelMap p => [109, p.size % 256] ++ list p
  | .volumes xs => [118, xs.length % 256] ++ xs.flatMap fun x => be32 x.toNat
  | .props es => 80 :: (es.flatMap fun e =>
      116 :: (list e.key ++ [0, 76] ++ be32 e.value.size ++ [120] ++ be32 e.value.size ++
        list e.value)) ++ [78]
where
  list (b : ByteArray) : List Nat := b.toList.map UInt8.toNat
  wide (x : UInt64) : List Nat := be32 (x >>> 32).toNat ++ be32 x.toUInt32.toNat

private def num (xs : List Nat) : Nat := xs.foldl (fun n x => n * 256 + x) 0

private def splitN (n : Nat) (xs : List Nat) : Option (List Nat × List Nat) :=
  if xs.length < n then none else some (xs.splitAt n)

private def word (xs : List Nat) : Option (Nat × List Nat) := do
  let (h, t) ← splitN 4 xs
  return (num h, t)

private def long (xs : List Nat) : Option (UInt64 × List Nat) := do
  let (h, t) ← splitN 8 xs
  return (UInt64.ofNat (num h), t)

private def cstr (xs : List Nat) : Option (List Nat × List Nat) :=
  match xs.span (· != 0) with
  | (s, _ :: t) => some (s, t)
  | (_, []) => none

private def entries : Nat → List Nat → List Property → Option (List Property × List Nat)
  | _, 78 :: t, acc => some (acc.reverse, t)
  | fuel + 1, 116 :: t, acc => do
    let (key, t) ← cstr t
    let 76 :: t := t | none
    let (n, t) ← word t
    let 120 :: t := t | none
    let (m, t) ← word t
    if n != m then none
    let (v, t) ← splitN n t
    entries fuel t (⟨bytes key, bytes v⟩ :: acc)
  | _, _, _ => none

/-- The reference decoder of one value: `none` stands for every error. -/
private def modelRead : List Nat → Option (Value × List Nat)
  | 76 :: t => (word t).map fun (x, t) => (.u32 (UInt32.ofNat x), t)
  | 82 :: t => (long t).map fun (x, t) => (.u64 x, t)
  | 114 :: t => (long t).map fun (x, t) => (.s64 x.toInt64, t)
  | 85 :: t => (long t).map fun (x, t) => (.usec x, t)
  | 84 :: t => do
    let (a, t) ← word t
    let (b, t) ← word t
    return (.time (UInt32.ofNat a) (UInt32.ofNat b), t)
  | 116 :: t => (cstr t).map fun (s, t) => (.string (bytes s), t)
  | 78 :: t => some (.null, t)
  | 49 :: t => some (.bool true, t)
  | 48 :: t => some (.bool false, t)
  | 120 :: t => do
    let (n, t) ← word t
    let (d, t) ← splitN n t
    return (.bytes (bytes d), t)
  | 97 :: f :: c :: t => (word t).map fun (r, t) =>
    (.sampleSpec ⟨UInt8.ofNat f, UInt8.ofNat c, UInt32.ofNat r⟩, t)
  | 109 :: n :: t => (splitN n t).map fun (p, t) => (.channelMap (bytes p), t)
  | 118 :: n :: t => do
    let (d, t) ← splitN (4 * n) t
    let xs := (List.range n).map fun i => UInt32.ofNat (num ((d.drop (4 * i)).take 4))
    return (.volumes xs, t)
  | 80 :: t => (entries t.length t []).map fun (es, t) => (.props es, t)
  | _ => none

private def modelAll : Nat → List Nat → Option (List Value)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, xs => do
    let (v, t) ← modelRead xs
    return v :: (← modelAll fuel t)

/-- Kind, two 32-bit words, a byte string and a list of keys and values. -/
private abbrev Seed := Nat × Nat × Nat × List Nat × List (List Nat × List Nat)

private def genByte : Gen Nat :=
  Gen.frequency (Gen.nat 255) [(1, Gen.pure 0), (1, Gen.pure 255), (8, Gen.nat 255)]

private def genWord : Gen Nat :=
  Gen.frequency (Gen.nat none32)
    [(1, Gen.pure 0), (1, Gen.pure none32), (2, Gen.nat 300), (3, Gen.nat none32)]

private def genKey : Gen (List Nat) := Gen.listOf 12 (Gen.natRange 1 255)

private def genSeed : Gen Seed := do
  let data ← Gen.frequency genKey
    [(5, genKey), (3, Gen.listOf 40 genByte), (1, Gen.vector 260 genByte)]
  let key := Gen.frequency genKey [(20, genKey), (1, Gen.listOf 4 genByte)]
  return (← Gen.nat 12, ← genWord, ← genWord, data, ← Gen.listOf 4 (Gen.pair key
    (Gen.listOf 20 genByte)))

private def valueOf : Seed → Value
  | (kind, a, b, data, es) =>
    let x := UInt32.ofNat a
    let y := UInt32.ofNat b
    let wide : UInt64 := (x.toUInt64 <<< 32) + y.toUInt64
    match kind with
    | 0 => .u32 x
    | 1 => .u64 wide
    | 2 => .s64 wide.toInt64
    | 3 => .usec wide
    | 4 => .time x y
    | 5 => .string (bytes data)
    | 6 => .null
    | 7 => .bool (a % 2 == 0)
    | 8 => .bytes (bytes data)
    | 9 => .sampleSpec ⟨UInt8.ofNat a, UInt8.ofNat b, y⟩
    | 10 => .channelMap (bytes data)
    | 11 => .volumes (data.map fun n => x + UInt32.ofNat n)
    | _ => .props (es.map fun (k, v) => ⟨bytes k, bytes v⟩)

/-- Whether a value can be encoded, by the document's rules. -/
private def sound : Value → Bool
  | .string s => !s.toList.contains 0
  | .channelMap p => p.size < 256
  | .volumes xs => xs.length < 256
  | .props es => es.all fun e => !e.key.toList.contains 0
  | _ => true

/-- One value between a prefix and a suffix. -/
private def roundTrip (c : Seed × List Nat × List Nat) : Bool :=
  let (seed, pre, suf) := c
  let v := valueOf seed
  match Value.encode lim v with
  | .error _ => !sound v
  | .ok b =>
    sound v && b == bytes (model v) && b.size == v.wireSize &&
      (Value.decodeAt lim (bytes pre ++ b ++ bytes suf) pre.length).toOption ==
        some (v, pre.length + b.size) &&
      (Value.decodeAll lim b).toOption == some [v]

private def placed : List Value → Bool
  | .props _ :: .string _ :: _ => false
  | .props _ :: .null :: _ => false
  | _ :: rest => placed rest
  | [] => true

/-- A sequence, strictly and by prefixes before arbitrary bytes. -/
private def sequence (c : List Seed × List Nat) : Bool :=
  let (seeds, suf) := c
  let vs := seeds.map valueOf
  match Value.encodeAll lim vs with
  | .error _ => !(vs.all sound && placed vs)
  | .ok b =>
    vs.all sound && placed vs && b == bytes (vs.flatMap model) &&
      (Value.decodeAll lim b).toOption == some vs &&
      (List.range (vs.length + 1)).all fun n =>
        (Value.decodePrefix lim (b ++ bytes suf) n).toOption == some (vs.take n)

/-- The decoders answer as the reference decoder does, and what was decoded is written back
to the same bytes. -/
private def agrees (xs : List Nat) : Bool :=
  let b := bytes xs
  let one := match Value.decodeAt lim b 0 with
    | .error _ => (modelRead xs).isNone
    | .ok (v, next) =>
      (modelRead xs).map (fun (w, t) => (w, xs.length - t.length)) == some (v, next) &&
        0 < next && next ≤ xs.length && (Value.encode lim v).toOption == some (b.extract 0 next)
  one && (Value.decodeAll lim b).toOption == modelAll xs.length xs

/-- Bytes that often start a value: tags, small counts and noise. -/
private def genGarbage : Gen (List Nat) :=
  Gen.listOf 60 (Gen.frequency genByte
    [(6, do return (ascii "LRrUTtN10xamvPBVf").getD (← Gen.nat 16) 0), (6, Gen.pure 0),
     (3, Gen.nat 4), (2, genByte)])

/-- Valid sequences with a few bytes changed and the end cut off. -/
private def genMutation : Gen (List Nat) := do
  let vs := (← Gen.listOf 4 genSeed).map valueOf
  let xs := vs.flatMap model
  let edits ← Gen.listOf 2 (Gen.pair (Gen.nat 80) genByte)
  let xs := edits.foldl (fun xs (i, x) => xs.set (i % (xs.length + 1)) x) xs
  let cut ← Gen.frequency (Gen.pure 0) [(2, Gen.pure 0), (1, Gen.nat 30)]
  return xs.take (xs.length - cut)

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let a ← expect "payloads from the protocol document, byte for byte" vectors
  let b ← expect "every payload and every value cut at every length" cuts
  let c ← expect "all 256 tag bytes" tags
  let d ← expect "counts, lengths and property lists that run out or disagree" oversized
  let e ← expect "values and sequences the encoder refuses" refusals
  let f ← expect "payloads at and one above the limit" caps
  let g ← expect "typed readers, missing and wrong fields" typed
  let h ← check "values round-trip between a prefix and a suffix"
    (Gen.pair genSeed (Gen.pair (Gen.listOf 20 genByte) (Gen.listOf 20 genByte))) roundTrip trials
  let i ← check "sequences round-trip strictly and by prefixes"
    (Gen.pair (Gen.listOf 6 genSeed) (Gen.listOf 20 genByte)) sequence trials
  let j ← check "random tags and bytes agree with the reference decoder" genGarbage agrees trials
  let k ← check "mutated and cut payloads agree with the reference decoder" genMutation agrees
    trials
  return a + b + c + d + e + f + g + h + i + j + k

/-- Literal payloads, cuts, tags, caps, typed readers and four properties of the value
codec. -/
def suite : Suite where
  name := "pulse.value"
  run := checks 400

end Tests.Pulse.Value

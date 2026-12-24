import LeanGtk.Backend.DBus.Session
import Tests.Fuzz.Common

/-!
# D-Bus streams from a hostile bus (Plan.md §3.4, §4.10 B-1 to B-3, §9)

`lake exe fuzz dbus [cases [seed [start]]]`. A case is the byte stream that a client reads from
the bus: some messages, how the stream is cut into reads, and how many descriptors the transport
claims. Some streams begin with the authentication reply and the answer to `Hello`, the others
meet a session that is registered already, waits for five answers, listens to one signal and
exports three methods. The generator writes messages with its own encoder in both byte orders:
answers with right and wrong serials and senders, signals, calls, header fields in any order,
bodies of random types with nested variants and dictionaries, and values at the limits of
nesting, of the number of values and of the size. Then it damages lengths, padding, signatures,
names, fields and single bytes. Some cases are plain random bytes.

**What the checker adds to the theorems.** B-1 to B-3 are proved of the definitions: bounds,
progress, correlation, the round trip of everything the encoder writes. Here the compiled code
runs, and a second reader (`judge`) of the wire format, on plain offsets and written from the
D-Bus specification, must agree on every message: the same values, the same position after it,
the same demand for more bytes, or a refusal of the same kind. Besides, for every case:

* an accepted message encodes to exactly the bytes it was read from, with the library's encoder
  and with the one of this file, and no beginning of it is accepted;
* the session delivers the events that a small model of it (`Model`) expects, answers a call
  exactly when it may, and fails where the model fails;
* the same stream in the largest reads, in the generated pieces and byte by byte gives the same
  events, the same bytes to send and the same end, and never leaves more than the limit in the
  buffer.
-/

namespace Tests.Fuzz.DBus
open LeanGtk LeanGtk.DBus Tests.Kit Tests.Fuzz.Common
open LeanGtk.DBus.Wire (Value Atom Message Signature)

/-- Low limits, so that the generated messages reach them. -/
def limits : Limits := { Limits.default with displayReply := 1024, nodes := 120, eventQueue := 6 }

/-! ## A second reading: types -/

/-- One complete type. -/
inductive Ty where
  /-- A basic type or `v`, by its letter. -/
  | one (letter : Char)
  /-- `a…` -/
  | array (item : Ty)
  /-- `a{…}` -/
  | dict (key : Char) (value : Ty)
  /-- `(…)` -/
  | struct (items : List Ty)
  deriving Inhabited

private def basic (c : Char) : Bool := "ybnqiuxtdsogh".contains c

mutual
/-- One type from the front of a signature. The fuel is the number of letters. -/
private def oneType : Nat → List Char → Option (Ty × List Char)
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | 'a' :: '{' :: k :: rest => do
      guard (basic k)
      let (v, '}' :: rest) ← oneType fuel rest | none
      return (.dict k v, rest)
    | 'a' :: rest => do
      let (t, rest) ← oneType fuel rest
      return (.array t, rest)
    | '(' :: rest => do
      let (ts, ')' :: rest) ← manyTypes fuel rest | none
      guard !ts.isEmpty
      return (.struct ts, rest)
    | c :: rest => if basic c || c == 'v' then some (.one c, rest) else none
    | [] => none
/-- Types up to the end or a closing bracket. -/
private def manyTypes : Nat → List Char → Option (List Ty × List Char)
  | 0, s => some ([], s)
  | fuel + 1, s =>
    match s with
    | [] | ')' :: _ => some ([], s)
    | _ => do
      let (t, rest) ← oneType fuel s
      let (ts, rest) ← manyTypes fuel rest
      return (t :: ts, rest)
end

/-- The deepest nesting: arrays, structs, and all containers together. -/
private def depth : Ty → Nat × Nat × Nat
  | .one _ => (0, 0, 0)
  | .array t => let (a, s, n) := depth t; (a + 1, s, n + 1)
  | .dict _ t => let (a, s, n) := depth t; (a + 1, s, n + 2)
  | .struct ts =>
    let (a, s, n) := ts.attach.foldl (fun (a, s, n) ⟨t, _⟩ =>
      let (a', s', n') := depth t; (max a a', max s s', max n n')) (0, 0, 0)
    (a, s + 1, n + 1)

/-- The types of a signature, without any limit. -/
private def spelled (s : String) : Option (List Ty) := do
  let (ts, []) ← manyTypes (s.length + 1) s.toList | none
  return ts

/-- A signature: at most 255 letters, 32 arrays, 32 structs and `most` containers deep. -/
def types (most : Nat) (s : String) : Option (List Ty) := do
  guard (s.utf8ByteSize ≤ 255)
  let ts ← spelled s
  guard (ts.all fun t => let (a, s, n) := depth t; a ≤ 32 && s ≤ 32 && n ≤ most)
  return ts

private def alignment : Ty → Nat
  | .one c => if "ygv".contains c then 1 else if "nq".contains c then 2
    else if "xtd".contains c then 8 else 4
  | .array _ | .dict .. => 4
  | .struct _ => 8

/-! ## A second reading: names -/

private def words (s : String) : List (List Char) := (s.splitOn ".").map (·.toList)

private def wordOK (digit dash : Bool) (w : List Char) : Bool :=
  !w.isEmpty && (digit || !(w.headD 'a').isDigit) && w.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_' ||
      (dash && c == '-')

private def dotted (digit dash : Bool) (s : String) : Bool :=
  s.utf8ByteSize ≤ 255 && (words s).length ≥ 2 && (words s).all (wordOK digit dash)

private def uniqueName (s : String) : Bool :=
  s.utf8ByteSize ≤ 255 && s.toList.head? == some ':' &&
    dotted true true (String.ofList (s.toList.drop 1))

private def pathOK (s : String) : Bool :=
  s == "/" || match s.splitOn "/" with
    | "" :: ws => !ws.isEmpty && ws.all fun w => wordOK true false w.toList
    | _ => false

/-! ## A second reading: values -/

private structure Window where
  bytes : ByteArray
  big : Bool

private abbrev Read := Except Refusal

/-- Skips zeros up to a multiple of `k`. -/
private def Window.pad (w : Window) (p stop k : Nat) : Read Nat := do
  let q := p + gap p k
  if q > stop || (List.range (q - p)).any (fun i => byte w.bytes (p + i) != 0) then throw .bad
  return q

private def Window.nat (w : Window) (p stop n : Nat) : Read Nat :=
  if p + n > stop then .error .bad else .ok (number w.big w.bytes p n)

private def Window.text (w : Window) (p n stop : Nat) : Read String := do
  if p + n + 1 > stop || byte w.bytes (p + n) != 0 then throw .bad
  let b := w.bytes.extract p (p + n)
  if b.data.contains 0 then throw .bad
  let some s := String.fromUTF8? b | throw .bad
  return s

private def Window.basic (w : Window) (c : Char) (p stop : Nat) : Read (Atom × Nat) := do
  match c with
  | 'y' => return (.byte (UInt8.ofNat (← w.nat p stop 1)), p + 1)
  | 'b' =>
    let x ← w.nat p stop 4
    if x > 1 then throw .bad
    return (.boolean (x == 1), p + 4)
  | 'n' => return (.int16 (UInt16.ofNat (← w.nat p stop 2)).toInt16, p + 2)
  | 'q' => return (.uint16 (UInt16.ofNat (← w.nat p stop 2)), p + 2)
  | 'i' => return (.int32 (UInt32.ofNat (← w.nat p stop 4)).toInt32, p + 4)
  | 'u' => return (.uint32 (UInt32.ofNat (← w.nat p stop 4)), p + 4)
  | 'h' => return (.unixFd (UInt32.ofNat (← w.nat p stop 4)), p + 4)
  | 'x' => return (.int64 (UInt64.ofNat (← w.nat p stop 8)).toInt64, p + 8)
  | 't' => return (.uint64 (UInt64.ofNat (← w.nat p stop 8)), p + 8)
  | 'd' => return (.double (UInt64.ofNat (← w.nat p stop 8)), p + 8)
  | 'g' =>
    let n ← w.nat p stop 1
    let s ← w.text (p + 1) n stop
    if (types 64 s).isNone then throw .bad
    return (.signature s, p + n + 2)
  | _ =>
    let n ← w.nat p stop 4
    let s ← w.text (p + 4) n stop
    if c == 'o' && !pathOK s then throw .bad
    return (if c == 'o' then .objectPath s else .string s, p + n + 5)

private def count (nodes : Nat) : Read Nat :=
  if nodes + 1 > limits.nodes then .error (.limit .nodes) else .ok (nodes + 1)

/-- The value of type `t` at `p`, with `levels` containers to spare: the value, the position
after it, and the number of values so far. -/
private def Window.value (w : Window) (levels : Nat) (t : Ty) (p stop nodes : Nat) :
    Read (Value × Nat × Nat) := do
  let nodes ← count nodes
  let p ← w.pad p stop (alignment t)
  if let .one c := t then
    if c != 'v' then
      let (a, p) ← w.basic c p stop
      return (.atom a, p, nodes)
  let levels + 1 := levels | throw .bad
  match t with
  | .one _ =>
    let n ← w.nat p stop 1
    let s ← w.text (p + 1) n stop
    let some [t] := types levels s | throw .bad
    let (v, p, nodes) ← w.value levels t (p + n + 2) stop nodes
    return (.variant s v, p, nodes)
  | .struct ts =>
    let mut out := #[]
    let mut at_ := (p, nodes)
    for t in ts do
      let (v, next) ← w.value levels t at_.1 stop at_.2
      out := out.push v
      at_ := next
    return (.record out.toList, at_)
  | .array item =>
    let n ← w.nat p stop 4
    let start ← w.pad (p + 4) stop (alignment item)
    if n > 0x4000000 || start + n > stop then throw .bad
    let mut out := #[]
    let mut at_ := (start, nodes)
    for _ in [:n] do
      if at_.1 ≥ start + n then break
      let (v, next) ← w.value levels item at_.1 (start + n) at_.2
      out := out.push v
      at_ := next
    return (.array out.toList, at_)
  | .dict key item =>
    let levels + 1 := levels | throw .bad
    let n ← w.nat p stop 4
    let start ← w.pad (p + 4) stop 8
    if n > 0x4000000 || start + n > stop then throw .bad
    let mut out := #[]
    let mut at_ := (start, nodes)
    for _ in [:n] do
      if at_.1 ≥ start + n then break
      let nodes ← count at_.2
      let p ← w.pad at_.1 (start + n) 8
      let nodes ← count nodes
      let p ← w.pad p (start + n) (alignment (.one key))
      let (k, p) ← w.basic key p (start + n)
      let (v, next) ← w.value levels item p (start + n) nodes
      out := out.push (k, v)
      at_ := next
    let keys := out.toList.map (·.1)
    if keys.eraseDups.length != keys.length then throw .bad
    return (.dict out.toList, at_)
termination_by levels

/-- A whole section: these types one after the other, or header fields up to the end. -/
private def Window.section_ (w : Window) (ts : Option (List Ty)) : Read (List Value) := do
  let stop := w.bytes.size
  let mut out := #[]
  let mut at_ := (0, 0)
  match ts with
  | some ts =>
    for t in ts do
      let (v, next) ← w.value 64 t at_.1 stop at_.2
      out := out.push v
      at_ := next
  | none =>
    for _ in [:stop] do
      if at_.1 ≥ stop then break
      -- The array around the fields has used one level.
      let (v, next) ← w.value 63 (.struct [.one 'y', .one 'v']) at_.1 stop at_.2
      out := out.push v
      at_ := next
  if at_.1 != stop then throw .bad
  return out.toList

/-! ## A second reading: messages -/

/-- The header field with this code. -/
def fieldOf (fields : List Value) (code : UInt8) : Option Value :=
  fields.findSome? fun
    | .record [.atom (.byte k), .variant _ v] => if k == code then some v else none
    | _ => none

/-- The text of a header field. -/
def textOf (fields : List Value) (code : UInt8) : Option String :=
  match fieldOf fields code with
  | some (.atom (.string s)) | some (.atom (.objectPath s)) | some (.atom (.signature s)) => some s
  | _ => none

private def fieldOK : Value → Bool
  | .record [.atom (.byte k), .variant _ v] =>
    match k.toNat, v with
    | 1, .atom (.objectPath s) => s != "/org/freedesktop/DBus/Local"
    | 2, .atom (.string s) => dotted false false s && s != "org.freedesktop.DBus.Local"
    | 3, .atom (.string s) => s.utf8ByteSize ≤ 255 && wordOK false false s.toList
    | 4, .atom (.string s) => dotted false false s
    | 5, .atom (.uint32 n) => n != 0
    | 6, .atom (.string s) | 7, .atom (.string s) => uniqueName s || dotted false true s
    | 8, .atom (.signature _) | 9, .atom (.uint32 _) => true
    | k, _ => k > 9
  | _ => false

/-- Every descriptor index is below `fds`. The fuel bounds the nesting: 64 containers, of which a
dictionary counts for two. -/
private def descriptorsOK (fds : Nat) : Nat → Value → Bool
  | 0, _ => false
  | fuel + 1, v => match v with
    | .atom (.unixFd i) => i.toNat < fds
    | .atom _ => true
    | .array xs | .record xs => xs.all (descriptorsOK fds fuel)
    | .dict xs => xs.all fun (k, x) =>
      (match k with | .unixFd i => i.toNat < fds | _ => true) && descriptorsOK fds fuel x
    | .variant _ x => descriptorsOK fds fuel x

/-- What the bytes from an offset on should give. -/
inductive Verdict where
  /-- More bytes, at least up to this offset. -/
  | need (stop : Nat)
  /-- A message, and the offset after it. -/
  | message (m : Message) (next : Nat)
  /-- A refusal. -/
  | refused (why : Refusal)

/-- What the bytes from `start` on should give, with `fds` descriptors. -/
def judge (b : ByteArray) (start fds : Nat) : Verdict := Id.run do
  if b.size < start + 16 then return .need (start + 16)
  let order := byte b start
  let big := order == 66
  let kind := byte b (start + 1)
  let body := number big b (start + 4) 4
  let serial := number big b (start + 8) 4
  let fields := number big b (start + 12) 4
  let bodyAt := 16 + fields + gap fields 8
  if (order != 66 && order != 108) || byte b (start + 3) != 1 || kind == 0 || serial == 0 ||
      fields > 0x4000000 || bodyAt + body > 0x8000000 then return .refused .bad
  if bodyAt + body > limits.displayReply then return .refused (.limit .displayReply)
  let stop := start + bodyAt + body
  if b.size < stop then return .need stop
  if (List.range (gap fields 8)).any fun i => byte b (start + 16 + fields + i) != 0 then
    return .refused .bad
  let result : Read Message := do
    let fs ← Window.section_ ⟨b.extract (start + 16) (start + 16 + fields), big⟩ none
    let ts ← match fieldOf fs 8 with
      | none => pure []
      | some (.atom (.signature s)) => match types 64 s with
        | some ts => pure ts
        | none => throw .bad
      | some _ => throw .bad
    let vs ← Window.section_ ⟨b.extract (start + bodyAt) stop, big⟩ (some ts)
    let codes := fs.filterMap fun
      | .record [.atom (.byte k), _] => some k
      | _ => none
    let needed : List UInt8 := match kind with
      | 1 => [1, 3]
      | 2 => [5]
      | 3 => [4, 5]
      | 4 => [1, 2, 3]
      | _ => []
    let claimed := match fieldOf fs 9 with
      | some (.atom (.uint32 n)) => n.toNat
      | _ => 0
    unless codes.eraseDups.length == fs.length && fs.all fieldOK && needed.all codes.contains &&
        claimed == fds && (fs ++ vs).all (descriptorsOK fds 70) do throw .bad
    return { endian := if big then .big else .little, kind := UInt8.ofNat kind
             flags := UInt8.ofNat (byte b (start + 2)), serial := UInt32.ofNat serial
             fields := fs, body := vs }
  match result with
  | .ok m => return .message m stop
  | .error why => return .refused why

/-! ## Writing messages -/

/-- Appends a value of this type to a section. A value of another type writes nothing. The fuel
bounds the nesting. -/
private def write (big : Bool) : Nat → Ty → Value → ByteArray → ByteArray
  | 0, _, _, b => b
  | fuel + 1, t, v, b =>
    let b := b ++ fill (gap b.size (alignment t)) 0
    -- The length in front of an array counts neither itself nor the first padding.
    let sized (align : Nat) (items : ByteArray → ByteArray) : ByteArray :=
      let start := b.size + 4 + gap (b.size + 4) align
      let whole := items (b ++ fill (start - b.size) 0)
      b ++ put big 4 (whole.size - start) ++ whole.extract (b.size + 4) whole.size
    let signature (s : String) := bytesOf [s.utf8ByteSize] ++ s.toUTF8 ++ bytesOf [0]
    match t, v with
    | .one _, .atom a =>
      b ++ match a with
        | .byte x => bytesOf [x.toNat]
        | .boolean x => put big 4 (if x then 1 else 0)
        | .int16 x => put big 2 x.toUInt16.toNat
        | .uint16 x => put big 2 x.toNat
        | .int32 x => put big 4 x.toUInt32.toNat
        | .uint32 x | .unixFd x => put big 4 x.toNat
        | .int64 x => put big 8 x.toUInt64.toNat
        | .uint64 x | .double x => put big 8 x.toNat
        | .string s | .objectPath s => put big 4 s.utf8ByteSize ++ s.toUTF8 ++ bytesOf [0]
        | .signature s => signature s
    | .one _, .variant s v =>
      match spelled s with
      | some [t] => write big fuel t v (b ++ signature s)
      | _ => b
    | .array t, .array xs => sized (alignment t) (xs.foldl (fun b x => write big fuel t x b))
    | .dict k t, .dict xs => sized 8 (xs.foldl (fun b (a, x) =>
        write big fuel t x (write big fuel (.one k) (.atom a) (b ++ fill (gap b.size 8) 0))))
    | .struct ts, .record xs => (ts.zip xs).foldl (fun b (t, x) => write big fuel t x b) b
    | _, _ => b

/-- The letters of a type. -/
private def spell : Ty → String
  | .one c => c.toString
  | .array t => "a" ++ spell t
  | .dict k t => "a{" ++ k.toString ++ spell t ++ "}"
  | .struct ts => "(" ++ ts.attach.foldl (fun s ⟨t, _⟩ => s ++ spell t) "" ++ ")"

/-- More than the nesting of any generated value. -/
private def fuel : Nat := 200

/-- One header field. -/
private def field (code : Nat) (tag : String) (v : Value) : Value :=
  .record [.atom (.byte (UInt8.ofNat code)), .variant tag v]

private def str (s : String) : Value := .atom (.string s)
private def u32 (n : Nat) : Value := .atom (.uint32 (UInt32.ofNat n))
private def text (code : Nat) (s : String) : Value := field code "s" (str s)
private def path (s : String) : Value := field 1 "o" (.atom (.objectPath s))
private def tagged (s : String) : Value := field 8 "g" (.atom (.signature s))

private def writeFields (big : Bool) (fields : List Value) : ByteArray :=
  fields.foldl (fun b f => write big fuel (.struct [.one 'y', .one 'v']) f b) ByteArray.empty

private def writeBody (big : Bool) (args : List (Ty × Value)) : ByteArray :=
  args.foldl (fun b (t, v) => write big fuel t v b) ByteArray.empty

/-- The bytes of a message, with the encoder of this file. -/
def rewrite (m : Message) : Option ByteArray := do
  let big := m.endian matches .big
  let fields := writeFields big m.fields
  let ts ← spelled ((textOf m.fields 8).getD "")
  guard (ts.length == m.body.length)
  let body := writeBody big (ts.zip m.body)
  return bytesOf [if big then 66 else 108, m.kind.toNat, m.flags.toNat, 1] ++
    put big 4 body.size ++ put big 4 m.serial.toNat ++ put big 4 fields.size ++
    fields ++ fill (gap fields.size 8) 0 ++ body

/-! ## Cases -/

/-- One message before it becomes bytes, and what is wrong with it. -/
structure Draft where
  /-- The byte order. -/
  big : Bool := false
  /-- The kind of message. -/
  kind : Nat := 1
  /-- 1: no answer wanted. -/
  flags : Nat := 0
  /-- The serial number. -/
  serial : Nat := 9
  /-- The header fields without `SIGNATURE`. -/
  fields : List Value := []
  /-- How many fields stand before `SIGNATURE`. -/
  place : Nat := 0
  /-- The arguments. -/
  args : List (Ty × Value) := []
  /-- Another signature than the one of the arguments. -/
  says : Option String := none
  /-- Added to the length of the fields, modulo 2³². -/
  fieldsOff : Nat := 0
  /-- Added to the length of the body, modulo 2³². -/
  bodyOff : Nat := 0
  /-- The bytes before the body. -/
  padding : Nat := 0
  /-- Bytes after the last argument, counted in the length. -/
  extra : ByteArray := ByteArray.empty
  /-- Changed bytes of the first 16. -/
  inHead : List (Nat × Nat) := []
  /-- Changed bytes of the fields. -/
  inFields : List (Nat × Nat) := []
  /-- Changed bytes of the body. -/
  inBody : List (Nat × Nat) := []

/-- The bytes of a draft. -/
def Draft.bytes (d : Draft) : ByteArray :=
  let own := if d.args.isEmpty then none else some (String.join (d.args.map (spell ·.1)))
  let sig := match d.says <|> own with
    | some s => [tagged s]
    | none => []
  let fields := edit (writeFields d.big (d.fields.take d.place ++ sig ++ d.fields.drop d.place))
    d.inFields
  let body := edit (writeBody d.big d.args ++ d.extra) d.inBody
  let head := bytesOf [if d.big then 66 else 108, d.kind, d.flags, 1] ++
    put d.big 4 (body.size + d.bodyOff) ++ put d.big 4 d.serial ++
    put d.big 4 (fields.size + d.fieldsOff)
  edit head d.inHead ++ fields ++ fill (gap fields.size 8) d.padding ++ body

/-- One stream. -/
structure Case where
  /-- The answer to the authentication, for a session that starts at the beginning. -/
  hello : Option ByteArray := none
  /-- The messages. -/
  drafts : List Draft := []
  /-- Bytes after the messages. -/
  tail : ByteArray := ByteArray.empty
  /-- Changed bytes. -/
  edits : List (Nat × Nat) := []
  /-- Only so many bytes arrive. -/
  cut : Option Nat := none
  /-- The sizes of the reads. -/
  reads : List Nat := []
  /-- How many descriptors come with every message. The session never takes any. -/
  fds : Nat := 0

/-- The messages without the authentication. -/
private def Case.stream (c : Case) : ByteArray :=
  c.drafts.foldl (fun b d => b ++ d.bytes) ByteArray.empty ++ c.tail

/-- Everything that arrives. -/
def Case.bytes (c : Case) : ByteArray :=
  let b := edit (c.hello.getD ByteArray.empty ++ c.stream) c.edits
  b.extract 0 (c.cut.getD b.size)

/-! ## A model of the session -/

private def bus : String := "org.freedesktop.DBus"
private def me : String := ":1.42"
private def guid : String := "0123456789abcdef0123456789abcdef"

/-- What an answer is for. -/
inductive Ask where
  /-- A call of the user. -/
  | plain
  /-- The owner of a name. -/
  | owner (name : String)
  /-- A signal to listen to, or to ignore again. -/
  | rule (r : Session.Rule) (adding : Bool)

/-- What the session should know. -/
structure Model where
  /-- The own name, once registered. -/
  name : Option String := none
  /-- `Hello` was refused. -/
  closed : Bool := false
  /-- Serial, expected sender and purpose of the open calls. -/
  pending : List (Nat × String × Ask) := [(1, bus, .plain)]
  /-- The signals to deliver. -/
  rules : List Session.Rule := []
  /-- The next serial. -/
  next : Nat := 2
  /-- The methods are exported. -/
  exports : Bool := false

/-- An event as the model expects it. -/
structure Expected where
  /-- The event without its message. -/
  what : String
  /-- The message in it. -/
  message : Option Message := none
  /-- A message to send. The order of its fields does not matter. -/
  send : Option Message := none

private def ruleA : Session.Rule := ⟨":1.7", "org.a.Player", "Changed", some "/a/b", "s"⟩
private def ruleB : Session.Rule := ⟨bus, bus, "NameOwnerChanged", none, "sss"⟩

private def handle (sender : String) : List Value → Export.Answer
  | [.atom (.uint32 13)] => .failed "org.a.Error.No" "no"
  | [.atom (.uint32 n)] => .returned [str sender] (some n)
  | _ => .returned []

private def methods : List Export.Method :=
  [⟨"/app", "org.a.Menu", "Click", "u", "s", handle⟩,
   ⟨"/app", "org.a.Menu", "Open", "", "", handle⟩,
   ⟨"/app", "org.a.Window", "Open", "", "", handle⟩]

/-- What a call gives, with or without the methods above: an action, and the answer as an error
or as the arguments. -/
private def invoked (exports : Bool) (sender : String) (m : Message) :
    Option UInt32 × (String ⊕ List String) :=
  let err (s : String) := (none, .inl ("org.freedesktop.DBus.Error." ++ s))
  let sig := (textOf m.fields 8).getD ""
  if !exports || textOf m.fields 1 != some "/app" then err "UnknownObject" else
  match textOf m.fields 3, textOf m.fields 2 with
  | some "Click", some "org.a.Menu" | some "Click", none =>
    match m.body with
    | [.atom (.uint32 n)] =>
      if n == 13 then (none, .inl "org.a.Error.No") else (some n, .inr [sender])
    | _ => err "InvalidArgs"
  | some "Open", some "org.a.Menu" | some "Open", some "org.a.Window" =>
    if sig == "" then (none, .inr []) else err "InvalidArgs"
  | _, _ => err "UnknownMethod"

private def listens (m : Message) (sender : String) (r : Session.Rule) : Bool :=
  sender == r.sender && textOf m.fields 2 == some r.interface &&
    textOf m.fields 3 == some r.member && (r.path.isNone || textOf m.fields 1 == r.path) &&
    (textOf m.fields 8).getD "" == r.signature

private def Ask.show (serial : Nat) : Ask → String
  | .plain => s!"returned {serial}"
  | .owner n => s!"owner {serial} {n}"
  | .rule r adding => s!"changed {serial} {r.member} {adding}"

/-- What one good message does. `none` ends the session with an error. -/
def Model.take (s : Model) (m : Message) : Option (Model × Expected) :=
  let ignored := some (s, { what := "ignored" })
  let to := textOf m.fields 6
  if s.closed then none
  else if m.kind > 4 then ignored
  else match textOf m.fields 7 with
  | none => none
  | some sender =>
    if sender != bus && !uniqueName sender then none
    else if m.kind == 2 || m.kind == 3 then
      let serial := match fieldOf m.fields 5 with
        | some (.atom (.uint32 n)) => n.toNat
        | _ => 0
      match s.pending.find? (·.1 == serial) with
      | none => ignored
      | some (_, peer, ask) =>
        if sender != peer && !(sender == bus && m.kind == 3) then ignored else
        let left := { s with pending := s.pending.filter (·.1 != serial) }
        let failed : Expected := { what := s!"failed {serial}", message := some m }
        match s.name with
        | none =>
          if m.kind == 3 then some ({ left with closed := true }, failed) else
          match m.body with
          | [.atom (.string n)] =>
            if uniqueName n && (to.isNone || to == some n) then
              some ({ left with name := some n }, { what := s!"registered {n}" })
            else none
          | _ => none
        | some name =>
          if to != some name then ignored
          else if m.kind == 3 then some (left, failed)
          else match ask, m.body with
          | .plain, _ => some (left, { what := ask.show serial, message := some m })
          | .owner _, [.atom (.string o)] =>
            if uniqueName o then some (left, { what := s!"{ask.show serial} {o}" }) else none
          | .owner _, _ => none
          | .rule r adding, [] =>
            let rules := if adding then r :: s.rules else s.rules.filter (· != r)
            some ({ left with rules }, { what := ask.show serial })
          | .rule .., _ => none
    else match s.name with
    | none => ignored
    | some name =>
      if (to.any fun d => uniqueName d && d != name) then ignored
      else if m.kind == 4 then
        if s.rules.any (listens m sender) then
          some (s, { what := s!"signal {sender}", message := some m })
        else ignored
      else if to.isNone then ignored
      else
        let (action, answer) := invoked s.exports sender m
        let event : Expected := match action with
          | some n => { what := s!"action {n} {sender}", message := some m }
          | none => { what := "ignored" }
        if m.flags % 2 == 1 then some (s, event) else
        let back := [field 5 "u" (.atom (.uint32 m.serial)), text 6 sender]
        let serial := UInt32.ofNat s.next
        let reply : Message := match answer with
          | .inl e => ⟨m.endian, 3, 1, serial, text 4 e :: tagged "s" :: back,
              [str (if e == "org.a.Error.No" then "no" else ((e.splitOn ".").getLastD ""))]⟩
          | .inr [] => ⟨m.endian, 2, 1, serial, back, []⟩
          | .inr xs => ⟨m.endian, 2, 1, serial, tagged "s" :: back, xs.map str⟩
        some ({ s with next := s.next + 1 }, { event with send := some reply })

/-- How a stream ends. -/
inductive End where
  /-- An error. The offset does not matter. -/
  | failed (why : Refusal)
  /-- All complete messages were taken: the bytes left, the own name, and whether the bus may
  close the connection now. -/
  | open_ (left : Nat) (name : Option String) (done : Bool)
  deriving BEq, Repr

private def helloCall : Message :=
  ⟨.little, 1, 0, 1, [path "/org/freedesktop/DBus", text 2 bus, text 3 "Hello", text 6 bus], []⟩

/-- The events that a whole stream should give, and its end. -/
def Model.run (s : Model) (login : Bool) (b : ByteArray) : Array Expected × End := Id.run do
  let mut s := s
  let mut out := #[]
  let mut p := 0
  if login then
    let isHex (n : Nat) := (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)
    for i in [:min 37 b.size] do
      let x := byte b i
      let ok := match i with
        | 0 => x == 79
        | 1 => x == 75
        | 2 => x == 32
        | 35 => x == 13
        | 36 => x == 10
        | _ => isHex x
      if !ok then return (out, .failed .bad)
    if b.size < 37 then return (out, .open_ 0 none false)
    if (String.fromUTF8? (b.extract 3 35)).map (·.toLower) != some guid then
      return (out, .failed .bad)
    out := out.push { what := s!"authenticated {guid}", send := some helloCall }
    p := 37
  for _ in [:b.size + 1] do
    match judge b p 0 with
    | .need _ =>
      let left := b.size - p
      return (out, .open_ left s.name (left == 0 && s.pending.isEmpty))
    | .refused why => return (out, .failed why)
    | .message m next =>
      match s.take m with
      | none => return (out, .failed .bad)
      | some (s', e) =>
        s := s'
        out := out.push e
        p := next
  return (out, .failed .bad)

/-! ## Running the session -/

private abbrev Live := Session.State limits

private def address : Address := ⟨.path "/bus".toUTF8, some guid⟩

/-- The session before the first byte arrives. -/
private def fresh : Result Live := do
  let (s, _) ← Session.start limits address 1000
  return s

private def greeting : ByteArray := s!"OK {guid}\r\n".toUTF8

private def answer (serial : Nat) (args : List (Ty × Value)) : Draft :=
  { kind := 2, flags := 1, args, fields := [field 5 "u" (u32 serial), text 7 bus, text 6 me] }

/-- The registered session: it listens to `ruleA` and waits for the answers 3 to 7. -/
private def ready : Result Live := do
  let s ← (← fresh).feed (greeting ++ (answer 1 [(.one 's', str me)]).bytes)
  let s ← s.state.feed ByteArray.empty
  let w ← (← s.state.expose methods).subscribe ruleA
  let s ← w.state.feed (answer 2 []).bytes
  let w ← s.state.call { destination := ":1.7", path := "/a/b", member := "Get" }
  let w ← w.state.call { destination := bus, path := "/", member := "ListNames" }
  let w ← w.state.resolve "org.a.B"
  let w ← w.state.subscribe ruleB
  let w ← w.state.unsubscribe ruleA
  unless w.serial == 7 do throw (.invalidArgument "the prepared session has other serials")
  return w.state

/-- The model of `ready`. -/
private def readyModel : Model where
  name := some me
  pending := [(3, ":1.7", .plain), (4, bus, .plain), (5, bus, .owner "org.a.B"),
    (6, bus, .rule ruleB true), (7, bus, .rule ruleA false)]
  rules := [ruleA]
  next := 8
  exports := true

/-- An event as the session gives it. -/
private structure Got where
  what : String
  message : Option Message := none
  send : ByteArray

private def got (e : Session.Event) (send : ByteArray) : Got :=
  match e with
  | .need => ⟨"need", none, send⟩
  | .authenticated g => ⟨s!"authenticated {g}", none, send⟩
  | .registered n => ⟨s!"registered {n}", none, send⟩
  | .owner serial n o => ⟨s!"owner {serial} {n} {o}", none, send⟩
  | .changed serial r on => ⟨s!"changed {serial} {r.member} {on}", none, send⟩
  | .returned serial m => ⟨s!"returned {serial}", some m, send⟩
  | .failed serial m => ⟨s!"failed {serial}", some m, send⟩
  | .signal sender m => ⟨s!"signal {sender}", some m, send⟩
  | .action n sender m => ⟨s!"action {n} {sender}", some m, send⟩
  | .ignored => ⟨"ignored", none, send⟩

private structure Outcome where
  events : Array Got := #[]
  finish : End
  /-- The error, without its offset. -/
  error : Option String := none

/-- Feeds the reads as a driver does: no more than the capacity at once, and all complete
messages are drained before the next read. -/
private def drive (s : Live) (reads : List ByteArray) : Except String Outcome := do
  let mut s := s
  let mut events := #[]
  for read in reads do
    let mut p := 0
    -- Every round with bytes takes at least one, and every other round takes a message.
    for _ in [:2 * read.size + 1] do
      if p ≥ read.size then break
      if s.capacity == 0 then throw "the buffer is full, but the session wants more"
      let n := min s.capacity (read.size - p)
      let mut chunk := read.extract p (p + n)
      p := p + n
      for _ in [:limits.displayReply] do
        match s.feed chunk with
        | .error e =>
          return { events, finish := .failed (refusal e), error := some (toString (unplaced e)) }
        | .ok step =>
          s := step.state
          if s.buffered > limits.displayReply then throw s!"{s.buffered} bytes in the buffer"
          chunk := ByteArray.empty
          if step.event matches .need then
            unless step.send.isEmpty do throw "bytes to send without an event"
            break
          events := events.push (got step.event step.send)
  return { events, finish := .open_ s.buffered s.uniqueName s.eof.isOk }

/-! ## Comparing -/

/-- Equality of values, bit for bit. -/
private def alike : Nat → Value → Value → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match a, b with
    | .atom x, .atom y => x == y
    | .array xs, .array ys | .record xs, .record ys =>
      xs.length == ys.length && (xs.zip ys).all fun (x, y) => alike fuel x y
    | .dict xs, .dict ys =>
      xs.length == ys.length && (xs.zip ys).all fun (x, y) => x.1 == y.1 && alike fuel x.2 y.2
    | .variant s x, .variant t y => s == t && alike fuel x y
    | _, _ => false

private def alikeAll (xs ys : List Value) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => alike fuel x y

private def sameHead (a b : Message) : Bool :=
  a.endian == b.endian && a.kind == b.kind && a.flags == b.flags && a.serial == b.serial

private def same (a b : Message) : Bool :=
  sameHead a b && alikeAll a.fields b.fields && alikeAll a.body b.body

private def sameMaybe : Option Message → Option Message → Bool
  | none, none => true
  | some a, some b => same a b
  | _, _ => false

/-- The bytes are this one message, with its fields in any order. -/
private def carries (b : ByteArray) (m : Message) : Bool :=
  match judge b 0 0 with
  | .message x n => n == b.size && sameHead x m && alikeAll x.body m.body &&
      x.fields.length == m.fields.length && m.fields.all fun f => x.fields.any (alike fuel f)
  | _ => false

private def sendsAsExpected (e : Expected) (g : Got) : Bool :=
  match e.send with
  | none => g.send.isEmpty
  | some m =>
    let begin_ := if e.what.startsWith "authenticated" then "BEGIN\r\n".toUTF8 else ByteArray.empty
    g.send.extract 0 begin_.size == begin_ && carries (g.send.extract begin_.size g.send.size) m

/-! ## Checking -/

/-- How many cases, messages and events ended how. -/
structure Stats where
  /-- Checked streams. -/
  cases : Nat := 0
  /-- Streams in which every message was good. -/
  clean : Nat := 0
  /-- Accepted messages. -/
  messages : Nat := 0
  /-- Malformed messages. -/
  bad : Nat := 0
  /-- Messages with too many values. -/
  nodes : Nat := 0
  /-- Messages that are too long. -/
  long : Nat := 0
  /-- Streams that end inside a message. -/
  short : Nat := 0
  /-- Accepted messages with 32 or more containers in each other. -/
  deep : Nat := 0
  /-- Accepted messages with descriptors. -/
  descriptors : Nat := 0
  /-- Sessions that logged in. -/
  registered : Nat := 0
  /-- Sessions that ended with an error. -/
  failures : Nat := 0
  /-- Answers and errors for a call. -/
  answers : Nat := 0
  /-- Answers for the session itself: owners and changed rules. -/
  controls : Nat := 0
  /-- Delivered signals. -/
  signals : Nat := 0
  /-- Actions of exported methods. -/
  actions : Nat := 0
  /-- Answers sent. -/
  replies : Nat := 0
  /-- Ignored messages. -/
  ignored : Nat := 0
  /-- The longest accepted message. -/
  maxMessage : Nat := 0
  deriving Repr

/-- Every outcome was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.cases == count && (count < 20000 ||
    (4 * s.clean ≥ count && s.messages ≥ count &&
      [s.bad, s.nodes, s.long, s.short, s.deep, s.descriptors, s.registered, s.failures, s.answers,
        s.controls, s.signals, s.actions, s.replies, s.ignored].all (0 < ·)))

private def levels : Nat → Value → Nat
  | 0, _ => 0
  | fuel + 1, v => match v with
    | .atom _ => 0
    | .array xs | .record xs => 1 + xs.foldl (fun n x => max n (levels fuel x)) 0
    | .dict xs => 2 + xs.foldl (fun n x => max n (levels fuel x.2)) 0
    | .variant _ x => 1 + levels fuel x

private def Verdict.show : Verdict → String
  | .need n => s!"a demand for {n} bytes"
  | .message m n => s!"a message of kind {m.kind} up to {n}"
  | .refused why => s!"a refusal ({repr why})"

private def say : Result Message.Scan → String
  | .ok (.need n) => s!"a demand for {n} bytes"
  | .ok (.done m n) => s!"a message of kind {m.kind} up to {n}"
  | .error e => s!"the error '{e}'"

private def agrees (size : Nat) : Verdict → Result Message.Scan → Bool
  | .need n, .ok (.need k) => n == k
  | .message m n, .ok (.done x k) => n == k && same m x
  | .refused why, .error e => refusal e == why && sound size e && match e with
    | .limitExceeded kind _ bound => bound == limits.get kind
    | _ => true
  | _, _ => false

/-- Reads all messages of a stream one after the other. -/
def checkScan (b : ByteArray) (fds : Nat) (stats : Stats) : Except String Stats := do
  let mut stats := stats
  let mut p := 0
  for _ in [:b.size + 1] do
    let v := judge b p fds
    let r := Message.scan limits b p fds
    unless agrees b.size v r do throw s!"at {p}: expected {v.show}, but got {say r}"
    match v, r with
    | .message .., .ok (.done m next) =>
      let own := b.extract p next
      match Message.encode limits m fds with
      | .error e => throw s!"at {p}: not encoded again: '{e}'"
      | .ok again => unless again == own do throw s!"at {p}: encoded as {hex again}"
      unless rewrite m == some own do throw s!"at {p}: these values have other bytes"
      match Message.decode limits own fds with
      | .error e => throw s!"at {p}: refused alone: '{e}'"
      | .ok x => unless same x m do throw s!"at {p}: another message when alone"
      -- A message without fields and body has 16 bytes: cut there, it is whole.
      for n in [0, 15, 16, own.size / 2, own.size - 1].filter (· < own.size) do
        let part := b.extract 0 (p + n)
        let r := Message.scan limits part p fds
        unless (r matches .ok (.need _)) && agrees part.size (judge part p fds) r do
          throw s!"at {p}: {say r} after {n} of {own.size} bytes"
        if (Message.decode limits (own.extract 0 n) fds).isOk then
          throw s!"at {p}: decoded from {n} of {own.size} bytes"
      let deep := (m.fields ++ m.body).any fun v => levels fuel v ≥ 32
      stats := { stats with
        messages := stats.messages + 1
        deep := stats.deep + (if deep then 1 else 0)
        descriptors := stats.descriptors + (if fds > 0 then 1 else 0)
        maxMessage := max stats.maxMessage own.size }
      p := next
    | .refused (.limit .nodes), _ => return { stats with nodes := stats.nodes + 1 }
    | .refused (.limit _), _ => return { stats with long := stats.long + 1 }
    | .refused _, _ => return { stats with bad := stats.bad + 1 }
    | _, _ =>
      return if p < b.size then { stats with short := stats.short + 1 }
        else { stats with clean := stats.clean + 1 }
  throw "the messages do not end"

private def counted (stats : Stats) (what : String) : Stats :=
  let is (s : String) := what.startsWith s
  if is "registered" then { stats with registered := stats.registered + 1 }
  else if is "returned" || is "failed" then { stats with answers := stats.answers + 1 }
  else if is "owner" || is "changed" then { stats with controls := stats.controls + 1 }
  else if is "signal" then { stats with signals := stats.signals + 1 }
  else if is "action" then { stats with actions := stats.actions + 1 }
  else if is "ignored" then { stats with ignored := stats.ignored + 1 }
  else stats

/-- Compares the session with the model, and all ways to cut the stream with each other. -/
private def checkSession (login : Bool) (b : ByteArray) (reads : List Nat) (stats : Stats) :
    Except String Stats := do
  let s ← match if login then fresh else ready with
    | .ok s => pure s
    | .error e => throw s!"the session does not start: '{e}'"
  let (expected, finish) := (if login then {} else readyModel : Model).run login b
  let whole ← drive s [b]
  for i in [:max expected.size whole.events.size] do
    match expected[i]?, whole.events[i]? with
    | some e, some g =>
      unless e.what == g.what && sameMaybe e.message g.message do
        throw s!"event {i}: expected '{e.what}', but got '{g.what}'"
      unless sendsAsExpected e g do throw s!"event {i} ('{e.what}') sends {hex g.send}"
    | some e, none => throw s!"event {i}: expected '{e.what}', but got {repr whole.finish}"
    | none, some g => throw s!"event {i}: expected {repr finish}, but got '{g.what}'"
    | none, none => pure ()
  unless finish == whole.finish do
    throw s!"expected the end {repr finish}, but got {repr whole.finish} {whole.error}"
  let single := (List.range b.size).map fun i => b.extract i (i + 1)
  for (name, parts) in [("in pieces", pieces b reads), ("byte by byte", single)] do
    let o ← drive s parts
    unless o.finish == whole.finish && o.error == whole.error do
      throw s!"{name}: the end is {repr o.finish} {o.error}, not {repr whole.finish} {whole.error}"
    unless o.events.size == whole.events.size && (o.events.zip whole.events).all fun (x, y) =>
        x.what == y.what && x.send == y.send && sameMaybe x.message y.message do
      throw s!"{name}: other events, {o.events.map (·.what)}, not {whole.events.map (·.what)}"
  let stats := whole.events.foldl (fun s g => counted s g.what) stats
  let replies := (expected.filter fun e => e.send.isSome && !e.what.startsWith "auth").size
  return { stats with
    replies := stats.replies + replies
    failures := stats.failures + (if finish matches .failed _ then 1 else 0) }

/-- Checks one stream against everything the module doc lists. -/
def Case.check (c : Case) (stats : Stats) : Except String Stats := do
  let b := c.bytes
  let login := c.hello.isSome
  let start := if login then min b.size (c.hello.getD ByteArray.empty).size else 0
  let stats ← checkScan (b.extract start b.size) c.fds stats
  let stats ← checkSession login b c.reads stats
  return { stats with cases := stats.cases + 1 }

/-! ## Generating values -/

private def letters : List Char := "ybnqiuxtdsog".toList

/-- A type with at most `depth` containers in each other. `h` needs descriptors. -/
private def someType (fds : Nat) : Nat → Gen Ty
  | 0 => do
    if fds > 0 && (← oneIn 6) then return .one 'h'
    if ← oneIn 6 then return .one 'v'
    return .one (← pick 'u' letters)
  | depth + 1 => do
    match ← Gen.nat 9 with
    | 0 | 1 => return .array (← someType fds depth)
    | 2 => return .dict (← pick 's' letters) (← someType fds depth)
    | 3 => return .struct (← Gen.vector (← Gen.natRange 1 3) (someType fds depth))
    | _ => someType fds 0

/-- A number of `bits` bits, often at an end of the range. -/
private def someNumber (bits : Nat) : Gen Nat := do
  let top := 2 ^ bits
  Gen.oneOf (Gen.nat 5) [pick (top - 1) [top / 2, top / 2 - 1, 0, 1],
    return (← Gen.uint64).toNat % top]

private def someText : Gen String :=
  pick "" ["a", "abc", "hello world", "ä€😀", ".", "/", "org.a.B", ":1.7", "1234567"]

private def somePath : Gen String := pick "/" ["/a", "/a/b", "/app", "/_1/Z9/x"]

private def someAtom (fds : Nat) (c : Char) : Gen Atom := do
  match c with
  | 'y' => return .byte (UInt8.ofNat (← someNumber 8))
  | 'b' => return .boolean (← Gen.bool)
  | 'n' => return .int16 (UInt16.ofNat (← someNumber 16)).toInt16
  | 'q' => return .uint16 (UInt16.ofNat (← someNumber 16))
  | 'i' => return .int32 (UInt32.ofNat (← someNumber 32)).toInt32
  | 'u' => return .uint32 (UInt32.ofNat (← someNumber 32))
  | 'h' => return .unixFd (UInt32.ofNat (← Gen.nat (if ← oneIn 9 then fds else fds - 1)))
  | 'x' => return .int64 (UInt64.ofNat (← someNumber 64)).toInt64
  | 't' => return .uint64 (UInt64.ofNat (← someNumber 64))
  | 'd' => return .double (UInt64.ofNat (← someNumber 64))
  | 'g' => return .signature (← pick "" ["s", "a{sv}", "(ii)as", "v", "aaay"])
  | 'o' => return .objectPath (← somePath)
  | _ => return .string (← someText)

/-- A value of this type. The fuel is at least the depth of the type. -/
private def someValue (fds : Nat) : Nat → Ty → Gen Value
  | fuel, .one c => do
    if c != 'v' then return .atom (← someAtom fds c)
    match fuel with
    | 0 => return .variant "y" (.atom (.byte 7))
    | fuel + 1 =>
      let t ← someType fds (min 2 (fuel / 2))
      return .variant (spell t) (← someValue fds fuel t)
  | 0, _ => return .array []
  | fuel + 1, .array t => return .array (← Gen.listOf 3 (someValue fds fuel t))
  | fuel + 1, .dict k t => return .dict (← Gen.listOf 3 do
      return (← someAtom fds k, ← someValue fds fuel t))
  | fuel + 1, .struct ts => do
    let mut out := #[]
    for t in ts do out := out.push (← someValue fds fuel t)
    return .record out.toList

/-- An argument at the limits: many containers in each other, many values, or a long text. -/
private def extreme : Gen (Ty × Value) := do
  match ← Gen.nat 3 with
  | 0 =>
    let n ← Gen.natRange 112 121
    return (.array (.one 'y'), .array (← Gen.vector n (return .atom (← someAtom 0 'y'))))
  | 1 =>
    let n ← Gen.oneOf (Gen.natRange 600 900) [Gen.natRange 830 1030]
    return (.one 's', str (String.ofList (List.replicate n 'x')))
  | _ =>
    -- Runs of one container. Static types allow 32 arrays, 32 structs and 64 in all.
    let wrap (what : Nat) : Ty × Value → Ty × Value := fun (t, v) => match what with
      | 0 => (.one 'v', .variant (spell t) v)
      | 1 => (.array t, .array [v])
      | 2 => (.struct [t], .record [v])
      | _ => (.dict 'y' t, .dict [(.byte 1, v)])
    let near ← pick 32 [31, 32, 33, 30]
    let runs ← match ← Gen.nat 5 with
      | 0 => pure [(← Gen.natRange 61 66, 0)]
      | 1 => pure [(near, 1)]
      | 2 => pure [(near, 2)]
      | 3 => pure [(32, 1), (near, 2)]
      | 4 => pure [(near, 1), (← Gen.natRange 29 34, 0)]
      | _ => pure [(← Gen.natRange 1 6, 3), (← Gen.natRange 18 26, 1), (near, 2)]
    let start := (Ty.one 'y', Value.atom (.byte 1))
    return runs.foldl (fun x (n, what) => (List.range n).foldl (fun x _ => wrap what x) x) start

private def someArgs (fds : Nat) : Gen (List (Ty × Value)) := do
  if ← oneIn 9 then return [← extreme]
  Gen.vector (← pick 1 [0, 1, 2, 3]) do
    let t ← someType fds 3
    return (t, ← someValue fds 6 t)

/-! ## Generating messages -/

/-- Mostly the first value, sometimes one of the others. -/
private def mostly {α : Type} (x : α) (more : List α) : Gen α := do
  if ← oneIn 8 then pick x more else return x

/-- An answer for one of the open calls, or almost. -/
private def someAnswer (login : Bool) : Gen Draft := do
  let serial ← pick (if login then 1 else 3) (if login then [1, 1, 2] else [4, 5, 6, 7, 1, 99])
  let peer := if serial == 3 then ":1.7" else bus
  let sender ← mostly peer [bus, ":1.7", ":1.8", "org.a.B"]
  let to ← mostly [text 6 me] [[], [text 6 ":1.43"], [text 6 "org.a.B"]]
  let failed ← oneIn 5
  let args ← if ← oneIn 8 then someArgs 0 else match serial with
    | 1 => pure [(Ty.one 's', str me)]
    | 5 => pure [(Ty.one 's', str (← mostly ":1.7" ["org.a.B", ":", ""]))]
    | 6 | 7 => pure []
    | _ => someArgs 0
  let error := if failed then [text 4 "org.a.Error.No"] else []
  return { kind := if failed then 3 else 2, flags := 1, args
           fields := [field 5 "u" (u32 serial), text 7 sender] ++ to ++ error }

private def someSignal : Gen Draft := do
  let own ← Gen.bool
  let r := if own then ruleB else ruleA
  let args ← if ← oneIn 8 then someArgs 0 else
    Gen.vector r.signature.length (return (.one 's', str (← someText)))
  let to ← mostly [] [[text 6 me], [text 6 ":1.43"], [text 6 "org.a.B"]]
  return { kind := 4, flags := 1, args
           fields := [path (← mostly (r.path.getD "/") ["/a", "/a/b"]),
             text 2 (← mostly r.interface ["org.a.Other"]), text 3 (← mostly r.member ["Other"]),
             text 7 (← mostly r.sender [":1.9", bus])] ++ to }

private def someCall : Gen Draft := do
  let click ← Gen.bool
  let interface ← pick [text 2 "org.a.Menu"] [[text 2 "org.a.Menu"], [text 2 "org.a.Window"], []]
  let args ← if ← oneIn 8 then someArgs 0
    else if click then pure [(Ty.one 'u', u32 (← pick 13 [0, 1, 7, 0xffffffff]))]
    else pure []
  let to ← mostly [text 6 me] [[], [text 6 ":1.43"], [text 6 "org.a.B"]]
  return { kind := 1, flags := ← pick 0 [0, 1, 2, 3], args
           fields := [path (← mostly "/app" ["/", "/app/x"]),
             text 3 (← mostly (if click then "Click" else "Open") ["Close"]),
             text 7 (← mostly ":1.7" [bus, ":1.8"])] ++ interface ++ to }

/-- Any message with all fields that its kind needs. -/
private def someOther (fds : Nat) : Gen Draft := do
  let kind ← pick 1 [2, 3, 4, 5, 200]
  let all := [path (← somePath), text 2 (← pick "org.a.B" ["a._", "A.b9.C"]),
    text 3 (← pick "Get" ["_", "a9"]), text 4 "org.a.Error", field 5 "u" (u32 (← Gen.natRange 1 9)),
    text 6 (← pick me ["org.a-b.C", ":1.0-x"]), text 7 (← pick bus [":1.7", "org.a.B"])]
  let extra ← Gen.listOf 2 do
    let t ← someType fds 2
    return field (← Gen.natRange 10 255) (spell t) (← someValue fds 6 t)
  return { kind, flags := ← Gen.nat 255, fields := all ++ extra, args := ← someArgs fds }

private def shuffle {α : Type} (xs : List α) : Gen (List α) := do
  let mut out : Array α := #[]
  for x in xs do out := out.insertIdx! (← Gen.nat out.size) x
  return out.toList

private def someDraft (login : Bool) (fds : Nat) : Gen Draft := do
  let d ← if fds > 0 then someOther fds else
    Gen.oneOf (someAnswer login) [someAnswer login, someSignal, someCall, someOther 0]
  let claim ← if fds > 0 then mostly [field 9 "u" (u32 fds)] [[], [field 9 "u" (u32 (fds + 1))]]
    else mostly [] [[field 9 "u" (u32 0)], [field 9 "u" (u32 0)], [field 9 "u" (u32 1)]]
  let fields ← if ← Gen.bool then shuffle (d.fields ++ claim) else pure <| d.fields ++ claim
  let serial ← Gen.oneOf (Gen.natRange 1 99) [Gen.natRange 1 0xffffffff]
  return { d with big := ← Gen.bool, serial, fields, place := ← Gen.nat fields.length }

/-! ## Damage -/

private def badName : Gen String :=
  pick "" [".", "a", "a.", ".a", "a..b", "9.a", "a.9", "a.b-c", ":1", ":1.", "a.b c", "ä.b",
    "/", "//", "/a/", "a/b", "/a-b", "/org/freedesktop/DBus/Local", "org.freedesktop.DBus.Local",
    "a." ++ String.ofList (List.replicate 252 'b'), "a." ++ String.ofList (List.replicate 254 'b'),
    String.ofList (List.replicate 255 'b'), String.ofList (List.replicate 256 'b')]

private def badTypes : Gen String :=
  pick "" ["a", "(", ")", "()", "{sv}", "a{vs}", "a{s}", "a{sss}", "(s", "s)", "z", "ss", "y", "u",
    "a{(s)s}", "aa{sv}", "v", String.ofList (List.replicate 255 'y'),
    String.ofList (List.replicate 256 'y')]

/-- One thing wrong with a message. -/
private def damage (d : Draft) : Gen Draft := do
  let i ← Gen.nat (d.fields.length - 1)
  let without (code : Nat) := d.fields.filter fun
    | .record (.atom (.byte k) :: _) => k.toNat != code
    | _ => true
  -- Offsets that are too large, too small, or wrap.
  let off ← pick 1 [4, 8, 0xffffffff, 0xfffffffc, 0xfffffff8, 0x4000000, 0x8000000, 0x7fffffff]
  match ← Gen.nat 16 with
  | 0 => return { d with fieldsOff := off }
  | 1 => return { d with bodyOff := off }
  | 2 => return { d with padding := ← pick 1 [128, 255] }
  | 3 => return { d with extra := ← noise (← Gen.natRange 1 9) }
  | 4 =>
    let e ← pick (0, 66) [(0, 108), (0, 0), (0, 98), (1, 0), (3, 0), (3, 2)]
    return { d with inHead := [e] }
  | 5 =>
    if ← Gen.bool then return { d with serial := 0 }
    return { d with fields := without 5 ++ [field 5 "u" (u32 0)] }
  | 6 => return { d with says := some (← badTypes) }
  | 7 | 8 => return { d with inFields := ← someEdits 400 }
  | 9 | 10 => return { d with inBody := ← someEdits 400 }
  | 11 => return { d with fields := d.fields.eraseIdx i }
  | 12 =>
    let again := (d.fields.drop i).take 1
    return { d with fields := again ++ d.fields }
  | 13 =>
    -- A name that is not one, or just at the limit.
    let s ← badName
    let code ← Gen.natRange 1 7
    let f := if code == 1 then path s else text code s
    return { d with fields := without code ++ [f] }
  | 14 =>
    -- A field with a value of another type.
    let t ← someType 0 1
    return { d with fields := d.fields.eraseIdx i ++
      [field (← Gen.nat 12) (spell t) (← someValue 0 6 t)] }
  | 15 =>
    -- A zero, or half a letter, inside a text.
    let t ← pick "a\x00b" ["\x00", "ä"]
    let cut := if t == "ä" then [(4, 0xe4)] else []
    return { d with args := (.one 's', str t) :: d.args, inBody := cut }
  | _ => return { d with kind := ← pick 0 [1, 2, 3, 4, 5] }

/-- A stream of messages, whole or damaged, or noise. -/
def gen : Gen Case := do
  let reads ← someCuts
  if ← oneIn 40 then
    return { tail := ← noise (← Gen.nat 80), reads }
  let login ← oneIn 4
  let fds ← if ← oneIn 9 then Gen.natRange 1 3 else pure 0
  let mut drafts ← Gen.listOf 4 (someDraft login fds)
  let mut hello := none
  if login then
    hello := some (s!"OK {← pick guid [guid.toUpper]}\r\n".toUTF8)
    unless ← oneIn 6 do drafts := { answer 1 [(.one 's', str me)] with big := ← Gen.bool } :: drafts
    if ← oneIn 12 then hello := hello.map (edit · [(← Gen.nat 36, ← Gen.nat 255)])
  -- Damage near the end leaves something to do before it.
  if ← oneIn 3 then
    let mut d ← someDraft login fds
    for _ in [:← pick 1 [1, 2]] do d ← damage d
    drafts := drafts ++ [d]
    if ← Gen.bool then drafts := drafts ++ [← someDraft login fds]
  let mut c : Case := { hello, drafts, reads, fds }
  let size := c.bytes.size
  match ← Gen.nat 15 with
  | 0 => c := { c with cut := some (← Gen.nat size) }
  | 1 => c := { c with tail := ← noise (← Gen.natRange 1 20) }
  | 2 => c := { c with edits := ← someEdits size }
  | _ => pure ()
  return c

/-! ## Reducing and running -/

private def Draft.shrink (d : Draft) : List Draft :=
  (if d.fieldsOff != 0 then [{ d with fieldsOff := 0 }] else []) ++
    (if d.bodyOff != 0 then [{ d with bodyOff := 0 }] else []) ++
    (if d.padding != 0 then [{ d with padding := 0 }] else []) ++
    (if d.says.isSome then [{ d with says := none }] else []) ++
    (if d.big then [{ d with big := false }] else []) ++
    (if d.place != 0 then [{ d with place := 0 }] else []) ++
    (shrinkBytes d.extra).map ({ d with extra := · }) ++
    (shrinkList (fun _ => []) d.inHead).map ({ d with inHead := · }) ++
    (shrinkList (fun _ => []) d.inFields).map ({ d with inFields := · }) ++
    (shrinkList (fun _ => []) d.inBody).map ({ d with inBody := · }) ++
    (shrinkList (fun _ => []) d.args).map ({ d with args := · }) ++
    (shrinkList (fun _ => []) d.fields).map ({ d with fields := · })

/-- Simpler cases: with fewer messages, fields, arguments, reads and damage. -/
def Case.shrink (c : Case) : List Case :=
  (if c.cut.isSome then [{ c with cut := none }] else []) ++
    (if c.hello.isSome then [{ c with hello := none }] else []) ++
    (if c.fds != 0 then [{ c with fds := 0 }] else []) ++
    (shrinkBytes c.tail).map ({ c with tail := · }) ++
    (shrinkList Shrink.shrink c.edits).map ({ c with edits := · }) ++
    (shrinkList Draft.shrink c.drafts).map ({ c with drafts := · }) ++
    (shrinkList (fun _ => []) c.reads).map ({ c with reads := · })

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Common.trial gen Case.bytes Case.shrink Case.check {} seed index stats

end Tests.Fuzz.DBus

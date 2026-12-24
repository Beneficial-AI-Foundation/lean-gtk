import LeanGtk.Backend.DBus.Session
import LeanGtk.Backend.IBus.Wire
import LeanGtk.Backend.Portal.Settings
import Tests.Fuzz.Common

/-!
# D-Bus streams from a hostile bus (Plan.md §3.4, §4.10 B-1 to B-3, §9)

**Unfinished (task 21.1).** This file has only the second reader (`judge`) and the value writer,
and neither has been run. The generator, the session model, the checker and the `dbus` command
described below do not exist yet.

`lake exe fuzz dbus [cases [seed [start]]]`. A case is the byte stream that a client reads from
the bus: some messages, how the stream is cut into reads, and how many descriptors the transport
claims. Some streams begin with the authentication reply and the answer to `Hello`, the others
meet a session that is registered already, waits for four answers and exports one method. The
generator writes messages with its own encoder in both byte orders: answers with right and wrong
serials and senders, signals, calls, random header fields, bodies of random types with nested
variants and dictionaries, replies of the settings portal and texts of IBus. Then it damages
lengths, padding, signatures and single bytes. Some cases are plain random bytes.

**What the checker adds to the theorems.** B-1 to B-3 are proved of the definitions: bounds,
progress, correlation, the round trip of everything the encoder writes. Here the compiled code
runs, and a second reader (`judge`) of the wire format, on plain offsets and written from the
D-Bus specification, must agree on every message: the same values, the same position after it,
the same demand for more bytes, or a refusal of the same kind. Besides, for every case:

* an accepted message encodes to exactly the bytes it was read from;
* the session delivers the events that a small model of it (`Model`) expects, answers a call
  exactly when it may, and fails where the model fails;
* the same stream in one piece, in the generated pieces and byte by byte gives the same events,
  the same bytes to send and the same end, and never leaves more than the limit in the buffer;
* a text of IBus and the answer of the settings portal are taken or refused without breaking
  their own bounds.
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

/-- A signature: at most 255 letters, 32 arrays, 32 structs and `most` containers deep. -/
def types (most : Nat) (s : String) : Option (List Ty) := do
  guard (s.utf8ByteSize ≤ 255)
  let (ts, []) ← manyTypes (s.length + 1) s.toList | none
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
      match types 64 s with
      | some [t] => write big fuel t v (b ++ signature s)
      | _ => b
    | .array t, .array xs => sized (alignment t) (xs.foldl (fun b x => write big fuel t x b))
    | .dict k t, .dict xs => sized 8 (xs.foldl (fun b (a, x) =>
        write big fuel t x (write big fuel (.one k) (.atom a) (b ++ fill (gap b.size 8) 0))))
    | .struct ts, .record xs => (ts.zip xs).foldl (fun b (t, x) => write big fuel t x b) b
    | _, _ => b

end Tests.Fuzz.DBus

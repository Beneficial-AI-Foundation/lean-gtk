import LeanGtk.Text.Unicode.Bidi
import Tests.Kit.Suite

/-! # Full Unicode 17.0.0 bidirectional conformance (Plan.md §4.4 T-8, §9)

Run both pinned assets through L2 as single-line paragraphs. Class vectors
use each enabled direction in the row mask. Character vectors also check
the paragraph base and exercise bracket handling with actual scalar values.
The files do not test paragraph splitting, glyph mirroring or shaping.
-/

namespace Tests.Unicode.BidiConformance
open LeanGtk.Bidi

private abbrev Levels := Array (Option FinalLevel)

private def tokens (s : String) : List String :=
  (s.splitToList (fun c => c == ' ' || c == '\t')).filter (!·.isEmpty)

private def scalar (s : String) : Option Char := do
  guard (!s.isEmpty && s.length ≤ 6)
  let mut cp := 0
  for c in s do
    let n ← if '0' ≤ c && c ≤ '9' then some (c.toNat-48)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat-55)
      else none
    cp := 16*cp+n
  guard cp.isValidChar
  return Char.ofNat cp

private def levels (s : String) : Option Levels := do
  let mut out := #[]
  for t in tokens s do
    if t == "x" then out := out.push none
    else
      let n ← t.toNat?
      if h : n < 127 then out := out.push (some ⟨n,h⟩) else return ← none
  guard (!out.isEmpty)
  return out

private def order (s : String) : Option (List Nat) :=
  (tokens s).mapM String.toNat?

private structure Expected where
  resolved : Levels
  visual : List Nat
  base : Option Nat := none

private inductive Record where
  | setLevels (ls : Levels)
  | setOrder (indices : List Nat)
  | classes (input : Array Class) (mask : Nat)
  | characters (input : Array Char) (dir : Direction) (expected : Expected)

private def classRow (s : String) : Option Record := do
  if s.startsWith "@Levels:" then return .setLevels (← levels (s.drop 8).toString)
  if s.startsWith "@Reorder:" then return .setOrder (← order (s.drop 9).toString)
  let [cs,mask] := s.splitOn ";" | none
  -- All valid nonempty masks are single hexadecimal digits 1–7.
  let bits ← mask.trimAscii.toString.toNat?
  guard (1 ≤ bits && bits ≤ 7)
  let input ← (tokens cs).mapM Class.parse
  guard (!input.isEmpty)
  return .classes input.toArray bits

private def charRow (s : String) : Option Record := do
  let [cs,d,b,ls,indices] := s.splitOn ";" | none
  let dir ← match d.trimAscii.toString with
    | "0" => some Direction.ltr
    | "1" => some Direction.rtl
    | "2" => some Direction.auto
    | _ => none
  let base ← b.trimAscii.toString.toNat?
  guard (base ≤ 1)
  let input ← (tokens cs).mapM scalar
  guard (!input.isEmpty)
  return .characters input.toArray dir ⟨← levels ls,← order indices,some base⟩

private structure Coverage where
  rows : Nat := 0
  auto : Nat := 0
  ltr : Nat := 0
  rtl : Nat := 0
  deriving BEq, Repr

private structure State where
  count : Coverage := {}
  bad : Nat := 0
  current : Option Levels := none
  visual : Option (List Nat) := none

private def check (st : State) (path : String) (number : Nat) (dir : Direction)
    (expected : Expected) (r : Resolved) : IO State := do
  let line := r.line
  let actual := line.order
  let count := match dir with
    | .auto => {st.count with auto := st.count.auto+1}
    | .ltr => {st.count with ltr := st.count.ltr+1}
    | .rtl => {st.count with rtl := st.count.rtl+1}
  if expected.base.all (· == r.source.base.val) && expected.resolved == line.levels &&
      expected.visual == actual then return {st with count}
  if st.bad < 10 then
    IO.eprintln s!"  FAIL {path}:{number} {repr dir}"
    IO.eprintln s!"    expected base {repr expected.base}, levels {repr expected.resolved}, order {expected.visual}"
    IO.eprintln s!"    got base {r.source.base.val}, levels {repr line.levels}, order {actual}"
  return {st with count,bad := st.bad+1}

private def handle (parse : String → Option Record) (path : String) (st : State)
    (number : Nat) (bytes : ByteArray) : IO State := do
  let some line := String.fromUTF8? bytes | throw (.userError s!"{path}:{number} invalid UTF-8")
  let s := (line.takeWhile (· != '#')).trimAscii.toString
  if s.isEmpty then return st
  let some row := parse s | throw (.userError s!"{path}:{number} invalid record {s}")
  match row with
  | .setLevels ls => return {st with current := some ls, visual := none}
  | .setOrder xs => return {st with visual := some xs}
  | .characters cs dir expected =>
    check {st with count.rows := st.count.rows+1} path number dir expected (resolveChars cs dir)
  | .classes cs mask =>
    let some ls := st.current | throw (.userError s!"{path}:{number} missing levels")
    let some xs := st.visual | throw (.userError s!"{path}:{number} missing order")
    let mut next := {st with count.rows := st.count.rows+1}
    for (bit,dir) in [(1,Direction.auto),(2,.ltr),(4,.rtl)] do
      if mask &&& bit != 0 then
        next ← check next path number dir ⟨ls,xs,none⟩ (resolveClasses cs dir)
    return next

-- Each nonempty read advances the byte budget. Bound even an unterminated
-- row before UTF-8 decoding. The longest pinned record occupies 1323 bytes.
private def stream (path : String) (size : Nat) (parse : String → Option Record) : IO State :=
  IO.FS.withFile path .read fun file => do
    let mut st : State := {}
    let mut number := 1
    let mut total := 0
    let mut line := ByteArray.empty
    for _ in [:size+1] do
      let chunk ← file.read 65536
      if chunk.isEmpty then break
      total := total + chunk.size
      if total > size then throw (.userError s!"{path} exceeds pinned file size")
      for byte in chunk do
        if byte == 10 then
          st ← handle parse path st number line
          number := number + 1
          line := ByteArray.empty
        else
          if line.size ≥ 2048 then throw (.userError s!"{path}:{number} oversized line")
          line := line.push byte
    if total != size then throw (.userError s!"{path} incomplete pinned file")
    -- BidiTest ends in a comment without a final LF.
    if !line.isEmpty then st ← handle parse path st number line
    return st

private def runFile (name : String) (size : Nat) (parse : String → Option Record)
    (expected : Coverage) : IO Nat := do
  let path := s!"assets/unicode/{name}.txt"
  try
    let st ← stream path size parse
    let c := st.count
    let total := c.auto+c.ltr+c.rtl
    IO.println s!"  Unicode 17.0.0 {name}: {c.rows} records, {total-st.bad}/{total} directions passed"
    let count ← expect s!"{path} coverage {repr c} expected {repr expected}" (c == expected)
    return st.bad+count
  catch err =>
    IO.eprintln s!"  FAIL {err}"
    return 1

/-- Every class record in every requested direction and every scalar record. -/
def suite : Suite where
  name := "unicode.bidiConformance"
  run := do
    let a ← runFile "BidiTest" 7959988 classRow ⟨490846,256747,256747,256747⟩
    let b ← runFile "BidiCharacterTest" 6880771 charRow ⟨91707,28,45849,45830⟩
    return a+b

end Tests.Unicode.BidiConformance

import LeanGtk.Text.Break
import Tests.Kit.Suite

/-! # Full Unicode 17 line-break conformance (Plan.md §4.4 T-4, §9)

Compare all scalar positions before the additional grapheme constraint.
Every non-comment record is mandatory. No classes or samples are excluded.
-/

namespace Tests.Unicode.LineBreakConformance
open LeanGtk.Unicode.LineBreak

private def scalar (token : String) : Option Char := do
  if token.isEmpty || token.length > 6 then return ← none
  let mut value := 0
  for c in token.toList do
    let digit ← if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
      else none
    value := 16 * value + digit
  if value.isValidChar then return Char.ofNat value
  none

private def parse (line : String) : Option (String × Array Bool) := do
  let mut text := ""
  let mut flags := #[]
  let mut marker := true
  for token in line.splitOn " " do
    if token.isEmpty then continue
    if marker then
      if token != "×" && token != "÷" then return ← none
      flags := flags.push (token == "÷")
    else text := text.push (← scalar token)
    marker := !marker
  guard (!marker && !text.isEmpty && flags[0]? == some false && flags.back? == some true)
  return (text,flags)

-- Independently project the fixture markers onto extended-grapheme ends.
-- Compare the actual first-pass segments with those offsets, including
-- a final segment end. Scalar opportunities inside a cluster are checked
-- by the raw comparison and must stay unused in paragraph layout.
private def projected (text : String) (expected : Array Bool) : Bool := Id.run do
  let mut wanted := #[]
  let mut i := 0
  let gs := LeanGtk.Grapheme.clusters text
  for g in gs do
    i := i + g.length
    if expected[i]? == some true then wanted := wanted.push i
  let cs := LeanGtk.LineBreak.measureText (fun _ => 1) text
  let segments := LeanGtk.LineBreak.segments cs
  let mut actual := #[]
  let mut j := 0
  for seg in segments do
    for c in seg do j := j+c.text.length
    actual := actual.push j
  return actual == wanted && segments.flatten == cs

private def run : IO Nat := do
  let path := "assets/unicode/LineBreakTest.txt"
  let data ← IO.FS.readFile path
  let mut total := 0
  let mut bad := 0
  let mut number := 0
  for line in data.splitOn "\n" do
    number := number + 1
    let body := (line.takeWhile (· != '#')).trimAscii.toString
    if body.isEmpty then continue
    total := total + 1
    let some (text,expected) := parse body | do
      IO.eprintln s!"  FAIL {path}:{number}: malformed record {body}"
      bad := bad + 1
      continue
    let got := boundaries text
    if got != expected then
      IO.eprintln s!"  FAIL {path}:{number}: {body}, got {got}"
      bad := bad + 1
    else if !projected text expected then
      IO.eprintln s!"  FAIL {path}:{number}: cluster projection {body}"
      bad := bad + 1
  IO.println s!"  Unicode 17.0.0 LineBreakTest: {total - bad}/{total} passed"
  let z := String.ofList (List.replicate 50000 ' ')
  let flags := boundaries ("(" ++ z ++ "a")
  bad := bad + (← expect "unbounded intervening spaces after OP" (flags.size == 50003 &&
    flags[50001]? == some false && flags.back? == some true))
  return bad + (← expect "all 19338 Unicode 17.0.0 records present" (total == 19338))

/-- Test all default UAX #14 rules against the pinned official data. -/
def suite : Suite := ⟨"Unicode.LineBreakConformance",run⟩

end Tests.Unicode.LineBreakConformance

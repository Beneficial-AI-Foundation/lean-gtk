import LeanGtk.Text.Unicode.Grapheme
import Tests.Kit.Suite

/-!
# Extended grapheme conformance (Plan.md §4.4 T-2, §9)

Compare clusters directly to all Unicode 17.0.0 GraphemeBreakTest.txt records. An
unexpected marker, invalid scalar, missing record or unreadable file fails the suite.
-/

namespace Tests.Unicode.GraphemeConformance

open LeanGtk.Grapheme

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

private def parse (line : String) : Option (Array String) := do
  let tokens := (line.splitOn " ").filter (!·.isEmpty)
  let "÷" :: rest := tokens | none
  let mut result := #[]
  let mut current := ""
  let mut needScalar := true
  for token in rest do
    if needScalar then
      current := current.push (← scalar token)
    else if token == "÷" then
      result := result.push current
      current := ""
    else if token != "×" then
      return ← none
    needScalar := !needScalar
  if !needScalar || !current.isEmpty || result.isEmpty then return ← none
  return result

private def run : IO Nat := do
  let path := "assets/unicode/GraphemeBreakTest.txt"
  let data ← IO.FS.readFile path
  let mut total := 0
  let mut bad := 0
  let mut number := 0
  for line in data.splitOn "\n" do
    number := number + 1
    let body := (line.takeWhile (· != '#')).trimAscii.toString
    if body.isEmpty then continue
    total := total + 1
    let some expected := parse body | do
      IO.eprintln s!"  FAIL {path}:{number}: malformed record {body}"
      bad := bad + 1
      continue
    let got := clusters (String.join expected.toList)
    if got != expected then
      IO.eprintln s!"  FAIL {path}:{number}: {body}, got cluster lengths {got.map String.length}"
      bad := bad + 1
  IO.println s!"  Unicode 17.0.0 GraphemeBreakTest: {total - bad}/{total} passed"
  bad := bad + (← expect "all 766 Unicode 17.0.0 records present" (total == 766))
  bad := bad + (← expect "empty string" (clusters "" == #[]))
  bad := bad + (← expect "regional indicator parity" (clusters "🇦🇧🇨🇩🇪" == #["🇦🇧","🇨🇩","🇪"]))
  bad := bad + (← expect "emoji modifier before joiner"
    (clusters "X👩🏽‍💻Y" == #["X","👩🏽‍💻","Y"]))
  return bad

/-- Full pinned UAX #29 extended grapheme test plus selected context cases. -/
def suite : Suite := ⟨"Unicode.GraphemeConformance", run⟩

end Tests.Unicode.GraphemeConformance

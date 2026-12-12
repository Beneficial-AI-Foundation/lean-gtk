/-!
# Golden files

Byte-for-byte comparison of test output against committed files under `Tests/golden/`
(Plan.md §9, task 0.5).

* Normal mode: a matching file passes; a differing file fails and reports the first differing
  byte offset and both lengths.
* **A missing golden file fails** in normal mode, so a golden that was never committed cannot
  pass silently. The message says how to create it.
* Update mode (`LGTK_GOLDEN_UPDATE=1`): a missing or differing file is (re)written and the
  check passes with a notice. Never regenerate to hide a difference you cannot explain.

Paths are relative to the working directory of the test runner (the repository root).
-/

namespace Tests.Kit

/-- Directory holding the golden files, relative to the repository root. -/
def goldenRoot : System.FilePath := "Tests" / "golden"

/-- Scans `a` and `b` from offset `i` for the first difference (helper of `firstDiff`). -/
def firstDiffFrom (a b : ByteArray) (i : Nat) : Option Nat :=
  if h : i < min a.size b.size then
    if a[i]'(Nat.lt_min.mp h).1 == b[i]'(Nat.lt_min.mp h).2 then firstDiffFrom a b (i + 1)
    else some i
  else if a.size == b.size then none else some (min a.size b.size)
termination_by min a.size b.size - i

/-- The first offset where `a` and `b` differ, or `none` when they are equal. When one is a
prefix of the other, the offset is the shorter length. -/
def firstDiff (a b : ByteArray) : Option Nat := firstDiffFrom a b 0

/-- The result of comparing against one golden file. -/
inductive GoldenOutcome where
  /-- Contents equal the golden file. -/
  | same
  /-- No golden file and not in update mode. -/
  | missing
  /-- Contents differ: first differing offset, golden length, actual length. -/
  | differs (offset expectedSize actualSize : Nat)
  /-- Update mode wrote the file (it was missing or different). -/
  | written
  deriving Repr, BEq

/-- `true` when `LGTK_GOLDEN_UPDATE=1`. -/
def goldenUpdateMode : IO Bool := do
  return (← IO.getEnv "LGTK_GOLDEN_UPDATE") == some "1"

/-- Compares `actual` with the file `root / path` without printing; in update mode writes the
file (creating directories) when it is missing or different. -/
def goldenCheck (root path : System.FilePath) (actual : ByteArray) (update : Bool) :
    IO GoldenOutcome := do
  let file := root / path
  let write : IO GoldenOutcome := do
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeBinFile file actual
    return .written
  if !(← file.pathExists) then
    if update then write else return .missing
  else
    let expected ← IO.FS.readBinFile file
    match firstDiff expected actual with
    | none => return .same
    | some off => if update then write else return .differs off expected.size actual.size

/-- Checks `actual` against `Tests/golden/<path>`. Returns the number of failures (`0` or `1`)
and prints a line for each failure or update. -/
def golden (path : System.FilePath) (actual : ByteArray) : IO Nat := do
  let file := goldenRoot / path
  match (← goldenCheck goldenRoot path actual (← goldenUpdateMode)) with
  | .same => return 0
  | .written =>
    IO.eprintln s!"  golden updated: {file}"
    return 0
  | .missing =>
    IO.eprintln s!"  FAIL golden {file}: file missing (run with LGTK_GOLDEN_UPDATE=1 to create)"
    return 1
  | .differs off e a =>
    IO.eprintln s!"  FAIL golden {file}: first difference at byte {off} (golden {e} bytes, actual {a} bytes)"
    return 1

end Tests.Kit

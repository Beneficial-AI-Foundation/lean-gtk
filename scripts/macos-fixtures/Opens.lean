import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # Files opened with the app (Plan.md §3.4, §4.10 B-6, docs/requests-plan.md §5.9)

`scripts/macos-smoke.sh` puts this program into an app bundle that claims a file type and opens files with
it. The first argument names a file, to which the program adds a line for each thing that happens: `pid N`,
`file PATH` for each message, and `end REFUSED FRAMES` or `error REASON`. It ends when a file is opened whose
name starts with `last`, and by itself after 90 seconds, so that nothing stays behind.
-/
open LeanGtk

private def app : Program Nat String String Unit where
  init := (0,[])
  update path n := (n+1,.app path ::
    if (path.splitOn "/").getLast?.any (·.startsWith "last") then [.quit] else [])
  scene n := Window "LeanGtk opened files" (Text (toString n))

/-- Write down what comes, until the last file. -/
def main (args : List String) : IO UInt32 := do
  let log :: _ := args | throw (.userError "no file to write to")
  let say (line : String) := IO.FS.withFile log .append fun h => h.putStrLn line
  say s!"pid {← IO.Process.getPID}"
  try
    let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
    let cfg : Mac.Loop.Config String .default :=
      {backend := {fonts := .single face},size := ⟨240,112⟩,stopAfter := some 90000000000}
    let stats ← Driver.Mac.run app cfg (fun path => do say s!"file {path}"; return none)
      (services := {opened := some (·.path)})
    say s!"end {stats.refused} {stats.frames}"
    return stats.code
  catch e =>
    say s!"error {e}"
    return 1

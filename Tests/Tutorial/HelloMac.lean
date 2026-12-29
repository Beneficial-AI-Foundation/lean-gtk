-- doc: mac
import LeanGtk
import LeanGtk.Driver.Mac
open LeanGtk

def view (_ : Unit) : View (Update Unit) :=
  (Text "Hello from Lean" |>.font .title).padding 20

def main : IO UInt32 := do
  let fonts ← Driver.startupFonts none
  let stats ← Driver.Mac.run (App.simple () view "Notebook")
    {backend := {fonts}, size := ⟨420,480⟩} (services := {pasteboard := true})
  IO.Process.exit stats.code.toUInt8
-- doc: end

/-! # Tutorial, step 1 on macOS (`docs/tutorial.md`, Plan.md §3.4)

`scripts/check-tutorial.sh` builds it with `scripts/macos-lean.sh` on a Mac. As in `Hello.lean`,
`main` is at the root and no other module imports this one. -/

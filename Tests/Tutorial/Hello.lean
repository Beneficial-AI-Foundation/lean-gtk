-- doc: hello
import LeanGtk
open LeanGtk

def view (_ : Unit) : View (Update Unit) :=
  (Text "Hello from Lean" |>.font .title).padding 20

def main : IO UInt32 :=
  App.run (App.simple () view "Notebook") {size := ⟨420,480⟩}
-- doc: end

/-! # Tutorial, step 1: a window (`docs/tutorial.md`, Plan.md §5.2)

This is the `Main.lean` of a reader's project, so it defines `main` at the root and no other
module imports it. `lake build Tests` compiles it. -/

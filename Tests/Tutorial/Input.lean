import LeanGtk

/-! # Tutorial, step 2: state and input (`docs/tutorial.md`, Plan.md §5.2–§5.3) -/

namespace Tests.Tutorial.Input
open LeanGtk

-- doc: input
structure Model where
  draft : String := ""

/-- The number in the text field, if there is one that can be factored. -/
def Model.number? (m : Model) : Option Nat := do
  let n ← m.draft.trimAscii.toString.toNat?
  if n < 2 then none else some n

def view (m : Model) : View (Update Model) :=
  (VStack (alignment := .leading) (spacing := 12) do
    Text "Factor notebook" |>.font .title
    TextField "Number" (bind% m.draft)
    match m.number? with
    | some n => Text s!"{n} is {if n % 2 == 0 then "even" else "odd"}"
    | none => Text "Type a whole number from 2 up" |>.foreground .secondary
    Button "Clear" (fun m => {m with draft := ""}) |>.disabled m.draft.isEmpty)
  |>.padding 20

def program := App.simple ({} : Model) view "Notebook"
-- doc: end

end Tests.Tutorial.Input

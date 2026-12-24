import LeanGtk

/-! # Tutorial, step 3: messages and a list (`docs/tutorial.md`, Plan.md §5.3, §5.7) -/

namespace Tests.Tutorial.List
open LeanGtk

-- doc: list-model
structure Entry where
  id : Nat
  number : Nat

structure Model where
  draft : String := ""
  next : Nat := 0
  entries : List Entry := []

def Model.number? (m : Model) : Option Nat := do
  let n ← m.draft.trimAscii.toString.toNat?
  if n < 2 then none else some n

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
-- doc: end

-- doc: list-update
def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .edit text, m => ({m with draft := text}, [])
  | .add, m =>
    match m.number? with
    | none => (m, [])
    | some number =>
      ({draft := "", next := m.next + 1,
        entries := ⟨m.next, number⟩ :: m.entries}, [])
  | .remove id, m => ({m with entries := m.entries.filter (·.id != id)}, [])
-- doc: end

-- doc: list-view
def row (e : Entry) : View Msg :=
  HStack (spacing := 12) do
    Text (toString e.number) |>.monospacedDigits
    View.Spacer
    IconButton .trash s!"Remove {e.number}" (.remove e.id)

def view (m : Model) : View Msg :=
  (VStack (alignment := .leading) (spacing := 12) do
    Text "Factor notebook" |>.font .title
    TextField "Number" ⟨m.draft, .edit⟩
    Button "Add" Msg.add |>.disabled m.number?.isNone
    ScrollView do
      ForEach m.entries (·.id) row)
  |>.padding 20

def program : Program Model Msg Empty Unit where
  init := ({}, [])
  update := update
  scene m := Window "Notebook" (view m)
-- doc: end

end Tests.Tutorial.List

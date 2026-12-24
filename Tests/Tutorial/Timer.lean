import LeanGtk
import Tests.Tutorial.Task

/-! # Tutorial, step 5: a timer (`docs/tutorial.md`, Plan.md §5.7) -/

namespace Tests.Tutorial.Timer
open LeanGtk
open Tests.Tutorial.Task (factors)

-- doc: timer-model
structure Entry where
  id : Nat
  number : Nat
  /-- `none` while the task runs. -/
  factors : Option (List Nat) := none
  /-- Seconds spent waiting for the task. -/
  waited : Nat := 0

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
  | factored (id : Nat) (factors : List Nat)
  | tick
-- doc: end

structure Model where
  draft : String := ""
  next : Nat := 0
  entries : List Entry := []

def Model.number? (m : Model) : Option Nat := do
  let n ← m.draft.trimAscii.toString.toNat?
  if n < 2 then none else some n

def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .edit text, m => ({m with draft := text}, [])
  | .add, m =>
    match m.number? with
    | none => (m, [])
    | some number =>
      let id := m.next
      ({draft := "", next := id + 1, entries := {id, number} :: m.entries},
        [.task ⟨fun _ => .factored id (factors number)⟩])
  | .remove id, m => ({m with entries := m.entries.filter (·.id != id)}, [])
  | .factored id factors, m =>
    let entries := m.entries.map fun e =>
      if e.id == id then {e with factors := some factors} else e
    ({m with entries}, [])
-- doc: timer-update
  | .tick, m =>
    let entries := m.entries.map fun e =>
      if e.factors.isNone then {e with waited := e.waited + 1} else e
    ({m with entries}, [])
-- doc: end

-- doc: timer-second
/-- Durations are nanoseconds. -/
def second : Duration := 1000000000
-- doc: end

-- doc: timer-result
def Entry.result (e : Entry) : String :=
  match e.factors with
  | none => s!"working, {e.waited} s"
  | some [_] => "prime"
  | some fs => " × ".intercalate (fs.map toString)
-- doc: end

def row (e : Entry) : View Msg :=
  HStack (spacing := 12) do
    Text (toString e.number) |>.monospacedDigits
    View.Spacer
    Text e.result |>.foreground .secondary
    IconButton .trash s!"Remove {e.number}" (.remove e.id)

def view (m : Model) : View Msg :=
  (VStack (alignment := .leading) (spacing := 12) do
    Text "Factor notebook" |>.font .title
    TextField "Number" ⟨m.draft, .edit⟩
    Button "Add" Msg.add |>.disabled m.number?.isNone
    ScrollView do
      ForEach m.entries (·.id) row)
  |>.padding 20

-- doc: timer-program
def program : Program Model Msg Empty Unit where
  init := ({}, [])
  update := update
  scene m := Window "Notebook" (view m)
  subscriptions m :=
    if m.entries.any (·.factors.isNone) then [.every second .tick] else []
-- doc: end

end Tests.Tutorial.Timer

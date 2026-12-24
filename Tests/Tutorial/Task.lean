import LeanGtk

/-! # Tutorial, step 4: work in the background (`docs/tutorial.md`, Plan.md §5.7) -/

namespace Tests.Tutorial.Task
open LeanGtk

-- doc: factors
/-- The prime factors of `n` that are at least `d`, smallest first. -/
def factorsFrom (n d : Nat) (h : 2 ≤ d) : List Nat :=
  if small : n < d * d then [n]
  else if n % d = 0 then d :: factorsFrom (n / d) d h
  else factorsFrom n (d + 1) (by omega)
termination_by (n, n - d)
decreasing_by
  all_goals
    have : 2 * d ≤ d * d := Nat.mul_le_mul_right d h
  · exact Prod.Lex.left _ _ (Nat.div_lt_self (by omega) h)
  · exact Prod.Lex.right _ (by omega)

def factors (n : Nat) : List Nat := factorsFrom n 2 (Nat.le_refl 2)

/-- The factors as a product: `[2,2,3]` is "2^2 × 3". -/
def product (fs : List Nat) : String :=
  " × ".intercalate (fs.eraseDups.map fun p =>
    if fs.count p = 1 then s!"{p}" else s!"{p}^{fs.count p}")
-- doc: end

-- doc: task-model
structure Entry where
  id : Nat
  number : Nat
  /-- `none` while the task runs. -/
  factors : Option (List Nat) := none

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
  | factored (id : Nat) (factors : List Nat)
-- doc: end

structure Model where
  draft : String := ""
  next : Nat := 0
  entries : List Entry := []

def Model.number? (m : Model) : Option Nat := do
  let n ← m.draft.trimAscii.toString.toNat?
  if n < 2 then none else some n

-- doc: task-update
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
-- doc: end

-- doc: task-row
def Entry.result (e : Entry) : String :=
  match e.factors with
  | none => "working"
  | some [_] => "prime"
  | some fs => product fs

def row (e : Entry) : View Msg :=
  HStack (spacing := 12) do
    Text (toString e.number) |>.monospacedDigits
    View.Spacer
    Text e.result |>.foreground .secondary
    IconButton .trash s!"Remove {e.number}" (.remove e.id)
-- doc: end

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

end Tests.Tutorial.Task

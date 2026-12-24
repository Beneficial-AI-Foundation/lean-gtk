import LeanGtk

/-! # Tutorial, step 6: the finished notebook (`docs/tutorial.md`, Plan.md §5.2–§5.7)

`scripts/check-tutorial.sh` also builds this file inside a project of its own. -/

namespace Tests.Tutorial.Notebook
open LeanGtk

/-! ## Arithmetic -/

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

/-! ## Model -/

structure Entry where
  id : Nat
  number : Nat
  /-- `none` while the task runs. -/
  factors : Option (List Nat) := none
  /-- Seconds spent waiting for the task. -/
  waited : Nat := 0

-- doc: style-model
structure Model where
  draft : String := ""
  next : Nat := 0
  entries : List Entry := []
  dark : Bool := false

inductive Msg where
  | edit (text : String)
  | add
  | remove (id : Nat)
  | factored (id : Nat) (factors : List Nat)
  | tick
  | dark (on : Bool)
-- doc: end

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
      ({m with draft := "", next := id + 1, entries := {id, number} :: m.entries},
        [.task ⟨fun _ => .factored id (factors number)⟩])
  | .remove id, m => ({m with entries := m.entries.filter (·.id != id)}, [])
  | .factored id factors, m =>
    let entries := m.entries.map fun e =>
      if e.id == id then {e with factors := some factors} else e
    ({m with entries}, [])
  | .tick, m =>
    let entries := m.entries.map fun e =>
      if e.factors.isNone then {e with waited := e.waited + 1} else e
    ({m with entries}, [])
-- doc: style-update
  | .dark on, m => ({m with dark := on}, [])
-- doc: end

/-- Durations are nanoseconds. -/
def second : Duration := 1000000000

/-! ## View -/

def Entry.result (e : Entry) : String :=
  match e.factors with
  | none => s!"working, {e.waited} s"
  | some [_] => "prime"
  | some fs => " × ".intercalate (fs.map toString)

-- doc: style-row
def row (e : Entry) : View Msg :=
  (HStack (spacing := 12) do
    Text (toString e.number) |>.font .headline |>.monospacedDigits
    View.Spacer
    Text e.result |>.foreground (if e.factors matches some [_] then .positive else .secondary)
    IconButton .trash s!"Remove {e.number}" (.remove e.id) |>.buttonStyle .plain)
  |>.insets {leading := 14, trailing := 6, top := 6, bottom := 6}
  |>.background .surface
  |>.transition .opacity
-- doc: end

-- doc: style-view
def view (m : Model) : View Msg :=
  (VStack (alignment := .leading) (spacing := 14) do
    HStack do
      Text "Factor notebook" |>.font .title
      View.Spacer
      Toggle "Dark" ⟨m.dark, .dark⟩
    HStack (spacing := 10) do
      TextField.singleLine "Number" ⟨m.draft, .edit⟩
      Button.prominent "Add" Msg.add |>.disabled m.number?.isNone
    if m.entries.isEmpty then
      Text "Type a whole number from 2 up." |>.foreground .secondary
    ScrollView do
      (VStack (spacing := 8) do ForEach m.entries (·.id) row)
        |>.animation .easeOut (value := m.entries.length))
  |>.padding 20
  |>.background .canvas
  |>.theme (if m.dark then .dark else .light)
-- doc: end

def program : Program Model Msg Empty Unit where
  init := ({}, [])
  update := update
  scene m := Window "Notebook" (view m)
  subscriptions m :=
    if m.entries.any (·.factors.isNone) then [.every second .tick] else []

end Tests.Tutorial.Notebook

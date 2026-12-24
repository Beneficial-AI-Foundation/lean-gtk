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

/-- The factors as a product: `[2,2,3]` is "2^2 × 3". -/
def product (fs : List Nat) : String :=
  " × ".intercalate (fs.eraseDups.map fun p =>
    if fs.count p = 1 then s!"{p}" else s!"{p}^{fs.count p}")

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
  | some fs => product fs

-- doc: style-grid
/-- One row: the first child takes the free width, the second is as wide as it needs. -/
def fill : Grid where
  columns := #[.fraction 1, .auto]
  rows := #[.auto]
  cells := #[{column := 0, row := 0}, {column := 1, row := 0}]
  columnGap := 10
  valid := by decide
  apart := by decide
-- doc: end

-- doc: style-row
def row (e : Entry) : View Msg :=
  (HStack (spacing := 12) do
    Text (toString e.number) |>.monospacedDigits
    View.Spacer
    Text e.result |>.foreground (if e.factors matches some [_] then .positive else .secondary)
    IconButton .trash s!"Remove {e.number}" (.remove e.id) |>.buttonStyle .plain)
  |>.insets {leading := 14, trailing := 6, top := 6, bottom := 6}
  |>.background .surface
  |>.insets {bottom := 8}
  |>.transition .opacity
-- doc: end

-- doc: style-view
def view (m : Model) : View Msg :=
  (VStack (alignment := .leading) (spacing := 14) do
    View.Grid (grid := some fill) do
      Text "Factor notebook" |>.font .title
      Toggle "Dark" ⟨m.dark, .dark⟩ |>.frame
    View.Grid (grid := some fill) do
      TextField.singleLine "Number" ⟨m.draft, .edit⟩
      Button.prominent "Add" Msg.add |>.disabled m.number?.isNone
    if m.entries.isEmpty then
      Text "Type a whole number from 2 up." |>.foreground .secondary
    ScrollView do
      ForEach m.entries (·.id) row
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

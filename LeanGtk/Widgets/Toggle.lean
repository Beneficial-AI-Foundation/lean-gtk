import LeanGtk.Widgets.Button

/-! # Boolean and exclusive choices (Plan.md §4.9 X-2, X-4, X-8, §5.5)

One button owns each complete title and its state indicator. The spoken
title excludes the indicator. A state change is an ordinary binding edit,
so only a new model snapshot can change the announced or displayed state.
-/

namespace LeanGtk

variable {μ α : Type}

private def choice (role : A11y.Role) (title mark : String) (active : Bool)
    (action : μ) (adjust : Option (Adjustment → Option μ) := none) : Node μ :=
  { kind := .button
    props := { label := mark ++ "  " ++ Button.title title
               accessibilityLabel := some (Button.title title), accessibilityRole := some role
               checked := some active, buttonStyle := some (if active then .prominent else .standard) }
    handlers := { onTap := some action, onAdjust := adjust } }

/-- Switch with an explicit state word so colour is never the only cue. -/
def Toggle (title : String) (isOn : Binding Bool μ) : View μ :=
  .emit (choice .switch title (if isOn.get then "On" else "Off") isOn.get (isOn.set (!isOn.get)))

/-- Checkbox with a text mark that scales with the label, including when
the selected font has no ballot-box glyphs. -/
def Checkbox (title : String) (isChecked : Binding Bool μ) : View μ :=
  .emit (choice .checkBox title (if isChecked.get then "[x]" else "[ ]")
    isChecked.get (isChecked.set (!isChecked.get)))

/-- The exposed switch state and action use the same binding snapshot. -/
theorem Toggle.snapshot (title : String) (b : Binding Bool μ) :
    let n := (Toggle title b).one
    n.props.checked = some b.get ∧ n.handlers.onTap = some (b.set (!b.get)) ∧
      n.props.accessibilityLabel = some (Button.title title) := by
  simp [Toggle,choice]

/-- A checkbox passes the complement of the displayed value to its setter. -/
theorem Checkbox.snapshot (title : String) (b : Binding Bool μ) :
    let n := (Checkbox title b).one
    n.props.checked = some b.get ∧ n.handlers.onTap = some (b.set (!b.get)) ∧
      n.props.accessibilityRole = some .checkBox := by
  simp [Checkbox,choice]

namespace RadioGroup

private def move (options : Array (α × String)) (current : Option Nat)
    (set : α → μ) (a : Adjustment) : Option μ := do
  let i ← match a with
    | .minimum => some 0
    | .maximum => some (options.size - 1)
    | .increment => some (current.map (· + 1) |>.getD 0)
    | .decrement => some (current.getD options.size - 1)
    | _ => none
  guard (current != some i)
  let (value,_) ← options[i]?
  return set value

/-- Use the first matching option. Duplicate values cannot light a second
indicator, and an absent selection leaves all indicators clear. -/
def selected [DecidableEq α] (options : Array (α × String)) (value : α) : Option Nat :=
  options.findIdx? fun item => decide (item.1 = value)

end RadioGroup

/-- A titled set of mutually exclusive choices. Tab focuses individual
buttons. Enter or Space selects the focused item. Arrows move the selection,
and Home and End jump to the first and last values. Use distinct values
for distinct choices. Supply a stable key when the list can be reordered. -/
def RadioGroup [DecidableEq α] (title : String) (selection : Binding α μ)
    (options : Array (α × String)) (key : Option (α → Value) := none) : View μ :=
  let current := RadioGroup.selected options selection.get
  let adjust := RadioGroup.move options current selection.set
  let buttons := options.mapIdx fun i item =>
    let active := current == some i
    let node := choice .radioButton item.2 (if active then "(o)" else "( )")
      active (selection.set item.1) (some adjust)
    {node with key := key.map (· item.1)}
  let name := if title.trimAscii.isEmpty then "Options" else title
  .emit {kind := .vstack, props := {spacing := 6, accessibilityLabel := some name
                                    alignment := {horizontal := .leading}}
         children := #[((Text name).font .headline).one] ++ buttons}

end LeanGtk

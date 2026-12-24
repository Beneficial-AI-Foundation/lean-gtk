import LeanGtk.Widgets.Button

/-! # Inline and segmented pickers (Plan.md §4.9 X-2, X-4, §5.5)

A picker is a named group of ordinary focusable choices. Selection is a
binding, never local state. Every frame derives its underline, checked
state, group value and keyboard adjustments from the same snapshot.
-/

namespace LeanGtk

/-- A vertical list or a contiguous horizontal row in the current layout direction. -/
inductive PickerStyle where
  /-- One choice per line, 4 logical pixels apart. -/
  | inline
  /-- All choices in one row, without gaps. -/
  | segmented
  deriving DecidableEq, Repr, Inhabited

variable {α μ : Type} [DecidableEq α]

namespace Picker

/-- The first matching choice owns selection. An absent value selects nothing. -/
def selected (options : Array (α × String)) (value : α) : Option Nat :=
  options.findIdx? (fun item => decide (item.1 = value))

/-- The indicator corresponds to the bound value, before any later equal options. -/
theorem selected_iff (options : Array (α × String)) (value : α) (i : Nat) :
    selected options value = some i ↔
      ∃ h : i < options.size, options[i].1 = value ∧
        ∀ j (hj : j < i), (options[j]'(Nat.lt_trans hj h)).1 ≠ value := by
  simp [selected,Array.findIdx?_eq_some_iff_getElem]

private def name (s fallback : String) : String :=
  if s.trimAscii.isEmpty then fallback else s

-- Keep a non-color cue even while a segment is hovered, pressed or focused.
private def underline (frame : IRect) (scale : Scale) (ink : Rgba) : DisplayList :=
  let y := frame.y1 - max 1 (scale.edge 4)
  let h := max 1 (scale.edge 2)
  let pad := max 1 (scale.edge 6)
  if frame.width ≤ 2*pad || y-h < frame.y0 then .container [] else
    .roundedRect ⟨.ofPx (frame.x0 + pad),.ofPx (y-h),.ofPx (frame.x1 - pad),.ofPx y⟩
      (.ofPx (h/2)) (.solid ink)

private def adjust (options : Array (α × String)) (b : Binding α μ)
    (current : Option Nat) (a : Adjustment) : Option μ := do
  let i ← match a with
    | .minimum => some 0
    | .maximum => some (options.size - 1)
    | .increment => some ((current.map (· + 1)).getD 0)
    | .decrement => some (current.getD options.size - 1)
    | _ => none
  let item ← options[i]?
  guard (item.1 ≠ b.get)
  return b.set item.1

private def styleFor (style : PickerStyle) (active : Bool) : ButtonStyle :=
  if active then .prominent else if style == .inline then .plain else .standard

/-- One target per item. The label is the spoken name, independent of the
selected underline. Keys are supplied by value for reorderable collections. -/
def choices (b : Binding α μ) (options : Array (α × String)) (style : PickerStyle)
    (key : Option (α → Value)) : Array (Node μ) :=
  let current := selected options b.get
  let change := adjust options b current
  options.mapIdx fun i item =>
    let active := current == some i
    let label := name item.2 "Option"
    { kind := .button, key := key.map (· item.1)
      props := {label, accessibilityRole := some .radioButton, checked := some active
                buttonStyle := some (styleFor style active)
                draw := if active then some underline else none}
      handlers := {onTap := some (b.set item.1), onAdjust := some change} }

/-- The event handler and selection flag refer to the same array item. -/
theorem choice_at (b : Binding α μ) (options : Array (α × String)) (style : PickerStyle)
    (key : Option (α → Value)) (i : Nat) (hi : i < options.size) :
    let n := (choices b options style key)[i]'(by simpa [choices] using hi)
    n.handlers.onTap = some (b.set options[i].1) ∧
      (n.props.checked = some true ↔ selected options b.get = some i) ∧
      n.props.draw.isSome = (selected options b.get == some i) := by
  simp [choices,Array.getElem_mapIdx]
  split <;> simp_all

/-- Duplicate values cannot display two checks, even if labels differ. -/
theorem exclusive (b : Binding α μ) (options : Array (α × String)) (style : PickerStyle)
    (key : Option (α → Value)) (i j : Nat)
    (hi : i < (choices b options style key).size)
    (hj : j < (choices b options style key).size)
    (a : (choices b options style key)[i].props.checked = some true)
    (c : (choices b options style key)[j].props.checked = some true) : i = j := by
  have ai := (choice_at b options style key i (by simpa [choices] using hi)).2.1.mp a
  have cj := (choice_at b options style key j (by simpa [choices] using hj)).2.1.mp c
  exact Option.some.inj (ai.symm.trans cj)

end Picker

/-- Select a value. Tab reaches each option, Enter and Space activate it,
arrows adjust the selection, and Home and End choose the endpoints. Supply
distinct values and optional stable keys for reorderable choices. -/
def Picker (title : String) (selection : Binding α μ) (options : Array (α × String))
    (style : PickerStyle := .inline) (key : Option (α → Value) := none) : View μ :=
  let label := Picker.name title "Picker"
  let value := (Picker.selected options selection.get).bind fun i =>
    options[i]?.map fun item => Picker.name item.2 "Option"
  let group : Node μ :=
    { kind := if style == .inline then .vstack else .hstack
      props := { spacing := if style == .inline then 4 else 0
                 alignment := {horizontal := .leading} }
      children := Picker.choices selection options style key }
  .emit {kind := .vstack
         props := {spacing := 6, alignment := {horizontal := .leading}
                   accessibilityLabel := some label, accessibilityValue := value}
         children := #[((Text label).font .headline).one,group]}

end LeanGtk

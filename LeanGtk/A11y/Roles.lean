import LeanGtk.Tree.Retained
import LeanGtk.Text.Unicode.Grapheme

/-! # Accessibility roles, names and values (Plan.md §4.9 X-1–X-4, X-6)

Keep the role type in the node schema, alongside the optional override.
Expose semantics directly from current retained properties. An editable
value never substitutes for the field's accessible label.
-/

namespace LeanGtk.A11y

variable {μ : Type}

/-- Roles for which public controls must supply a usable name. -/
def Role.interactive : Role → Bool
  | .button | .link | .textField | .secureField | .checkBox | .radioButton
  | .switch | .slider | .scrollView | .disclosure | .tab | .menuItem | .comboBox
  | .spinButton => true
  | _ => false

/-- Resolve explicit widget semantics first, then primitive kind and handlers. -/
def roleOf (r : Retained μ) : Role :=
  -- Adding a tap to a decorative icon or image makes it a control.
  if r.props.accessibilityRole == some .image && r.handlers.onTap.isSome then .button
  else r.props.accessibilityRole.getD <| match r.kind with
    | .textField => .textField
    | .button => .button
    | .scrollView => .scrollView
    | _ =>
      if r.handlers.onChange.isSome then .textField
      else if r.handlers.onTap.isSome then .button
      else match r.kind with
        | .image => .image
        | .text => .staticText
        | .forEach => .list
        | _ => .group

/-- Require something beyond whitespace, controls and common invisible
formatting characters. This is a naming minimum, not a test of glyph coverage. -/
def nonblank (text : String) : Bool :=
  text.toList.any fun c =>
    let n := c.toNat
    n > 32 && !(127 ≤ n && n ≤ 160) && n != 173 && n != 5760 &&
      !(8192 ≤ n && n ≤ 8207) && !(8232 ≤ n && n ≤ 8239) &&
      !(8287 ≤ n && n ≤ 8303) && n != 12288 && n != 65279

private def fallback : Role → String
  | .button => "Button"
  | .link => "Link"
  | .textField => "Text field"
  | .secureField => "Password"
  | .checkBox => "Checkbox"
  | .radioButton => "Option"
  | .switch => "Switch"
  | .slider => "Slider"
  | .scrollView => "Scroll area"
  | .disclosure => "Disclosure"
  | .tab => "Tab"
  | .menuItem => "Menu item"
  | .comboBox => "Selection"
  | .spinButton => "Value"
  | _ => "Control"

/-- Preserve explicit labels and visible captions, in that order. A blank
override cannot erase the name of an interactive role. Never use editable
contents for the label of a field, including a password. -/
def nameOf (r : Retained μ) : String :=
  let role := roleOf r
  let caption := if r.kind == .text && role != .secureField && role != .textField
    then r.props.text else r.props.label
  let label := r.props.accessibilityLabel.getD caption
  if role.interactive && !nonblank label then
    if nonblank caption then caption else fallback role
  else label

/-- Every interactive retained node has a usable name, even with an empty
custom override or an image without a visible caption. -/
theorem name_nonblank (r : Retained μ) (active : (roleOf r).interactive) :
    nonblank (nameOf r) := by
  have ok (role : Role) : nonblank (fallback role) := by cases role <;> decide
  simp only [nameOf,active,Bool.true_and]
  split <;> split <;> rename_i h
  all_goals first | (split <;> first | assumption | exact ok _) | simpa using h

/-- Present one bullet per grapheme, never the raw secret or a value override. -/
def masked (text : String) : String :=
  String.ofList (List.replicate (Grapheme.clusters text).size '•')

/-- The current field contents, explicit widget value, or static text. -/
def valueOf (r : Retained μ) : Option String :=
  match roleOf r with
  | .secureField => some (masked r.props.text)
  | .textField | .staticText | .heading =>
    some (r.props.accessibilityValue.getD r.props.text)
  | _ => r.props.accessibilityValue

/-- Equal grapheme counts give identical secure values, even with different
explicit accessibility value overrides. -/
theorem secure_value (a b : Retained μ) (ha : roleOf a = .secureField)
    (hb : roleOf b = .secureField)
    (h : (Grapheme.clusters a.props.text).size = (Grapheme.clusters b.props.text).size) :
    valueOf a = valueOf b := by
  simp [valueOf,ha,hb,masked,h]

/-- Kinds of operation advertised to a platform bridge. -/
inductive ActionKind where
  | activate | setValue | focus | increment | decrement
  | minimum | maximum | pageUp | pageDown | point | wheel
  deriving DecidableEq, Repr

/-- Policy shared with the host's focus and secure control classifiers.
The bridge must pass the same predicates the current window uses. -/
structure Policy (μ : Type) where
  focusable : Retained μ → Bool := fun r =>
    r.kind == .button || r.kind == .textField || r.kind == .scrollView ||
    r.handlers.onAdjust.isSome || r.handlers.onTap.isSome || r.handlers.onChange.isSome
  secure : NodeId → Bool := NodeId.secureDefault

end LeanGtk.A11y

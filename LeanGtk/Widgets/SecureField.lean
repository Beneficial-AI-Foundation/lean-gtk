import LeanGtk.A11y.Tree
import LeanGtk.Tree.Paint
import LeanGtk.Widgets.TextField

/-! # Single-line secure fields (Plan.md §4.9 X-6, §5.5)

Only the editor initializer can supply the original text. The public value,
measurement, glyph placement and debug description use the bullet mask.
The label is public, just like the accessible name of an ordinary field.
-/

namespace LeanGtk

variable {μ : Type} {lim : Limits}

/-- A plain field's editing semantics with one bullet per grapheme.
Store the unmasked value in the editor initializer, outside NodeProps.

It differs from a plain field where that would show the text: the program is told of every edit, also if the
text stays the same, the keys for words go to the ends, and the limits are `Limits.secretLength` and
`Limits.secretCharacterBytes` with the one error `Error.secretRefused` (`docs/login-observer.md`). -/
def SecureField (label : String) (text : Binding String μ) : View μ :=
  .emit {kind := .textField
         props := {label := if label.trimAscii.isEmpty then "Password" else label
                   text := A11y.masked text.get, accessibilityRole := some .secureField
                   pointer := some fun _ => some .text}
         handlers := {secretInput := some (fun _ => text.get)
                      onChange := some (fun s => text.set (Field.singleLine s))}}

namespace SecureField

/-- A diagnostic line includes the public name and masked accessibility value.
No handler, selection, history or composition appears in the dump. -/
def debug (r : Retained μ) : String :=
  s!"SecureField {A11y.nameOf r} {A11y.masked r.props.text}"

/-- Even the retained declaration's text is masked before shaping or validation. -/
theorem masked (label : String) (text : Binding String μ) :
    (SecureField label text).one.props.text = A11y.masked text.get := rfl

/-- The editor initializer still reads the original value for editing. -/
theorem initial (label : String) (text : Binding String μ) :
    (SecureField label text).one.handlers.secretInput.map (· ()) = some text.get := rfl

/-- Run the real measured layout and validated painter. Include the complete
default accessibility tree and the diagnostic dump in the public output. -/
def observe (r : Retained μ) (fonts : LayoutFonts lim) (env : Env) (c : Constraints)
    (origin : Point) (clip : Option Rect) (scale : Scale) (input : ControlInput) :
    Result (DisplayList × A11y.Tree × String) := do
  let measured ← r.toLayout fonts env
  let placed ← measured.place c origin clip
  let painted ← placed.root.paint scale input
  return (painted.displayList, A11y.derive placed.root input.focused, debug placed.root.source)

end SecureField
end LeanGtk

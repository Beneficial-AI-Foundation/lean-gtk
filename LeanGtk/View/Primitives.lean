import LeanGtk.View.Animation
import LeanGtk.View.Binding

/-! # Primitive declarative controls (Plan.md §5.2–§5.4) -/

namespace LeanGtk

variable {μ : Type}

/-- A label with inherited typography. -/
def Text (s : String) : View μ :=
  .emit { kind := .text, props := { text := s } }

/-- A labelled button sending its message on activation. -/
def Button {α : Type} [TapAction α μ] (label : String) (action : α) : View μ :=
  .emit (Node.withTap { kind := .button, props := { label } } action)

/-- A field showing the current bound value. Its handler emits edits for later dispatch. -/
def TextField (label : String) (text : Binding String μ) : View μ :=
  .emit { kind := .textField, props := { label, text := text.get, pointer := some fun _ => some .text },
          handlers := { onChange := some text.set } }

/-- A decoded image and optional accessibility label. -/
def View.Image (image : LeanGtk.Image) (label : Option String := none) : View μ :=
  .emit { kind := .image, props := { image := some image, accessibilityLabel := label } }

/-- A blank flexible child with a minimum size and a weight for surplus space. -/
def View.Spacer (minimum : Size := ⟨0,0⟩) (weight : Nat := 1) : View μ :=
  .emit { kind := .spacer, props := { minimum, flex := weight } }

export View (Image Spacer)

end LeanGtk

import LeanGtk.App.Route
import LeanGtk.Widgets.Fast.Editor

/-! # Prepared editor control equivalence (Plan.md §4.4 T-3, T-6, §4.12 P-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3. For every hit target, the routing lookup yields the original layout and
its reference reflow function or declines under the original handler and
limits checks. -/
def prepared_control_route : Prop :=
  ∀ {μ : Type} {lim : Limits} (t : HitTarget μ lim),
    Route.editorBinding t = (do
      guard t.handlers.onChange.isSome
      let control ← t.node.source.props.editor
      control.layout lim).map EditorBinding.ofLayout

/-- PRIMARY SPEC
P-3. Prepared painting preserves the exact display list, including preedit,
selection, scroll, focus, bidi and error indicators. -/
def prepared_control_paint : Prop :=
  ∀ {lim : Limits} (e : IncrementalEditor.Prepared lim) (style : TextEditor.Style)
    (visual : Option EditorVisual) (focused : Bool) (size : Size) (frame : IRect)
    (s : Scale) (ink : Rgba) (bidi : Option Bidi.Direction),
    TextEditor.retainedPrepared e style visual focused size frame s ink bidi =
      TextEditor.retained e.layout style visual focused size frame s ink bidi

/-- PRIMARY SPEC
P-3. The prepared control is equal to the complete ordinary view with
the same layout, including the mounted editor, drawing and change handlers. -/
def prepared_control_view : Prop :=
  ∀ {μ : Type} {lim : Limits} (label : String) (e : IncrementalEditor.Prepared lim)
    (onChange : String → μ) (style : TextEditor.Style) (bidi : Option Bidi.Direction),
    TextEditor.editablePrepared label e onChange style bidi =
      TextEditor.editable label e.layout onChange style bidi

end LeanGtk.Spec

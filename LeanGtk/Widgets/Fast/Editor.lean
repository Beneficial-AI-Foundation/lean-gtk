import LeanGtk.Tree.Fast.Reflow
import LeanGtk.Widgets.TextEditor

/-!
# Prepared controlled editor (Plan.md §4.4 T-3, T-6, §4.12 P-3, §8.3 S5)

Pass the successful result of IncrementalEditor.ofString to editablePrepared.
Both event routing and retained painting then reuse the certified paragraph
at matching width. The ordinary editable constructor uses reference reflow.
-/

namespace LeanGtk.TextEditor
variable {lim : Limits}

/-- The same prepared selector serves every route and paint request. -/
def preparedBinding (e : IncrementalEditor.Prepared lim) : EditorBinding lim :=
  ⟨e.layout, fun v size => EditorVisual.reflowPrepared v e size,
    fun v size => EditorVisual.reflow_prepared_eq v e size⟩

/-- Paint with prepared committed geometry, preserving the original IME path. -/
def retainedPrepared (e : IncrementalEditor.Prepared lim) (style : Style)
    (visual : Option EditorVisual) (focused : Bool) (size : Size) (frame : IRect)
    (s : Scale) (ink : Rgba) (bidi : Option Bidi.Direction := none) : DisplayList :=
  retainedWith (preparedBinding e) style visual focused size frame s ink bidi

/-- Opt into prepared routing and painting for a controlled multiline editor. -/
def editablePrepared {μ : Type} (label : String) (e : IncrementalEditor.Prepared lim)
    (onChange : String → μ) (style : Style := {}) (bidi : Option Bidi.Direction := none) : View μ :=
  editableWith label (preparedBinding e) onChange style bidi

end LeanGtk.TextEditor

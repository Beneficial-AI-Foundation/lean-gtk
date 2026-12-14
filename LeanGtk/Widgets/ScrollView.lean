import LeanGtk.Widgets.Scrollbar
import LeanGtk.View.Builder

/-! # Named vertical scroll views and reveal requests (Plan.md §4.5 L-10, §5.5) -/

namespace LeanGtk.ScrollView

variable {μ : Type}

/-- A named variant of the primitive ScrollView. No wrapper node or synthetic
scrollbar child changes the identity paths of the content. -/
def named (label : String) (content : ViewM μ PUnit) : View μ :=
  .emit { kind := .scrollView, children := content.nodes
          props := { clipped := true
                     accessibilityLabel := some (if label.trimAscii.isEmpty then "Scroll area" else label) } }

/-- The named variant leaves clipping and sibling order intact. -/
theorem named_children (label : String) (content : ViewM μ PUnit) :
    (named label content).one.kind = .scrollView ∧
    (named label content).one.props.clipped = true ∧
    (named label content).one.children = content.nodes := by
  exact ⟨rfl,rfl,rfl⟩

/-- Minimal motion to reveal a content-local vertical interval. Align an
oversized target at its top edge. The result is clamped by the measured axis. -/
def reveal (s : Scroll.State) (top bottom : Len) : Scroll.State :=
  if top < s.offset ∨ s.axis.viewport < bottom - top then s.axis.atOffset top
  else if s.offset + s.axis.viewport < bottom then s.axis.atOffset (bottom - s.axis.viewport)
  else s

/-- Revealing an already visible descendant does not move the viewport. -/
theorem reveal_visible (s : Scroll.State) (top bottom : Len)
    (start : s.offset ≤ top) (stop : bottom ≤ s.offset + s.axis.viewport) :
    reveal s top bottom = s := by
  unfold reveal
  split
  · coord_omega Len
  split
  · coord_omega Len
  · rfl

end LeanGtk.ScrollView

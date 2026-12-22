import LeanGtk.Tree.Presentation
import LeanGtk.Tree.Paint
import LeanGtk.Event.HitTest

/-! # Safety of projected animation samples (Plan.md §4.8 A-7) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Every sample preserves the layout identity at every path. The new window
coordinates, local placements, inherited clips and visibility agree down
the whole tree, including when a parent becomes transparent (A-7). -/
def animated_layout : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) samples clip path,
    let u := t.present samples clip
    (u.locate path).map LaidOut.id = (t.locate path).map LaidOut.id ∧
    ∀ v, u.locate path = some v → v.Consistent

/-- PRIMARY SPEC
Painting a sampled presentation keeps the sampled identity, snapped frame
and accumulated clip. Every pixel changed by the prepared renderer lies
inside both the assigned damage and the visible bounds (A-7, R-1). -/
def animated_paint : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) samples clip scale input (out : PaintedTree),
    let u := t.present samples clip
    u.paint scale input = .ok out →
    out.root.id = t.id ∧ out.root.frame = scale.snapRectAt ⟨0,0⟩ u.frame ∧
    (∀ r, u.clip = some r → out.visualBounds ⊆ scale.snapRectAt ⟨0,0⟩ r) ∧
    ∀ damage surface (p : Px),
      (out.render damage surface).get p.1 p.2 ≠ surface.get p.1 p.2 →
      damage.contains ⟨p.1,p.2⟩ ∧ out.visualBounds.contains ⟨p.1,p.2⟩

/-- PRIMARY SPEC
At every sample, a hit is enabled and visible within all applicable clips,
contains the pointer in its visible frame and is the last eligible target
in the sampled paint order (A-7, H-1). -/
def animated_hit : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) samples clip point accept target,
    let u := t.present samples clip
    hitTest u point accept = some target →
    target.Eligible accept point ∧ target.node.visibleFrame.contains point ∧
    ∃ before after, HitTarget.paintOrder u = before ++ target :: after ∧
      ∀ later ∈ after, ¬later.Eligible accept point

/-- PRIMARY SPEC
At every sampled viewport, offset and thumb stay in range. Pointer drags
remain bounded and thumb position and offset are monotone in one another
for those same presented dimensions (A-7, L-10). -/
def animated_scroll : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) samples clip path v,
    (t.present samples clip).locate path = some v → v.source.kind = .scrollView →
    let state := v.box.scrollState
    let b := Scroll.bar state
    0 ≤ state.offset ∧ state.offset ≤ max 0 (state.axis.content - v.box.h) ∧
    0 ≤ b.thumb ∧ 0 ≤ b.position state.offset ∧ b.position state.offset + b.thumb ≤ b.length ∧
    (∀ point, 0 ≤ Scroll.barDrag v.box v.origin point ∧
      Scroll.barDrag v.box v.origin point ≤ state.axis.maxOffset) ∧
    ∀ x y, x ≤ y → b.position x ≤ b.position y ∧ b.offsetAt x ≤ b.offsetAt y

end LeanGtk.Spec

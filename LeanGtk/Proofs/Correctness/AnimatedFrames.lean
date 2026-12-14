import LeanGtk.Spec.Correctness.AnimatedFrames
import LeanGtk.Proofs.Correctness.Scrolling

/-! # Projected samples satisfy ordinary frame laws (Plan.md §4.8 A-7) -/

namespace LeanGtk.Proofs

/-- Follow the same child indices through the recursive projection. -/
theorem animated_layout : Spec.animated_layout := by
  intro μ lim t samples clip path
  exact ⟨t.present_id samples clip path,t.present_consistent samples clip path⟩

/-- Transfer damage confinement through the prepared renderer's reference
equation and combine it with the presented tree's own clip certificate. -/
theorem animated_paint : Spec.animated_paint := by
  intro μ lim t samples clip scale input out u ok
  obtain ⟨_,ancestor,ident,frame,_⟩ := u.paint_spec scale out ok
  have same : u.id = t.id := Option.some.inj (t.present_id samples clip [])
  refine ⟨ident.trans same,frame,?_,?_⟩
  · intro r h
    rw [h] at ancestor
    exact out.inside_ancestor _ ancestor
  · intro damage surface p changed
    refine ⟨?_,out.contains_pixel damage surface p changed⟩
    apply Classical.byContradiction
    intro outside
    rw [out.render_eq] at changed
    exact changed (render_outside_clip _ _ _ _ outside)

/-- Use the presented traversal, without consulting destination frames. -/
theorem animated_hit : Spec.animated_hit := by
  intro μ lim t samples clip point accept target u hit
  obtain ⟨eligible,last⟩ := (HitTarget.hit_iff u point accept target).mp hit
  exact ⟨eligible,(target.visible accept point eligible).1,last⟩

/-- Apply the viewport invariants to the projected local child boxes. -/
theorem animated_scroll : Spec.animated_scroll := by
  intro μ lim t samples clip path v _ _ state b
  have bound := scroll_thumb b state.offset
  exact ⟨state.valid.1,state.valid.2,bound.1,bound.2.1,bound.2.2.1,
    Scroll.barDrag_bounds v.box v.origin,fun x y h => (scroll_mono b x y h).2⟩

end LeanGtk.Proofs

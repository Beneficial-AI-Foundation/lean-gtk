import LeanGtk.Spec.Correctness.PaintContainment

/-! # Visual bounds of the emitted display tree (Plan.md §4.5 L-2, §4.3 R-1) -/

namespace LeanGtk.Proofs

/-- Compose subtree containment with the snapped frame and accumulated clips. -/
theorem paint_containment : Spec.paint_containment := by
  intro μ lim t scale out h
  obtain ⟨valid, ancestor, ident, frame, clips⟩ := t.paint_spec scale out h
  refine ⟨valid, ident, frame, ?_⟩
  intro path u hu
  have sub := out.inside u path hu
  refine ⟨sub, ?_, ?_⟩
  · intro hc p hp
    rw [← frame]
    exact out.inside_frame (clips.trans hc) p (sub p hp)
  · intro r hr p hp
    rw [hr] at ancestor
    exact out.inside_ancestor _ ancestor p (sub p hp)

/-- Prepared masks agree with the reference renderer under arbitrary damage. -/
theorem paint_raster : Spec.paint_raster :=
  fun t clip s => ⟨t.render_eq clip s, t.contains_pixel clip s⟩

/-- A clipping ancestor confines descendants at arbitrary depth. -/
theorem paint_ancestor : Spec.paint_ancestor := by
  intro t
  refine ⟨t.displayList_eq, ?_⟩
  intro path u h hc p hp
  exact t.inside_frame hc p (t.inside u path h p hp)

end LeanGtk.Proofs

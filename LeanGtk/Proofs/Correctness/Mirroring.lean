import LeanGtk.Spec.Correctness.Mirroring

/-! # Exact layout reflection proofs (Plan.md §4.5 L-7) -/

namespace LeanGtk.Proofs

/-- Specialize the recursive driver simulation to empty initial logs. -/
theorem mirror_layout : Spec.mirror_layout := layout_mirror

/-- The local coordinate reflection is its own inverse throughout the tree. -/
theorem mirror_geometry : Spec.mirror_geometry := fun b =>
  ⟨mirrorFrames_children b,mirrorFrames_size b,mirrorFrames_baseline b,
    mirrorFrames_overflow b,mirrorFrames_clip b,mirrorFrames_twice b⟩

/-- The simulation tracks summaries and both kinds of layout work. -/
theorem mirror_driver : Spec.mirror_driver := prepare_mirror

/-- Instantiate the native stack composition law on the standard layout driver. -/
theorem mirror_native_stack : Spec.mirror_native_stack := fun s ns e c hx hy ih =>
  ((s.direction hx hy ns ih e).run c [] []).1

end LeanGtk.Proofs

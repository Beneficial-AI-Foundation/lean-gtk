import LeanGtk.Spec.Correctness.Shaping

/-! # Simple shaping preserves the grapheme partition (Plan.md §4.4 T-6) -/

namespace LeanGtk.Proofs

/-- The two scans preserve source order. Transfer nonemptiness and reconstruction
from the grapheme partition and count the resulting scalar records. -/
theorem shaping_partition : Spec.shaping_partition := by
  intro lim fonts size text r h
  obtain ⟨join, nonempty⟩ := Grapheme.partition text
  refine ⟨shape_clusters h, ?_, by rw [shape_clusters h, join], shape_chars h, shape_count h⟩
  intro g hg
  have hm := List.mem_map_of_mem (f := ShapedCluster.text) hg
  rw [shape_clusters h] at hm
  exact nonempty _ (by simpa using hm)

end LeanGtk.Proofs

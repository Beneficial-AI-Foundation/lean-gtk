import LeanGtk.Spec.Correctness.Snapping

/-! # Snapped tree, containment, separation and shared edges (Plan.md §4.5 L-13) -/

namespace LeanGtk.Proofs

/-- Path lookup and traversal use the same absolute origins. -/
theorem snapping_tree : Spec.snapping_tree := fun s o b path =>
  ⟨b.locate_snap s o path, b.snap_frames s o⟩

/-- Use the original child frame for containment and preserve both parent flags. -/
theorem snapping_inside : Spec.snapping_inside := by
  intro s o b h d hd
  have hf : d.frame ∈ (b.snap s o).children.map DeviceBox.frame := Array.mem_map_of_mem hd
  rw [Box.snap_frames] at hf
  obtain ⟨p,hp,he⟩ := Array.mem_map.mp hf
  rcases h p hp with hi | flags
  · left
    rw [← he, Box.snap_frame]
    exact s.snapRectAt_subset o hi
  · right
    rw [Box.snap]
    exact flags

/-- Transfer disjointness to the frames at the two original indices. -/
theorem snapping_siblings : Spec.snapping_siblings := by
  intro s o b i j p q u v hp hq hu hv hd
  have h₁ := b.snap_child s o hp
  have h₂ := b.snap_child s o hq
  rw [hu, Option.map_some] at h₁
  rw [hv, Option.map_some] at h₂
  rw [Option.some.inj h₁, Option.some.inj h₂]
  exact s.snapRectAt_disjoint o hd

/-- A common origin gives the same image to coincident logical edges. -/
theorem snapping_spacing : Spec.snapping_spacing := by
  intro s o r t
  refine ⟨fun h => ⟨s.edge_add_mono o.x h, rfl, ?_⟩, fun h => ⟨s.edge_add_mono o.y h, rfl, ?_⟩⟩
  all_goals intro he; simp only [Scale.snapRectAt,he]

end LeanGtk.Proofs

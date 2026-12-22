import LeanGtk.Spec.Stability.WaylandRegistry

/-! # Wayland ID and binding proofs (Plan.md §4.10 B-4) -/

namespace LeanGtk.Proofs
open Wayland.Registry

/-- The two allocators check ranges and occupancy before insertion. -/
theorem wayland_registry_ids : Spec.wayland_registry_ids := by
  intro lim s iface h
  exact ⟨fun _ _ _ => State.allocated,fun _ _ _ => State.server_allocated,
    fun _ _ _ _ => State.unique⟩

/-- Destruction keeps the client slot until the matching acknowledgement. -/
theorem wayland_registry_retirement : Spec.wayland_registry_retirement := by
  intro lim s t
  refine ⟨fun _ _ => State.retired,fun id ok => ?_⟩
  obtain ⟨lo,hi,removed,was⟩ := State.deleted ok
  exact ⟨lo,hi,removed,was,fun _ => State.delete_other ok⟩

/-- The checked wire codec recovers the selected offer, version and object ID. -/
theorem wayland_registry_bind : Spec.wayland_registry_bind := by
  intro lim s t iface g lo hi h b
  exact State.bound_global

end LeanGtk.Proofs

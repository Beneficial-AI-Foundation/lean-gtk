import LeanGtk.Spec.Correctness.MenuCommands
import LeanGtk.Proofs.Correctness.Shortcuts

/-! # One command per key across menus (Plan.md §4.6 H-7) -/

namespace LeanGtk.Proofs
open MenuCommands

/-- The snapshot is built from one ordered map and one conflict scan. -/
theorem menu_commands : Spec.menu_commands := by
  intro σ μ model cmds
  refine ⟨rfl,Shortcut.reported _,?_⟩
  intro cmd mem
  exact ⟨List.mem_map.mpr ⟨cmd,mem,rfl⟩,rfl,rfl,rfl⟩

/-- Transport the ordered consumption law through the event filter. -/
theorem menu_consumer : Spec.menu_consumer := by
  intro μ t scopes text widget k synthetic
  have law := shortcut_consumer μ t.shortcuts scopes text widget k
  refine ⟨?_,law.2⟩
  intro d
  cases synthetic <;> simp [Table.route,Shortcut.routeEvent,law.1]

end LeanGtk.Proofs

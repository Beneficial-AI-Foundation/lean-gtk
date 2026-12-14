import LeanGtk.Spec.Security.Xdnd

/-! # File-drop provenance and cancellation (Plan.md §4.11 C-4) -/

namespace LeanGtk.Proofs
open X11.Xdnd

/-- Follow the consumed request back through any unrelated intervening inputs. -/
theorem xdnd_completed : Spec.xdnd_completed := by
  intro μ lim past s c e d trace h
  obtain ⟨r,done⟩ := completed c s e d h
  obtain ⟨prior,before,event,origin⟩ := trace.pending r done.1
  exact ⟨r,prior,before,event,done,origin⟩

/-- Revalidation precedes processing the selection response. -/
theorem xdnd_stale : Spec.xdnd_stale :=
  fun _ _ => stale

/-- The decoder certifies every entry and the aggregate bounds. -/
theorem xdnd_files : Spec.xdnd_files :=
  fun _ p => ⟨p.nonempty,p.count,p.bounded,fun f _ => ⟨f.valid,f.localUri⟩⟩

end LeanGtk.Proofs

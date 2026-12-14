import LeanGtk.Spec.Correctness.Presentation
import LeanGtk.Proofs.Correctness.Snapshot

/-! # From a batch of edits to native presentation (Plan.md §4.7 V-5) -/

namespace LeanGtk.Proofs

open Presentation

/-- The keyed snapshot equation composes with incremental raster equality. -/
theorem frames : Spec.frames := by
  intro σ μ ε ρ lim cfg t p old model messages previous out h
  simp only [Presentation.run,bind,Except.bind] at h
  split at h <;> try contradiction
  rename_i f hf
  have hp := present_ok _ _ _ _ h
  rw [Spec.Presented,hp.1]
  exact ⟨snapshot_frame σ μ ε ρ lim cfg p old model messages f hf,hp.2⟩

/-- The same frame pipeline presents a scene expanded with committed local state. -/
theorem frames_local : Spec.frames_local := by
  intro σ μ ε ρ lim cfg t p old model messages previous out h
  simp only [Presentation.runLocal,bind,Except.bind] at h
  split at h <;> try contradiction
  rename_i f hf
  have hp := present_ok _ _ _ _ h
  rw [Spec.Presented,hp.1]
  exact ⟨snapshot_local σ μ ε ρ lim cfg p old model messages f hf,hp.2⟩

/-- Damage soundness, clipping and row packing cover every required pixel. -/
theorem frames_transfer : Spec.frames_transfer := by
  intro σ μ ε lim t previous f out h x y hin changed
  obtain ⟨_,_,_,_,_,_,hd,ho⟩ := present_ok _ _ _ _ h
  rw [ho,hd]
  apply upload_covers _ _ _ _ _ hin
  cases previous with
  | none => exact True.intro
  | some b => exact changed_dirty _ _ _ _ _ hin (changed b rfl)

end LeanGtk.Proofs

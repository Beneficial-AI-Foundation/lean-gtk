import LeanGtk.Spec.Correctness.Lifecycle

/-! # Window lifecycle proofs (Plan.md §4.7 V-2) -/

namespace LeanGtk.Proofs

open Lifecycle

/-- The projection equation rules out both missing and extra events. -/
theorem lifecycle_events : Spec.lifecycle_events := by
  intro μ s v i
  simp only [step,events_one,alive_iff]

/-- The initial window contains no owner, so the first possible event is entry. -/
theorem lifecycle_alternates : Spec.lifecycle_alternates := by
  intro μ i bs
  have h := history_alternates i (roster none) bs
  have he : alive (roster (μ := μ) none) i = false := by
    simp only [Bool.eq_false_iff,ne_eq,alive_iff]
    exact List.not_mem_nil
  rw [he] at h
  exact h

/-- Birth assignment and the monotone frame counter prevent stale delivery. -/
theorem lifecycle_tasks : Spec.lifecycle_tasks := by
  intro μ s t msg
  constructor
  · cases t with
    | mk id o =>
      cases o
      simp [deliver,owner?,alive_iff]
  · intro ht b later hdead
    have h : owner? (advance s b) t.owner.id ≠ some t.owner := by
      simp [owner?,advance,hdead]
    have hn := invalid_forever (advance s b) t.owner h (Nat.le.step (owner_bound s _ ht)) later
    simp [deliver,hn]

/-- Reordering never changes the birth generation of a surviving owner. -/
theorem lifecycle_owner : Spec.lifecycle_owner := by
  intro μ s b i ha hb
  rw [owner?,owner?,birth_advance s b i ((alive_iff ..).mpr hb)]
  change (if alive b i then _ else _) = _
  simp [ha,hb]

end LeanGtk.Proofs

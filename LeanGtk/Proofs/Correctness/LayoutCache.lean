import LeanGtk.Spec.Correctness.LayoutCache

/-! # Layout reuse preserves complete passes (Plan.md §4.5 L-5, §8.4 P-3) -/

namespace LeanGtk.Proofs

open LayoutCache.Bounded

/-- Exact proposal matching specializes the stored validity certificate. -/
theorem layoutCache_hit : Spec.layoutCache_hit := by
  intro node env capacity cache c entry found
  have matched := List.find?_some (p := fun item : LayoutCache node env =>
    decide (item.constraints = c)) found
  have key : entry.constraints = c := of_decide_eq_true matched
  refine ⟨key, entry.valid.trans (congrArg (layoutPass node env) key), ?_⟩
  simp only [access, found]

/-- A miss installs a freshly certified pass at the front when space is enabled. -/
theorem layoutCache_access : Spec.layoutCache_access := by
  intro node env capacity cache c
  cases found : cache.lookup c with
  | some entry =>
    obtain ⟨key, valid, reuse⟩ := layoutCache_hit cache c entry found
    rw [reuse]
    exact ⟨key, valid, cache.bound, fun _ => reuse⟩
  | none =>
    refine ⟨?_, ?_, (cache.access c).cache.bound, ?_⟩
    · simp [access, found]
    · simp [access, found]
    · intro positive
      cases capacity with
      | zero => contradiction
      | succ k =>
        simp only [access, found]
        simp [lookup]

end LeanGtk.Proofs

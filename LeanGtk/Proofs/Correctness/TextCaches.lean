import LeanGtk.Spec.Correctness.TextCaches

/-! # Shaping cache coherence (Plan.md §4 P-3, §8.4) -/

namespace LeanGtk.Proofs

/-- Both parts of the key agree, and the entry belongs to this exact font chain. -/
theorem shape_cache_lookup : Spec.shape_cache_lookup := by
  intro lim fonts slots bytes c size text run hit
  refine ⟨?_, by simp [ShapeCache.get, hit]⟩
  unfold ShapeCache.lookup at hit
  obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  have same := List.find?_some found
  simp only [decide_eq_true_eq] at same
  obtain ⟨rfl,rfl⟩ := same
  exact entry.correct

/-- A miss either propagates the error or inserts the fresh run at the front. -/
theorem shape_cache_get : Spec.shape_cache_get := by
  intro lim fonts slots bytes c size text
  cases hit : c.lookup size text with
  | some r =>
    obtain ⟨ok, get⟩ := shape_cache_lookup c size text r hit
    rw [get, ok]
    exact ⟨rfl, fun run eq _ _ => by cases eq; exact hit⟩
  | none =>
    simp only [ShapeCache.get, hit]
    split
    · simp_all
    · rename_i r ok
      refine ⟨ok.symm, ?_⟩
      intro run eq pos fits
      rw [ok] at eq
      cases eq
      cases slots with
      | zero => contradiction
      | succ n => simp [ShapeCache.remember, fits, ShapeCache.lookup]

/-- Filtering removes exactly the edited keys. Reset discards the whole list. -/
theorem shape_cache_invalidate : Spec.shape_cache_invalidate := by
  intro lim fonts slots bytes c size text edited next
  refine ⟨?_, rfl⟩
  simp only [ShapeCache.lookup, ShapeCache.invalidate, List.find?_filter]
  split
  · subst edited
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro e _
      simp
      grind
  · rename_i ne
    congr 2
    funext e
    simp
    grind

/-- Summing per-entry byte limits gives the storage bound. T-6 counts glyph records. -/
theorem shape_cache_bounds : Spec.shape_cache_bounds := by
  intro lim fonts slots bytes c
  refine ⟨c.bound, ?_, fun e _ => shape_count e.correct⟩
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right bytes c.bound)
  generalize c.entries = xs
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih e.fits

end LeanGtk.Proofs

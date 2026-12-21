import LeanGtk.Spec.Correctness.ParagraphCache

/-! # Exact wrapping and invalidation (Plan.md §4 P-3, §4.4 T-6, §8.4) -/

namespace LeanGtk.Proofs

/-- The shaping certificate and layout certificate agree on all parts of the key. -/
theorem paragraph_cache_lookup : Spec.paragraph_cache_lookup := by
  intro lim fonts slots bytes c size text style p hit
  refine ⟨?_, by simp [ParagraphCache.get, hit]⟩
  unfold ParagraphCache.lookup at hit
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  have same := List.find?_some found
  simp only [decide_eq_true_eq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact ⟨e.run, e.correct, e.placed⟩

/-- On a style miss, resolving a run is equivalent to shaping it again. -/
theorem paragraph_cache_get : Spec.paragraph_cache_get := by
  intro lim fonts slots bytes c size text style
  cases hit : c.lookup size text style with
  | some p =>
    obtain ⟨⟨run, ok, rfl⟩, get⟩ := paragraph_cache_lookup c size text style p hit
    rw [get, ok]
    exact ⟨rfl, fun r eq _ _ => by cases eq; exact hit⟩
  | none =>
    rw [← c.resolve_eq size text]
    simp only [ParagraphCache.get, hit]
    split
    · rename_i e fail
      rw [fail]
      exact ⟨rfl, fun _ eq => by contradiction⟩
    · rename_i run ok
      simp only [ok]
      refine ⟨?_, ?_⟩
      · split <;> rfl
      intro r eq pos fits
      cases eq
      cases slots with
      | zero => contradiction
      | succ n => simp [fits, ParagraphCache.lookup]

/-- The filtered search differs only when the predicate selects the requested key. -/
theorem paragraph_cache_invalidate : Spec.paragraph_cache_invalidate := by
  intro lim fonts slots bytes c size text style drop next
  refine ⟨?_, rfl⟩
  simp only [ParagraphCache.lookup, ParagraphCache.invalidate, List.find?_filter]
  split
  · rw [List.find?_eq_none.mpr]
    · rfl
    · intro e _
      simp
      grind
  · congr 2
    funext e
    simp
    grind

/-- Bound the source storage by summation and apply the line partition theorem per entry. -/
theorem paragraph_cache_bounds : Spec.paragraph_cache_bounds := by
  intro lim fonts slots bytes c
  refine ⟨c.bound, ?_, ?_⟩
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_right bytes c.bound)
    generalize c.entries = xs
    induction xs with
    | nil => simp
    | cons e xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add ih e.fits
  · intro e _
    rw [e.placed]
    exact Paragraph.partition _ _

end LeanGtk.Proofs

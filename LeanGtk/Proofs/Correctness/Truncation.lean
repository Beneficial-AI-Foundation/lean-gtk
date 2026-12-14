import LeanGtk.Spec.Correctness.Truncation

/-! # Grapheme-safe truncation proofs (Plan.md §4.4 T-9) -/

namespace LeanGtk.Proofs

/-- Reserve the shaped suffix before taking the maximal prefix. -/
theorem truncation_fit : Spec.truncation_fit := fun _ _ _ _ _ _ h => TextLine.truncate_spec h

/-- Lift the shaped cluster cut to an extended-grapheme cut in the source text. -/
theorem truncation_text : Spec.truncation_text := by
  intro lim fonts size text r w a out hshape hover h
  unfold ShapedRun.truncate at h
  rcases (TextLine.truncate_spec h).2.2.2 with hf | ht
  · have hw := hf.1
    change (r.advance : Int) ≤ w.units at hw
    omega
  · obtain ⟨mark,k,hm,hk,he,_⟩ := ht.2.2
    change k < r.clusters.length at hk
    change out.clusters = r.clusters.take k ++ mark.clusters at he
    refine ⟨k,?_,?_⟩
    · have hl := congrArg List.length (shape_clusters hshape)
      simp only [List.length_map,Array.length_toList] at hl
      omega
    · rw [he,List.map_append,List.map_take,shape_clusters hshape,shape_clusters hm]

/-- The narrow-width guard runs before the cut. -/
theorem truncation_reject : Spec.truncation_reject := by
  intro lim r mark l w a hw hov hm hn
  change 0 ≤ w.units at hw
  change w.units < (l.advance : Int) at hov
  have h1 : ¬w < 0 := by change ¬w.units < 0; omega
  have h2 : ¬l.advance ≤ w.units.toNat := by omega
  simp [TextLine.truncate,h1,h2,hm,Truncate.append, Nat.not_le.mpr hn]

end LeanGtk.Proofs

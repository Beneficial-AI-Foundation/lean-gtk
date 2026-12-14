import LeanGtk.Spec.Correctness.Memo

/-! # Memoisation preserves every retained field (Plan.md §4.7 V-6) -/

namespace LeanGtk.Proofs

/-- Lawful equality permits reuse of the entry's exact builder result. -/
theorem memo_sound : Spec.memo_sound :=
  fun _ _ _ _ buildView key cache =>
    ⟨Memo.nodes_eq buildView key cache, Memo.retained_eq buildView key cache,
      Memo.checked_eq buildView key cache⟩

end LeanGtk.Proofs

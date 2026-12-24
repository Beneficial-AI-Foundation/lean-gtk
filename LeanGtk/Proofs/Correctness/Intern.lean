import LeanGtk.Spec.Correctness.Intern

/-! # Interning preserves values under hash collisions (Plan.md §8.4 P-2) -/

namespace LeanGtk.Proofs
open Intern

variable {α : Type} [BEq α] [Hashable α]

private theorem lookup_eq (t : Table α) (a : Symbol t) (x : α) :
    t.lookup x = some a ↔ a.value = x := by
  constructor
  · intro h
    unfold Table.lookup at h
    split at h
    · contradiction
    · rename_i i hi
      obtain rfl := Option.some.inj h
      exact (Array.getElem?_eq_some_iff.mp ((t.coherent x i).mp hi)).choose_spec
  · rintro rfl
    have e := (t.coherent _ a.slot).mpr (Array.getElem?_eq_getElem a.bound)
    unfold Table.lookup
    unfold Symbol.value
    split
    · rename_i none
      cases none.symm.trans e
    · rename_i i hi
      obtain rfl := Option.some.inj (hi.symm.trans e)
      rfl

/-- Coherence forces a unique slot for each representative. -/
theorem intern_equality : Spec.intern_equality := by
  intro α _ _ t a b x
  refine ⟨lookup_eq _ _ _,?_⟩
  rw [beq_iff_eq]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Option.some.inj (((lookup_eq t a _).mpr h).symm.trans ((lookup_eq t b _).mpr rfl))

private theorem kept (t : Table α) (r : Step t) (a : Symbol t) :
    (r.keep a).value = a.value := by
  have h := (r.stable a.slot a.bound).trans (Array.getElem?_eq_getElem a.bound)
  exact (Array.getElem?_eq_some_iff.mp h).choose_spec

/-- Distinguish hit and miss by the previous index entry. -/
theorem intern_step : Spec.intern_step := by
  intro α _ _ _ t x
  refine ⟨?_,?_,?_,?_,kept t _⟩
  · unfold Table.intern
    split
    · rename_i i hi
      exact (Array.getElem?_eq_some_iff.mp ((t.coherent x i).mp hi)).choose_spec
    · simp [Symbol.value]
  · unfold Table.intern Table.lookup
    split
    · rename_i i hi
      have lt := (Array.getElem?_eq_some_iff.mp ((t.coherent x i).mp hi)).choose
      split <;> simp_all [Step.hit]
    · rename_i none
      split
      · simp [Step.hit]
      · rename_i i hi
        cases none.symm.trans hi
  · unfold Table.intern
    split <;> simp [Step.hit]
  · unfold Table.intern
    split
    · rename_i i hi
      have lt := (Array.getElem?_eq_some_iff.mp ((t.coherent x i).mp hi)).choose
      simp [Step.hit,lt]
    · simp

variable [LawfulBEq α]

private theorem push_decode (b : Batch α) (x : α) :
    (b.push x).decode = b.decode.push x := by
  let r := b.table.intern x
  apply Array.ext (by simp [Batch.decode,Batch.push])
  intro i h₁ h₂
  rw [Array.getElem_push]
  simp only [Batch.decode,Array.getElem_pmap]
  split
  · rename_i h
    have k : i < b.slots.size := by simpa [Batch.decode] using h
    have same := kept _ r (b.symbol ⟨i,k⟩)
    simp only [Batch.push,Array.getElem_push_lt k]
    exact same
  · rename_i h
    have n : i = b.slots.size := by
      simp [Batch.decode,Batch.push] at h h₁
      omega
    subst i
    simp only [Batch.push,Array.getElem_push_eq]
    exact (intern_step b.table x).1

/-- Induct over input prefixes. Each step appends one reference and at most one value. -/
theorem intern_pack : Spec.intern_pack := by
  intro α _ _ _ xs
  let inv := fun i (b : Batch α) => b.decode = xs.extract 0 i ∧ b.table.values.size ≤ i
  have h : inv xs.size (pack xs) := by
    unfold pack
    apply Array.foldl_induction inv
    · simp [inv,Batch.decode,Table.empty]
    intro i acc ih
    unfold inv at *
    rw [push_decode,ih.1,Array.extract_succ_right (Nat.zero_lt_succ _) i.isLt]
    refine ⟨rfl,?_⟩
    let r := acc.table.intern xs[i]
    have step := intern_step acc.table xs[i]
    change r.next.values.size ≤ _
    cases e : r.hit with
    | true =>
      rw [show r.next = _ from step.2.2.1 e]
      exact Nat.le.step ih.2
    | false =>
      rw [show r.next.values = _ from (step.2.2.2.1 e).1,Array.size_push]
      exact Nat.succ_le_succ ih.2
  simpa only [inv,Array.extract_size] using h

end LeanGtk.Proofs

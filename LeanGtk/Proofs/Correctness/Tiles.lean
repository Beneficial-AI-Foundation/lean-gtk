import LeanGtk.Spec.Correctness.Tiles

/-! # Pixel tile simulation and byte bound (Plan.md §4.3 R-7, §8.4 P-2, P-3) -/

namespace LeanGtk.Proofs
open Tiles

/-- Half-open containment agrees with integer division on both axes. -/
theorem tiles_partition : Spec.tiles_partition := by
  intro g k x y
  rw [Grid.contains]
  unfold Grid.locate
  split
  · rename_i h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun a => h ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩

/-- A selected key determines both the tile and the correct local coordinates. -/
theorem tiles_coherent : Spec.tiles_coherent := by
  intro g pixels capacity c
  constructor
  · intro x y
    cases loc : g.locate x y with
    | none => simp [Cache.read, loc]
    | some k =>
      cases hit : c.lookup k with
      | none => simp [Cache.read, loc, hit]
      | some e =>
        have key : e.key = k := eq_of_beq (List.find?_some
          (p := fun t : Entry g pixels => t.key == k) hit)
        subst k
        simp [Cache.read, loc, hit]
        exact e.correct x y ((g.contains e.key x y).mpr loc)
  · intro e pos
    cases capacity with
    | zero => contradiction
    | succ n => simp [Cache.lookup, Cache.insert]

/-- Each clipped payload fits a full tile slot. -/
theorem tiles_bounded : Spec.tiles_bounded := by
  intro g pixels capacity c
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ c.bound)
  generalize c.entries = entries
  induction entries with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.add_le_add ih
    rw [e.image.size_eq, e.width, e.height]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.min_le_left ..)) (Nat.min_le_left ..)

end LeanGtk.Proofs

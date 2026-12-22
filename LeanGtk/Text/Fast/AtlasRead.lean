import LeanGtk.Text.Fast.Atlas

/-!
# Exact coverage reads through atlas handles (Plan.md §4.12 P-3, P-6, §8.4)

The copy loop replaces precisely one half-open rectangle. New handles
read the inserted mask at device coordinates. Earlier handles still
read their original pixels, by shelf separation.
-/

namespace LeanGtk.GlyphAtlas

variable {w h slots : Nat}

-- The surface offset lemma scales both endpoints by four. Cancel that
-- common scale for single-channel coverage.
private theorem row_window {x y n i j : Nat} (hx : x + n ≤ w) (hi : i < w) :
    (y * w + x ≤ j * w + i ∧ j * w + i < y * w + x + n) ↔
    (j = y ∧ x ≤ i ∧ i < x + n) := by
  have win := Surface.off_window (x0 := x) (y := y) (yN := j) hx hi (by decide : 0 < 4)
  unfold Surface.off at win
  omega

private theorem blit_read (x y : Nat) (m : Mask) (data : ByteArray)
    (hs : data.size = w * h) (hx : x + m.w ≤ w) (hy : y + m.h ≤ h)
    (i j : Nat) (hi : i < w) :
    Buf.rd (blit w x y m data) (j * w + i) =
      if x ≤ i ∧ i < x + m.w ∧ y ≤ j ∧ j < y + m.h then
        Buf.rd m.data ((j - y) * m.w + (i - x))
      else Buf.rd data (j * w + i) := by
  have key := Fold.range_induction (β := ByteArray)
    (fun k b => b.size = w * h ∧ Buf.rd b (j * w + i) =
      if x ≤ i ∧ i < x + m.w ∧ y ≤ j ∧ j < y + k then
        Buf.rd m.data ((j - y) * m.w + (i - x))
      else Buf.rd data (j * w + i)) (Nat.zero_le m.h) data
    (fun b k => m.data.copySlice (k * m.w) b ((y + k) * w + x) m.w)
    ⟨hs, by rw [Buf.ite_neg (by omega)]⟩ (by
      intro k b _ hk ⟨hb, prev⟩
      have src := Nat.mul_le_mul_right m.w hk
      rw [Nat.succ_mul, Nat.mul_comm m.h, ← m.size_eq] at src
      have dst := Nat.mul_le_mul_right w (show y + k + 1 ≤ h by omega)
      rw [Nat.succ_mul, Nat.mul_comm h] at dst
      have fits : (y + k) * w + x + m.w ≤ b.size := by omega
      refine ⟨by rw [Buf.size_copySlice _ _ _ _ _ fits, hb], ?_⟩
      rw [Buf.rd_copySlice _ _ _ _ _ src fits, prev]
      simp only [row_window hx hi]
      by_cases hit : j = y + k ∧ x ≤ i ∧ i < x + m.w
      · rw [Buf.ite_pos hit, Buf.ite_pos (by omega), show j - y = k by omega, hit.1]
        congr 1
        omega
      · rw [Buf.ite_neg hit]
        split <;> split <;> first | rfl | omega)
  exact key.2

private theorem pack_info {a b : GlyphAtlas w h slots} {m : Mask} {r : Region}
    (hit : a.pack m = some (r, b)) :
    b.regions = r :: a.regions ∧ b.data = blit w r.x r.y m a.data ∧
    r.x0 = m.x0 ∧ r.y0 = m.y0 ∧ r.w = m.w ∧ r.h = m.h := by
  unfold pack at hit
  dsimp only at hit
  split at hit <;> split at hit <;> cases hit
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {a b : GlyphAtlas w h slots} {m : Mask} {r : Region}

/-- The returned handle belongs to the extended atlas and reads the
original coverage everywhere, including outside the device window. -/
theorem pack_new (hit : a.pack m = some (r, b)) :
    r ∈ b.regions ∧ ∀ x y, b.get r x y = m.get x y := by
  obtain ⟨rs, data, ox, oy, rwid, rhgt⟩ := pack_info hit
  have mem : r ∈ b.regions := by simp [rs]
  refine ⟨mem, ?_⟩
  intro x y
  obtain ⟨hx, hy⟩ := b.inside r mem
  rw [rwid] at hx
  rw [rhgt] at hy
  simp only [get, Mask.get, ox, oy, rwid, rhgt, data]
  split
  · rename_i inside
    rw [Nat.add_assoc, blit_read _ _ _ _ a.bytes hx hy _ _ (by omega),
      Buf.ite_pos (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    rw [Buf.ite_pos (show m.bounds.contains ⟨x,y⟩ from inside)]
  · rename_i outside
    rw [Buf.ite_neg (show ¬ m.bounds.contains ⟨x,y⟩ from outside)]

/-- Each resident handle survives insertion with the same coverage.
Thread the membership proof through further insertions to reuse the handle. -/
theorem pack_old (hit : a.pack m = some (r, b)) {s : Region} (mem : s ∈ a.regions) :
    s ∈ b.regions ∧ ∀ x y, b.get s x y = a.get s x y := by
  obtain ⟨rs, data, _, _, rwid, rhgt⟩ := pack_info hit
  have sep := b.separated
  rw [rs] at sep
  have apart := (List.pairwise_cons.mp sep).1 s mem
  unfold Region.apart at apart
  rw [rwid, rhgt] at apart
  obtain ⟨hx, hy⟩ := b.inside r (by simp [rs])
  rw [rwid] at hx
  rw [rhgt] at hy
  refine ⟨by simp [rs, mem], ?_⟩
  intro x y
  have sx := (a.inside s mem).1
  unfold get
  split
  · rw [data, Nat.add_assoc, blit_read _ _ _ _ a.bytes hx hy _ _ (by omega),
      Buf.ite_neg (by omega)]
  · rfl

end LeanGtk.GlyphAtlas

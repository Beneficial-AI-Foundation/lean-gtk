import LeanGtk.Graphics.Png.Chunks
import LeanGtk.Graphics.Inflate
import LeanGtk.Graphics.Deflate

/-! # Enough rounds in the image codecs (Plan.md §4.1 S-6, S-7, review/PLAN.md §7c)

Some loops of the DEFLATE codec have a fixed number of rounds as fuel: 15 for a Huffman code, 3 for the pending
bits of the encoder. The lemmas here show that this is enough. The last one bounds what the chunks of a PNG file
leave in memory. `LeanGtk/Spec/Stability/Recursion.lean` has the statements. -/

namespace LeanGtk

namespace Inflate
/-- Past the longest code no code is left, so more fuel finds no symbol. -/
private theorem decodeGo_past (input : ByteArray) (h : Huffman) (fuel : Nat) :
    ∀ (len code first index p : Nat) (r : Nat × Nat), h.counts.size ≤ len → first ≤ code →
      decodeGo input h fuel len code first index p ≠ .ok r := by
  induction fuel with
  | zero => intro len code first index p r _ _ e; cases e
  | succ fuel ih =>
    intro len code first index p r past le e
    rw [decodeGo] at e
    cases read : bitAt input p with
    | none => rw [read] at e; cases e
    | some b =>
      have none : h.counts[len]? = none := Array.getElem?_eq_none past
      have : code ≤ code ||| b := Nat.left_le_or
      simp only [read,none,Option.getD_none,Nat.add_zero] at e
      rw [ite_eq_right (by omega)] at e
      exact ih _ _ _ _ _ _ (by omega) (by omega) e

/-- Fuel for the longest code is enough: with more, the same symbols are read. -/
theorem decodeGo_enough (input : ByteArray) (h : Huffman) (more fuel : Nat) :
    ∀ (len code first index p : Nat) (r : Nat × Nat), h.counts.size ≤ len + fuel → first ≤ code →
      (decodeGo input h (fuel + more) len code first index p = .ok r ↔
        decodeGo input h fuel len code first index p = .ok r) := by
  induction fuel with
  | zero =>
    intro len code first index p r past le
    exact ⟨fun e => (decodeGo_past _ _ _ _ _ _ _ _ _ past le e).elim,fun e => by cases e⟩
  | succ fuel ih =>
    intro len code first index p r size le
    rw [Nat.succ_add]
    simp only [decodeGo]
    cases bitAt input p with
    | none => rfl
    | some b =>
      have : code ≤ code ||| b := Nat.left_le_or
      simp only
      split
      · rfl
      · exact ih _ _ _ _ _ _ (by omega) (by omega)

/-- An accepted code has a table for the lengths up to 15 and no others. -/
theorem build_counts {kind : CodeKind} {lengths : Array Nat} {h : Huffman} (ok : build kind lengths = .ok h) :
    h.counts.size = 16 := by
  have size : (countLengths lengths).size = 16 := by
    unfold countLengths
    refine Array.foldl_induction (motive := fun _ (c : Array Nat) => c.size = 16) (by simp) ?_
    intro i c hc
    simpa using hc
  unfold build at ok
  split at ok
  · cases ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases ok
  unfold Huffman.ofTables
  split <;> exact size

end Inflate

namespace Deflate
/-- Three rounds write out all whole bytes of fewer than 32 pending bits. -/
theorem flush_enough (more : Nat) (buf : ByteArray) (acc n : UInt64) (h : n.toNat < 32) :
    BitW.flush (3 + more) buf acc n = BitW.flush 3 buf acc n := by
  have key : ∀ (fuel : Nat) (buf : ByteArray) (acc n : UInt64), n.toNat < 8 * (fuel + 1) →
      BitW.flush (fuel + more) buf acc n = BitW.flush fuel buf acc n := by
    intro fuel
    induction fuel with
    | zero =>
      intro buf acc n h
      cases more with
      | zero => rfl
      | succ more =>
        rw [Nat.zero_add,BitW.flush,BitW.flush,ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by simpa using h))]
    | succ fuel ih =>
      intro buf acc n h
      rw [Nat.succ_add]
      simp only [BitW.flush]
      split
      · rfl
      · rename_i big
        apply ih
        have le : (8 : UInt64) ≤ n := UInt64.not_lt.mp big
        rw [UInt64.toNat_sub_of_le _ _ le]
        simp only [UInt64.reduceToNat]
        omega
  exact key 3 buf acc n h
end Deflate

namespace Png
/-- The data of an accepted file are parts of the file. -/
theorem Chunks.readRest_size (input : ByteArray) (pos : Nat) (s : Chunks) (stage : Stage) (seen : Bool) :
    ∀ c, s.idat.size + s.palette.size ≤ pos → readRest input pos s stage seen = .ok c →
      c.idat.size + c.palette.size ≤ input.size := by
  fun_induction readRest input pos s stage seen
  all_goals intro c le h
  all_goals first
    | contradiction
    | (cases h; omega)
    | (rename_i again
       refine again c ?_ h
       simp only [ByteArray.size_append]
       omega)
    | (rename_i empty _ again
       refine again c ?_ h
       simp only [Bool.or_eq_true,bne_iff_ne,not_or,Decidable.not_not] at empty
       omega)
    | (rename_i again
       refine again c (by omega) ?_
       simpa only [dite_eq_ite] using h)

private theorem header_size {lim : Limits} {payload : ByteArray} {s : Chunks}
    (h : Chunks.header lim payload = .ok s) : s.idat.size + s.palette.size = 0 := by
  unfold Chunks.header at h
  simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure] at h
  repeat (first | contradiction | split at h)
  all_goals first
    | contradiction
    | (cases h; rfl)

/-- The compressed data and the palette of an accepted file are not larger than the file. -/
theorem parseChunks_size {lim : Limits} {input : ByteArray} {c : Chunks} (h : parseChunks lim input = .ok c) :
    c.idat.size + c.palette.size ≤ input.size := by
  unfold parseChunks at h
  simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
  repeat (first | contradiction | split at h)
  all_goals first
    | contradiction
    | (rename_i s ok
       exact Chunks.readRest_size _ _ _ _ _ c (by rw [header_size ok]; exact Nat.zero_le _) h)

end Png
end LeanGtk

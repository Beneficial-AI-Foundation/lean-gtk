import LeanGtk.Graphics.Mask

/-!
# Glyph coverage atlas (Plan.md §4.12 P-6, §8.4)

Next-fit shelves. The cursor advances right until the next mask needs a new
shelf, then jumps below the tallest resident. Each placement takes constant
metadata work and one slice copy per row. Supply trusted page dimensions
and a metadata budget (even an empty mask costs one slot).
-/

namespace LeanGtk

/-- Atlas offset and original device rectangle of one packed mask. -/
structure GlyphAtlas.Region where
  x : Nat
  y : Nat
  x0 : Int
  y0 : Int
  w : Nat
  h : Nat

/-- Half-open rectangles separated on at least one axis. -/
def GlyphAtlas.Region.apart (a b : Region) : Prop :=
  a.x + a.w ≤ b.x ∨ b.x + b.w ≤ a.x ∨ a.y + a.h ≤ b.y ∨ b.y + b.h ≤ a.y

/-- A single coverage page. Residents lie above the active shelf or
to the left of its cursor, and none extends below the next shelf. -/
structure GlyphAtlas (width height slots : Nat) where
  data : ByteArray
  regions : List GlyphAtlas.Region
  count : Nat
  cursor : Nat
  shelf : Nat
  bottom : Nat
  bytes : data.size = width * height
  counted : regions.length = count
  bounded : count ≤ slots
  inside : ∀ r ∈ regions, r.x + r.w ≤ width ∧ r.y + r.h ≤ height
  separated : regions.Pairwise GlyphAtlas.Region.apart
  frontier : ∀ r ∈ regions, r.y + r.h ≤ bottom ∧
    (r.x + r.w ≤ cursor ∨ r.y + r.h ≤ shelf)

namespace GlyphAtlas

/-- Allocate a blank page with fixed capacity. -/
def empty (width height slots : Nat) : GlyphAtlas width height slots :=
  ⟨⟨Array.replicate (width * height) 0⟩, [], 0, 0, 0, 0,
    by simp [ByteArray.size], rfl, Nat.zero_le _, by simp, by simp, by simp⟩

variable {width height slots : Nat}

/-- Copy the source mask into the page at offset (x,y). -/
def blit (stride x y : Nat) (m : Mask) (data : ByteArray) : ByteArray :=
  Fold.range 0 m.h data fun b j =>
    m.data.copySlice (j * m.w) b ((y + j) * stride + x) m.w

/-- An in-bounds copy cannot grow the backing store. -/
theorem blit_size (x y : Nat) (m : Mask) (data : ByteArray)
    (hs : data.size = width * height) (hx : x + m.w ≤ width) (hy : y + m.h ≤ height) :
    (blit width x y m data).size = width * height := by
  refine Fold.range_induction (β := ByteArray) (fun _ b => b.size = width * height)
    (Nat.zero_le m.h) data
    (fun b j => m.data.copySlice (j * m.w) b ((y + j) * width + x) m.w) hs ?_
  intro j b _ hj hb
  have bound := Nat.mul_le_mul_right width (show y + j + 1 ≤ height by omega)
  rw [Nat.succ_mul, Nat.mul_comm height] at bound
  rw [Buf.size_copySlice _ _ _ _ _ (by omega), hb]

/-- Pack a mask, returning its handle and the extended page. On slot or
space exhaustion return none so the caller can bypass retention or start
a fresh page. Handles remain valid across further insertions on this page. -/
def pack (a : GlyphAtlas width height slots) (m : Mask) :
    Option (Region × GlyphAtlas width height slots) :=
  let wrap := decide (width < a.cursor + m.w)
  let x := if wrap then 0 else a.cursor
  let y := if wrap then a.bottom else a.shelf
  if fits : a.count < slots ∧ x + m.w ≤ width ∧ y + m.h ≤ height then
    let r : Region := ⟨x, y, m.x0, m.y0, m.w, m.h⟩
    have past : ∀ p ∈ a.regions, p.x + p.w ≤ x ∨ p.y + p.h ≤ y := by
      intro p hp
      obtain ⟨hb, h⟩ := a.frontier p hp
      simp only [x, y]
      split
      · exact .inr hb
      · exact h
    some (r, ⟨blit width x y m a.data, r :: a.regions, a.count + 1,
      x + m.w, y, max a.bottom (y + m.h),
      blit_size _ _ _ _ a.bytes fits.2.1 fits.2.2, by simp [a.counted], fits.1,
      by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact fits.2
        · exact a.inside p hp,
      List.pairwise_cons.mpr ⟨by
        intro p hp
        rcases past p hp with left | above
        · exact .inr (.inl left)
        · exact .inr (.inr (.inr above)), a.separated⟩,
      by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨Nat.le_max_right _ _, .inl (Nat.le_refl _)⟩
        · exact ⟨Nat.le_trans (a.frontier p hp).1 (Nat.le_max_left _ _),
            (past p hp).imp_left (fun h => Nat.le_trans h (Nat.le_add_right _ _))⟩⟩)
  else none

/-- Read device coverage through a handle from this page, clipping before
translation so adjacent glyphs cannot bleed through the edges. -/
def get (a : GlyphAtlas width height slots) (r : Region) (x y : Int) : UInt8 :=
  if r.x0 ≤ x ∧ x < r.x0 + r.w ∧ r.y0 ≤ y ∧ y < r.y0 + r.h then
    Buf.rd a.data ((r.y + (y - r.y0).toNat) * width + r.x + (x - r.x0).toNat)
  else 0

end GlyphAtlas
end LeanGtk

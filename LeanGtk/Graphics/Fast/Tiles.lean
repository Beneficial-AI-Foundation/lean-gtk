import LeanGtk.Graphics.Fast.Solid

/-! # Clipped pixel tiles (Plan.md §4.3 R-7, §8.4 P-2, P-3)

Tiles store packed premultiplied pixels in local coordinates. Index the
cache by the intended pixel function, so reads cannot silently use a
different frame. Retain entries across damage only with local agreement.
-/

namespace LeanGtk.Tiles

/-- A finite device canvas partitioned into squares clipped at the far edges. -/
structure Grid where
  w : Nat
  h : Nat
  side : Nat
  positive : 0 < side

/-- Zero-based column and row. -/
abbrev Key := Nat × Nat

/-- Global pixel coordinates with the same convention as Surface.get. -/
abbrev Pixels := Int → Int → Rgba

namespace Grid

/-- Match a front or scroll result without reading its pixels. -/
def ofSurface (s : Surface) (side : Nat) (pos : 0 < side) : Grid :=
  ⟨s.w, s.h, side, pos⟩

/-- Device-space extent of a column. -/
def width (g : Grid) (k : Key) := min g.side (g.w - k.1*g.side)

/-- Device-space extent of a row. -/
def height (g : Grid) (k : Key) := min g.side (g.h - k.2*g.side)

/-- Half-open tile rectangle. Invalid keys produce empty rectangles. -/
def rect (g : Grid) (k : Key) : IRect :=
  let x := k.1*g.side
  let y := k.2*g.side
  ⟨x,y,x + g.width k,y + g.height k⟩

/-- Each in-bounds pixel selects its column and row. -/
def locate (g : Grid) (x y : Int) : Option Key :=
  if 0 ≤ x ∧ x < g.w ∧ 0 ≤ y ∧ y < g.h then
    some (x.toNat/g.side, y.toNat/g.side)
  else none

private theorem axis (side n i : Nat) (pos : 0 < side) (x : Int) :
    ((i*side : Nat) ≤ x ∧ x < (i*side : Nat) + (min side (n - i*side) : Nat)) ↔
      0 ≤ x ∧ x < n ∧ x.toNat/side = i := by
  have lo := Nat.le_div_iff_mul_le (x := i) (y := x.toNat) pos
  have hi := Nat.div_lt_iff_lt_mul (x := x.toNat) (y := i+1) pos
  rw [Nat.succ_mul] at hi
  omega

/-- Exact containment, including exclusion of out-of-bounds pixels and keys. -/
theorem contains (g : Grid) (k : Key) (x y : Int) :
    (g.rect k).contains ⟨x,y⟩ ↔ g.locate x y = some k := by
  rcases k with ⟨i,j⟩
  simp only [rect, width, height, GRect.contains, locate]
  have hx := axis g.side g.w i g.positive x
  have hy := axis g.side g.h j g.positive y
  split <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, iff_false] <;> omega

end Grid

/-- A certified tile. The pixel equality is local to the clipped rectangle. -/
structure Entry (g : Grid) (pixels : Pixels) where
  key : Key
  image : Surface
  valid : 0 < g.width key ∧ 0 < g.height key
  width : image.w = g.width key
  height : image.h = g.height key
  premul : image.Premul
  correct : ∀ x y, (g.rect key).contains ⟨x,y⟩ →
    image.get (x - (g.rect key).x0) (y - (g.rect key).y0) = pixels x y

variable {g : Grid} {pixels : Pixels} {capacity : Nat}

/-- Copy just the tile's rows from a premultiplied surface. Invalid keys allocate nothing. -/
def capture (s : Surface) (hp : s.Premul) (side : Nat) (pos : 0 < side) (k : Key) :
    Option (Entry (Grid.ofSurface s side pos) s.get) :=
  let grid := Grid.ofSurface s side pos
  if valid : 0 < grid.width k ∧ 0 < grid.height k then
    let r := grid.rect k
    let blank := FastSolid.image (grid.width k) (grid.height k) Rgba.transparent
    let img := s.copyRows r blank ⟨-r.x0,-r.y0⟩
    some ⟨k, img, valid, by simp [img, blank, grid, FastSolid.image_eq],
      by simp [img, blank, grid, FastSolid.image_eq],
      Surface.copyRows_premul hp (by
        unfold blank
        rw [FastSolid.image_eq]
        exact Image.ofFn_premul _ _ _) _ _, by
        intro x y h
        have inside : s.InB x y := by
          have := (grid.contains k x y).mp h
          unfold Grid.locate at this
          split at this
          · assumption
          · contradiction
        have localHit : blank.InB (x-r.x0) (y-r.y0) := by
          simp only [Grid.rect, GRect.contains] at h
          simp only [blank, FastSolid.image_eq, Surface.InB, r, grid, Grid.rect, Image.ofFn]
          omega
        simp only [img, grid, r, Surface.get_copyRows, Int.sub_neg, Int.sub_add_cancel]
        rw [Buf.ite_pos ⟨localHit,h,inside⟩]⟩
  else none

/-- Bounded newest-first entries. Capacity counts full tile slots even at clipped edges. -/
structure Cache (grid : Grid) (source : Pixels) (slots : Nat) where
  entries : List (Entry grid source)
  bound : entries.length ≤ slots

namespace Cache

/-- Empty state for any capacity, including zero. -/
def empty (grid : Grid) (source : Pixels) (slots : Nat) : Cache grid source slots :=
  ⟨[], Nat.zero_le _⟩

/-- Replace a key, dropping the oldest remaining entry if necessary. -/
def insert (c : Cache g pixels capacity) (tile : Entry g pixels) : Cache g pixels capacity :=
  ⟨(tile :: c.entries.filter fun e => e.key != tile.key).take capacity, by
    rw [List.length_take]
    exact Nat.min_le_left ..⟩

/-- Exact tile-coordinate match. -/
def lookup (c : Cache g pixels capacity) (k : Key) : Option (Entry g pixels) :=
  c.entries.find? fun e => e.key == k

/-- A cache miss and an out-of-bounds request both return none. -/
def read (c : Cache g pixels capacity) (x y : Int) : Option Rgba := do
  let k ← g.locate x y
  let tile ← c.lookup k
  let r := g.rect k
  return tile.image.get (x-r.x0) (y-r.y0)

/-- Carry undamaged tiles into another frame of the same size.
The proof may use an overestimate of damaged pixels. -/
def retain (c : Cache g pixels capacity) (next : Pixels) (keep : Key → Bool)
    (same : ∀ k, keep k = true → ∀ x y, (g.rect k).contains ⟨x,y⟩ → pixels x y = next x y) :
    Cache g next capacity :=
  let transfer (e : Entry g pixels) : Option (Entry g next) :=
    if ok : keep e.key then
      some { e with correct := fun x y h => (e.correct x y h).trans (same e.key ok x y h) }
    else none
  ⟨c.entries.filterMap transfer, Nat.le_trans (List.length_filterMap_le _ _) c.bound⟩

end Cache
end LeanGtk.Tiles

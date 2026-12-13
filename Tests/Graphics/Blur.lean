import LeanGtk.Graphics.Blur
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Box blur and box shadow tests (task 2.7; Plan.md §4.3 R-11)

Seeded property tests of `Blur.blur` (`Graphics/Blur.lean`) on small random masks and radii
`0 … 4`:

* against a **brute-force reference** written independently of the library: images are
  functions on `Int × Int`, each pass sums its `2r + 1` window directly and rounds the exact
  rational mean with `roundHalf` (the library's references carry `@[csimp]`, so comparing the
  compiled `blur` with `blurRef` would compare the fast code with itself);
* range: no blurred value exceeds the input's maximum (a mean of bytes), an all-255 mask stays
  255 in its interior;
* support: the result's rectangle is the input's grown by `r₁ + r₂ + r₃`, every pixel outside
  it is 0;
* radius 0 is the identity; the shadow helpers (`Mask.shift`, `Mask.ofRect`, `Shadow.ofRect`,
  limit refusal).

The theorems are in `LeanGtk.Proofs.Correctness.Blur`.
-/

namespace Tests.Graphics.Blur

open LeanGtk Tests.Kit

/-! ## Brute-force reference -/

/-- One horizontal box pass of radius `r` on an image given as a function. -/
def refH (r : Nat) (f : Int → Int → Nat) : Int → Int → Nat := fun x y =>
  let s := (List.range (2 * r + 1)).foldl (fun s (k : Nat) => s + f (x - r + k) y) 0
  (roundHalf ((s : Rat) / ((2 * r + 1 : Nat) : Rat))).toNat

/-- One vertical box pass of radius `r`. -/
def refV (r : Nat) (f : Int → Int → Nat) : Int → Int → Nat := fun x y =>
  let s := (List.range (2 * r + 1)).foldl (fun s (k : Nat) => s + f x (y - r + k)) 0
  (roundHalf ((s : Rat) / ((2 * r + 1 : Nat) : Rat))).toNat

/-- Materialises an image on a rectangle (so a pass does not recompute its input). -/
def table (x0 y0 : Int) (w h : Nat) (f : Int → Int → Nat) : Array (Array Nat) :=
  (Array.range h).map fun (j : Nat) => (Array.range w).map fun (i : Nat) => f (x0 + i) (y0 + j)

/-- Reads a materialised image (`table`), 0 outside its rectangle. -/
def look (rows : Array (Array Nat)) (x0 y0 : Int) (w h : Nat) (x y : Int) : Nat :=
  if x0 ≤ x ∧ x < x0 + w ∧ y0 ≤ y ∧ y < y0 + h then
    (rows.getD (y - y0).toNat #[]).getD (x - x0).toNat 0
  else 0

/-- The reference blur by three box filters, as a function (each pass tabulated on its grown
rectangle). -/
def refBlur (r₁ r₂ r₃ : Nat) (m : Mask) : Int → Int → Nat :=
  let f0 := fun x y => (m.get x y).toNat
  let step := fun (st : (Int → Int → Nat) × Int × Int × Nat × Nat) (r : Nat) =>
    let (f, x0, y0, w, h) := st
    let th := table (x0 - r) y0 (w + 2 * r) h (refH r f)
    let fh := look th (x0 - r) y0 (w + 2 * r) h
    let tv := table (x0 - r) (y0 - r) (w + 2 * r) (h + 2 * r) (refV r fh)
    (look tv (x0 - r) (y0 - r) (w + 2 * r) (h + 2 * r), x0 - r, y0 - r, w + 2 * r, h + 2 * r)
  ([r₁, r₂, r₃].foldl step (f0, m.x0, m.y0, m.w, m.h)).1

/-! ## Generators -/

/-- Raw material: `[x0, y0, w, h, r₁, r₂, r₃, bytes…]`; sides `0 … 6`, radii `0 … 4`, bytes
often 0 or 255. -/
def genMask : Gen (List Int) := do
  let x0 ← Gen.intRange (-3) 3
  let y0 ← Gen.intRange (-3) 3
  let w ← Gen.natRange 0 6
  let h ← Gen.natRange 0 6
  let rs ← Gen.vector 3 (Gen.intRange 0 4)
  let byte : Gen Int := Gen.frequency (Gen.intRange 0 255)
    [(2, Gen.pure 0), (2, Gen.pure 255), (3, Gen.intRange 0 255)]
  let bs ← Gen.vector (w * h) byte
  return [x0, y0, (w : Int), (h : Int)] ++ rs ++ bs

/-- Decodes `genMask`'s raw material into a mask and three radii (missing bytes are 0). -/
def decode (raw : List Int) : Mask × Nat × Nat × Nat :=
  let g := fun i => raw.getD i 0
  let w := (g 2).toNat % 7
  let h := (g 3).toNat % 7
  let bs := raw.drop 7
  let m := Mask.ofFn (g 0) (g 1) w h fun x y =>
    (bs.getD ((y - g 1).toNat * w + (x - g 0).toNat) 0).toNat.toUInt8
  (m, (g 4).toNat % 5, (g 5).toNat % 5, (g 6).toNat % 5)

/-- The pixels of `m`'s rectangle grown by `g + 1` (one ring past the expected support). -/
def around (m : Mask) (g : Nat) : List (Int × Int) :=
  let n := g + 1
  (List.range (m.h + 2 * n)).flatMap fun (j : Nat) => (List.range (m.w + 2 * n)).map
    fun (i : Nat) => (m.x0 - n + i, m.y0 - n + j)

/-- The largest coverage value of a mask. -/
def maxOf (m : Mask) : Nat := m.data.foldl (fun a b => max a b.toNat) 0

/-! ## Properties -/

/-- The blur equals the brute-force three box filters at every pixel around it. -/
def matchesReference (raw : List Int) : Bool :=
  let (m, r₁, r₂, r₃) := decode raw
  let b := Blur.blur r₁ r₂ r₃ m
  let f := refBlur r₁ r₂ r₃ m
  (around m (r₁ + r₂ + r₃)).all fun (x, y) => (b.get x y).toNat == f x y

/-- Range: no blurred value exceeds the input's maximum. -/
def inRange (raw : List Int) : Bool :=
  let (m, r₁, r₂, r₃) := decode raw
  let b := Blur.blur r₁ r₂ r₃ m
  maxOf b ≤ maxOf m && b.data.size == b.w * b.h

/-- Support: the rectangle grows by `r₁ + r₂ + r₃`; outside it the blur is 0. -/
def support (raw : List Int) : Bool :=
  let (m, r₁, r₂, r₃) := decode raw
  let R := r₁ + r₂ + r₃
  let b := Blur.blur r₁ r₂ r₃ m
  b.bounds == Blur.grow m.bounds R &&
    (around m R).all fun (x, y) =>
      (Blur.grow m.bounds R).contains ⟨x, y⟩ || b.get x y == 0

/-- Radius 0 is the identity. -/
def radiusZero (raw : List Int) : Bool :=
  let (m, _, _, _) := decode raw
  let b := Blur.blur 0 0 0 m
  b.x0 == m.x0 && b.y0 == m.y0 && b.w == m.w && b.h == m.h && b.data == m.data

/-- The fast horizontal and vertical passes against the brute-force passes. -/
def passesMatch (raw : List Int) : Bool :=
  let (m, r, _, _) := decode raw
  let f := fun x y => (m.get x y).toNat
  let h := Blur.hBox r m
  let v := Blur.vBox r m
  (around m r).all fun (x, y) =>
    (h.get x y).toNat == refH r f x y && (v.get x y).toNat == refV r f x y

/-- Seeded properties (shrinking off: the interpreted reference is slow). -/
def props : IO Nat := do
  let mut fails := 0
  let none' := fun (_ : List Int) => ([] : List (List Int))
  fails := fails + (← checkWith "blur equals three brute-force box filters" genMask none'
    matchesReference (trials := 60))
  fails := fails + (← checkWith "single passes equal brute-force passes" genMask none'
    passesMatch (trials := 100))
  fails := fails + (← checkWith "blurred values stay within the input's range" genMask none'
    inRange (trials := 100))
  fails := fails + (← checkWith "zero outside the bounds grown by the radius" genMask none'
    support (trials := 100))
  fails := fails + (← checkWith "radius 0 is the identity" genMask none' radiusZero
    (trials := 100))
  return fails

/-! ## Examples -/

/-- Row `y` of a mask over columns `x0 … x1 - 1`. -/
def row (m : Mask) (y x0 x1 : Int) : List Nat :=
  (List.range (x1 - x0).toNat).map fun (i : Nat) => (m.get (x0 + i) y).toNat

/-- Fixed examples. -/
def examples : IO Nat := do
  let mut fails := 0
  -- One pixel of 255, one horizontal pass of radius 1: 85 = 255/3 on three pixels.
  let dot := Mask.ofRect ⟨0, 0, 1, 1⟩
  fails := fails + (← expect "horizontal pass of a dot: 85 85 85"
    (row (Blur.hBox 1 dot) 0 (-2) 3 == [0, 85, 85, 85, 0]))
  -- Rounding half up of an exact mean: (1 + 0 + 0) / 3 rounds to 0, (2+0+0)/3 to 1.
  let small := Mask.ofFn 0 0 1 1 fun _ _ => 1
  let two := Mask.ofFn 0 0 1 1 fun _ _ => 2
  fails := fails + (← expect "rounded means: 1/3 → 0, 2/3 → 1"
    ((Blur.hBox 1 small).get 0 0 == 0 && (Blur.hBox 1 two).get 0 0 == 1))
  -- A full 20×20 square blurred by radius 6 (box radii 2, 2, 2): 255 where the whole ±6
  -- window is inside, symmetric, 0 beyond the grown bounds.
  let sq := Mask.ofRect ⟨0, 0, 20, 20⟩
  let b := Blur.blurR 6 sq
  fails := fails + (← expect "blurR 6: bounds grown by 6, interior 255, symmetric"
    (b.bounds == ⟨-6, -6, 26, 26⟩ && b.get 9 9 == 255 && b.get 6 13 == 255 &&
      b.get 4 4 < 255 && b.get (-7) 3 == 0 && b.get (-6) 5 == b.get 25 5 &&
      b.get 5 (-6) == b.get 5 25 && b.get 2 7 == b.get 7 2))
  fails := fails + (← expect "radius split adds up"
    ((List.range 40).all fun R =>
      let s := Blur.split R
      s.1 + s.2.1 + s.2.2 == R && s.2.2 ≤ s.2.1 && s.2.1 ≤ s.1 && s.1 ≤ s.2.2 + 1))
  -- The total coverage is (nearly) preserved by a blur: rounding errs by at most 1/2 a pixel
  -- per output pixel and pass.
  let tot := b.total
  fails := fails + (← expect "blurR 6 roughly preserves total coverage"
    (400 * 255 * 99 ≤ tot * 100 && tot * 100 ≤ 400 * 255 * 101))
  -- Shift and shadows.
  let sh := (Mask.ofRect ⟨1, 2, 3, 4⟩).shift 5 (-1)
  fails := fails + (← expect "shift moves the mask"
    (sh.get 6 1 == 255 && sh.get 1 2 == 0 && sh.bounds == ⟨6, 1, 8, 3⟩))
  let s : Shadow := { dx := 2, dy := 3, radius := 3, color := Rgba.transparent }
  let lim : Limits := Limits.default
  fails := fails + (← expect "Shadow.ofRect: blurred, moved, coloured"
    (match s.ofRect lim ⟨0, 0, 4, 4⟩ with
     | .ok (m, c) => c == Rgba.transparent && m.bounds == ⟨-1, 0, 9, 10⟩ &&
         m.get 3 4 == (Blur.blurR 3 (Mask.ofRect ⟨0, 0, 4, 4⟩)).get 1 1
     | .error _ => false))
  fails := fails + (← expect "Shadow.ofRect refuses a side over the limit"
    (match s.ofRect { lim with side := 9 } ⟨0, 0, 4, 4⟩ with
     | .ok _ => false
     | .error e => e == .limitExceeded .side 10 9))
  -- An empty mask blurs to zeros on its grown rectangle.
  let e := Blur.blur 1 2 3 Mask.empty
  fails := fails + (← expect "empty mask: grown by 6 in each direction, all zero"
    (e.w == 12 && e.h == 12 && e.data.size == 144 && maxOf e == 0))
  return fails

/-- The box blur suite. -/
def suite : Suite where
  name := "graphics.blur"
  run := do
    return (← props) + (← examples)

end Tests.Graphics.Blur

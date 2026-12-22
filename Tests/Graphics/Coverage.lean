import LeanGtk.Graphics.Coverage
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Coverage specification tests (task 2.2; Plan.md §4.3 R-7)

Seeded property tests of the coverage specification `Raster.Coverage.spec`
(`Graphics/Coverage.lean`) on small pixel grids:

* against a **brute-force reference** written independently: per sample line, the exact
  rational crossing of every edge (rounded down to a subpixel), sorted, swept into inside
  intervals with the running winding number, intersected with each pixel; the exact lengths
  and the rounded byte (`roundHalf` of the mean) must be equal;
* against the **unrounded** crossings: each exact length is within the number of crossings of
  the exact rational length;
* pixel-aligned rectangles (both orientations, both rules, random clips): 255 inside, 0
  outside; half-pixel edges give 128;
* whole-pixel translation; tilings (a fan of triangles around an interior point) whose areas
  add up to full pixels, with the `DisjointOn` hypothesis checked; rounding of sums;
* even-odd against non-zero on self-overlapping shapes (pentagram, overlapping squares).

The theorems are in `LeanGtk.Proofs.Correctness.CoverageSpec`.
-/

namespace Tests.Graphics.Coverage

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Coverage Tests.Kit

/-- The fill rule coded by an integer (even: non-zero). -/
def ruleOf (i : Int) : FillRule := if i % 2 == 0 then .nonzero else .evenOdd

/-- Vertices from a flat list of coordinates (pairs; a trailing odd entry is dropped). -/
def ptsOf : List Int → List FPt
  | x :: y :: rest => ⟨x, y⟩ :: ptsOf rest
  | _ => []

/-- The closed polygon through the vertices coded by `xs`. -/
def polyOf (xs : List Int) : Array Edge := polygonEdges (ptsOf xs).toArray

/-- A point in subpixel units from pixel coordinates. -/
def px (x y : Int) : FPt := ⟨x * 256, y * 256⟩

/-- The closed polygon through pixel points. -/
def polyPx (pts : List (Int × Int)) : Array Edge :=
  polygonEdges (pts.map fun (x, y) => px x y).toArray

/-! ## Brute-force reference -/

/-- Crossings `(x, winding)` of the edges with line `ys`: the exact rational `x`, or (when
`floor`) that `x` rounded down to a whole subpixel. -/
def refCrossings (es : Array Edge) (ys : Int) (floor : Bool) : List (Rat × Int) :=
  es.toList.filterMap fun e =>
    if e.y0 ≤ ys ∧ ys < e.y1 then
      let q : Rat := (e.x0 : Rat) + ((ys - e.y0 : Int) : Rat) * ((e.x1 - e.x0 : Int) : Rat) /
        ((e.y1 - e.y0 : Int) : Rat)
      some (if floor then ((q.floor : Int) : Rat) else q, e.wind)
    else none

/-- Inside intervals of a line: sweep the sorted crossings with the running winding. -/
def refIntervals (rule : FillRule) (cs : List (Rat × Int)) : List (Rat × Rat) :=
  let sorted := cs.mergeSort (fun a b => decide (a.1 ≤ b.1))
  let r := sorted.foldl (fun (st : Int × Option Rat × List (Rat × Rat)) c =>
    let (wn, prev, acc) := st
    let acc := match prev with
      | some p => if inside rule wn then (p, c.1) :: acc else acc
      | none => acc
    (wn + c.2, some c.1, acc)) (0, none, [])
  r.2.2

/-- Length of `[a, b) ∩ [lo, hi)`. -/
def overlap (a b lo hi : Rat) : Rat :=
  let l := max a lo
  let h := min b hi
  if l < h then h - l else 0

/-- Reference length of the inside set of line `ys` within pixel column `x`. -/
def refLen (ivs : List (Rat × Rat)) (x : Int) : Rat :=
  ivs.foldl (fun s iv =>
    s + overlap iv.1 iv.2 ((x * 256 : Int) : Rat) ((x * 256 + 256 : Int) : Rat)) 0

/-- Absolute value of a rational. -/
def absQ (q : Rat) : Rat := if q < 0 then -q else q

/-- The pixel grid the properties look at: `[-1, 6) × [-1, 6)`. -/
def grid : List (Int × Int) :=
  (List.range 7).flatMap fun (j : Nat) => (List.range 7).map fun (i : Nat) =>
    ((i : Int) - 1, (j : Int) - 1)

/-! ## Generators -/

/-- Raw material: `[rule, vSamples, x₀, y₀, x₁, y₁, …]`, 3 to 7 vertices inside
`[0, 5·256]²` subpixels (often on whole or half pixels, to hit ties and shared vertices). -/
def genPoly : Gen (List Int) := do
  let rule ← Gen.int 1
  let vs ← Gen.frequency (Gen.pure 4)
    [(3, Gen.pure 4), (2, Gen.natRange 0 6), (1, Gen.natRange 7 20)]
  let n ← Gen.natRange 3 7
  let coord : Gen Int := Gen.frequency (Gen.intRange 0 1280)
    [(3, Gen.intRange 0 1280), (1, do let k ← Gen.intRange 0 10; return k * 128)]
  let cs ← Gen.vector (2 * n) coord
  return rule :: (vs : Int) :: cs

/-- Decodes `genPoly`'s raw material. -/
def decode (raw : List Int) : FillRule × Config × Array Edge :=
  (ruleOf (raw.getD 0 0), { vSamples := (raw.getD 1 4).toNat }, polyOf (raw.drop 2))

/-! ## Properties -/

/-- Every exact length, and every byte, equals the brute-force reference (crossings rounded
down). -/
def matchesReference (raw : List Int) : Bool :=
  let (rule, cfg, es) := decode raw
  let S := cfg.samples
  let clip : IRect := ⟨-10, -10, 10, 10⟩
  grid.all fun (x, y) =>
    let lens := (List.range S).map fun j =>
      let ys := sampleY S y j
      (lineLen es rule ys x, refLen (refIntervals rule (refCrossings es ys true)) x)
    let tot : Rat := lens.foldl (fun s p => s + p.2) 0
    lens.all (fun p => decide ((p.1 : Rat) = p.2)) &&
      (spec es rule clip cfg x y).toNat ==
        (roundHalf (255 * tot / (256 * (S : Rat)))).toNat

/-- Each exact length is within (number of crossings) subpixels of the length computed with
the unrounded rational crossings. -/
def nearExact (raw : List Int) : Bool :=
  let (rule, cfg, es) := decode raw
  let S := cfg.samples
  grid.all fun (x, y) =>
    (List.range S).all fun j =>
      let ys := sampleY S y j
      let cs := refCrossings es ys false
      let d := (lineLen es rule ys x : Rat) - refLen (refIntervals rule cs) x
      decide (absQ d ≤ (cs.length : Rat))

/-- Translating by whole pixels translates the coverage. -/
def translates (raw : List Int) : Bool :=
  let (rule, cfg, es) := decode raw
  let dx := raw.getD 2 0 % 7 - 3
  let dy := raw.getD 3 0 % 5 - 2
  let clip : IRect := ⟨0, -1, 5, 4⟩
  let es' := translateEdges es dx dy
  let clip' := clip.translate ⟨dx, dy⟩
  grid.all fun (x, y) => spec es' rule clip' cfg (x + dx) (y + dy) == spec es rule clip cfg x y

/-- Raw material for a rectangle: `[rule, rev, vSamples, x0, y0, w, h, cx0, cy0, cx1, cy1]`. -/
def genRect : Gen (List Int) := do
  let a ← Gen.vector 3 (Gen.intRange 0 20)
  let b ← Gen.vector 2 (Gen.intRange (-2) 4)
  let c ← Gen.vector 2 (Gen.intRange 1 4)
  let d ← Gen.vector 4 (Gen.intRange (-2) 7)
  return a ++ b ++ c ++ d

/-- A pixel-aligned rectangle covers exactly its pixels (inside the clip). -/
def rectExact (raw : List Int) : Bool :=
  let g := fun i => raw.getD i 1
  let rule := ruleOf (g 0)
  let rev := g 1 % 2 == 1
  let cfg : Config := { vSamples := (g 2).toNat }
  let w := max 1 (g 5)
  let h := max 1 (g 6)
  let r : IRect := ⟨g 3, g 4, g 3 + w, g 4 + h⟩
  let clip : IRect := ⟨g 7, g 8, g 9, g 10⟩
  let es := rectEdges r rev
  grid.all fun (x, y) =>
    spec es rule clip cfg x y ==
      (if clip.contains ⟨x, y⟩ ∧ r.contains ⟨x, y⟩ then 255 else 0)

/-- Raw material for a tiling: `[vSamples, px, py]`, an interior point of the 4 × 4 square. -/
def genFan : Gen (List Int) := do
  let vs ← Gen.natRange 0 17
  let p ← Gen.vector 2 (Gen.intRange 1 1023)
  return (vs : Int) :: p

/-- The four triangles from the corners of `[0, 4)²` (pixels) to the point `p`, clockwise. -/
def fan (p : FPt) : List (Array Edge) :=
  let c := [px 0 0, px 4 0, px 4 4, px 0 4]
  (List.range 4).map fun i =>
    polygonEdges #[c.getD i ⟨0, 0⟩, c.getD ((i + 1) % 4) ⟨0, 0⟩, p]

/-- `DisjointOn` checked at every cell of the line where a winding can change and around it
(windings are constant between crossings). -/
def disjointOnB (es₁ es₂ : Array Edge) (ys : Int) : Bool :=
  let us := (es₁ ++ es₂).toList.flatMap fun e => [e.xAt ys - 1, e.xAt ys, e.xAt ys + 1]
  lineWinding es₁ ys == 0 && lineWinding es₂ ys == 0 &&
    (-10000 :: us).all fun u => winding es₁ ys u == 0 || winding es₂ ys u == 0

/-- A fan of triangles tiles the square: on every sample line the pieces are pairwise
disjoint (`DisjointOn`), their areas add up to the full pixel inside the square and to 0
outside, and their union has coverage exactly 255 / 0, under both rules. -/
def fanTiles (raw : List Int) : Bool :=
  let cfg : Config := { vSamples := (raw.getD 0 4).toNat }
  let S := cfg.samples
  let p : FPt := ⟨raw.getD 1 512, raw.getD 2 512⟩
  let ts := fan p
  let union := ts.foldl (· ++ ·) #[]
  let clip : IRect := ⟨-5, -5, 10, 10⟩
  let sq : IRect := ⟨0, 0, 4, 4⟩
  let disjoint := (List.range 6).all fun yy =>
    (List.range S).all fun j =>
      let ys := sampleY S ((yy : Int) - 1) j
      (List.range 4).all fun a => (List.range 4).all fun b =>
        a ≥ b || disjointOnB (ts.getD a #[]) (ts.getD b #[]) ys
  disjoint && grid.all fun (x, y) =>
    let tot := ts.foldl (fun s t => s + area t .nonzero cfg x y) 0
    let full := if sq.contains ⟨x, y⟩ then 256 * S else 0
    tot == full &&
      spec union .nonzero clip cfg x y == (if sq.contains ⟨x, y⟩ then 255 else 0) &&
      spec union .evenOdd clip cfg x y == (if sq.contains ⟨x, y⟩ then 255 else 0)

/-- Raw material for rounding: `[vSamples, a₁, a₂]`. -/
def genSum : Gen (List Int) := do
  let vs ← Gen.natRange 0 17
  let a ← Gen.vector 2 (Gen.intRange 0 4096)
  return (vs : Int) :: a

/-- The byte of a sum of areas (`≤ 256·S`) is within 1 of the sum of the bytes, and every
byte is the rounded mean. -/
def sumRounds (raw : List Int) : Bool :=
  let S := ({ vSamples := (raw.getD 0 4).toNat } : Config).samples
  let a₁ := (raw.getD 1 0).toNat % (256 * S + 1)
  let a₂ := (raw.getD 2 0).toNat % (256 * S + 1 - a₁)
  let b := fun (a : Nat) => (covByte S a).toNat
  b (a₁ + a₂) ≤ b a₁ + b a₂ + 1 && b a₁ + b a₂ ≤ b (a₁ + a₂) + 1 &&
    ([a₁, a₂, a₁ + a₂].all fun a =>
      (b a : Int) == roundHalf (255 * (a : Rat) / (256 * (S : Rat))))

/-- Seeded properties. -/
def props : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "coverage equals the brute-force reference" genPoly matchesReference
    (trials := 40))
  fails := fails + (← check "exact lengths within #crossings of the rational lengths" genPoly
    nearExact (trials := 40))
  fails := fails + (← check "whole-pixel translation" genPoly translates (trials := 30))
  fails := fails + (← check "pixel-aligned rectangles: 255 inside, 0 outside" genRect rectExact
    (trials := 60))
  fails := fails + (← check "a fan of triangles tiles the square exactly" genFan fanTiles
    (trials := 20))
  fails := fails + (← check "rounding of a sum of areas" genSum sumRounds (trials := 300))
  return fails

/-! ## Examples -/

/-- The coverage of `es` over `[x0, x1) × [y0, y1)` row by row (default configuration). -/
def cov (es : Array Edge) (rule : FillRule) (x0 y0 x1 y1 : Int) : List (List Nat) :=
  let clip : IRect := ⟨-100, -100, 100, 100⟩
  (List.range (y1 - y0).toNat).map fun (j : Nat) => (List.range (x1 - x0).toNat).map
    fun (i : Nat) => (spec es rule clip {} (x0 + i) (y0 + j)).toNat

/-- Fixed examples. -/
def examples : IO Nat := do
  let mut fails := 0
  let big : IRect := ⟨-100, -100, 100, 100⟩
  -- A pentagram: the centre has winding number 2 (inside for non-zero, outside for even-odd);
  -- a point of a branch has winding 1 (inside for both).
  let star := polyPx [(10, 1), (13, 18), (1, 7), (19, 7), (6, 18)]
  fails := fails + (← expect "pentagram centre: non-zero 255, even-odd 0"
    (spec star .nonzero big {} 10 10 == 255 && spec star .evenOdd big {} 10 10 == 0))
  fails := fails + (← expect "pentagram branch: inside under both rules"
    (spec star .nonzero big {} 9 6 == 255 && spec star .evenOdd big {} 9 6 == 255))
  -- Two overlapping squares, same orientation: the overlap has winding 2.
  let sq1 := polyPx [(0, 0), (4, 0), (4, 4), (0, 4)]
  let sq2 := polyPx [(2, 2), (6, 2), (6, 6), (2, 6)]
  fails := fails + (← expect "overlapping squares: non-zero fills the overlap, even-odd empties it"
    (spec (sq1 ++ sq2) .nonzero big {} 3 3 == 255 && spec (sq1 ++ sq2) .evenOdd big {} 3 3 == 0 &&
      spec (sq1 ++ sq2) .evenOdd big {} 1 1 == 255 && spec (sq1 ++ sq2) .evenOdd big {} 5 5 == 255))
  -- Opposite orientation: the overlap has winding 0 under both rules.
  let sq2r := polyPx [(2, 2), (2, 6), (6, 6), (6, 2)]
  fails := fails + (← expect "opposite squares: the overlap is a hole under both rules"
    (spec (sq1 ++ sq2r) .nonzero big {} 3 3 == 0 && spec (sq1 ++ sq2r) .evenOdd big {} 3 3 == 0 &&
      spec (sq1 ++ sq2r) .nonzero big {} 1 1 == 255))
  -- A rectangle from x = 0.5 px to 2.5 px: half pixels at the ends (128 = round(255/2)).
  let half := polygonEdges #[⟨128, 0⟩, ⟨640, 0⟩, ⟨640, 256⟩, ⟨128, 256⟩]
  fails := fails + (← expect "half-pixel rectangle: 128, 255, 128"
    (cov half .nonzero (-1) 0 4 1 == [[0, 128, 255, 128, 0]]))
  -- Triangle (0,0),(10,0),(0,10): area 50 px² within 1% (safe-pdf's check).
  let tri := polyPx [(0, 0), (10, 0), (0, 10)]
  let tot := (cov tri .nonzero 0 0 10 10).foldl (fun s r => s + r.foldl (· + ·) 0) 0
  fails := fails + (← expect "triangle area within 1%"
    (50 * 255 * 99 ≤ tot * 100 && tot * 100 ≤ 50 * 255 * 101))
  -- The flattener's rectangle is `rectEdges`.
  fails := fails + (← expect "flattened Path.rect is rectEdges"
    (flattenPath {} big Aff.id (Path.rect 1 2 3 4) == rectEdges ⟨1, 2, 4, 6⟩ false))
  -- The clip: nothing outside it.
  fails := fails + (← expect "coverage is 0 outside the clip"
    (spec sq1 .nonzero ⟨0, 0, 2, 2⟩ {} 2 1 == 0 && spec sq1 .nonzero ⟨0, 0, 2, 2⟩ {} 1 1 == 255))
  -- Open edge sets: nothing is painted right of the last crossing.
  let open1 : Array Edge := #[⟨256, 0, 256, 256, 1⟩]
  fails := fails + (← expect "an unclosed edge paints nothing"
    ((cov open1 .nonzero (-1) 0 4 1) == [[0, 0, 0, 0, 0]]))
  -- Sample lines: S = vSamples clamped to 1 … 16, all inside the pixel row.
  fails := fails + (← expect "sample counts and sample lines"
    (({ vSamples := 0 } : Config).samples == 1 && ({ vSamples := 40 } : Config).samples == 16 &&
      (List.range 16).all fun s => (List.range (s + 1)).all fun j =>
        let ys := sampleY (s + 1) 3 j
        768 ≤ ys && ys < 1024))
  -- Masks.
  let m := specMask sq1 .nonzero big {} ⟨-1, -1, 5, 5⟩
  fails := fails + (← expect "specMask: size, reads, total"
    (m.w == 6 && m.h == 6 && m.data.size == 36 && m.get 0 0 == 255 && m.get 4 4 == 0 &&
      m.get (-2) 0 == 0 && m.get 7 7 == 0 && m.total == 16 * 255 &&
      m.getIdx 1 1 (by decide) (by decide) == 255))
  fails := fails + (← expect "Mask.ofFn reads back"
    (let g := fun (x y : Int) => (x * 10 + y).toNat.toUInt8
     let m := Mask.ofFn 2 3 4 5 g
     (List.range 4).all fun i => (List.range 5).all fun j =>
       m.get (2 + i) (3 + j) == g (2 + i) (3 + j)))
  return fails

/-- The coverage specification suite. -/
def suite : Suite where
  name := "graphics.coverage"
  run := do
    return (← props) + (← examples)

end Tests.Graphics.Coverage

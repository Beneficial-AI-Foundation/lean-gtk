import LeanGtk.Graphics.Clip
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Clip tests (task 2.6; Plan.md §4.3 R-0, R-1)

Seeded property tests of `LeanGtk.Clip` (`Graphics/Clip.lean`) on random clip trees (rectangle
clips, possibly empty or inverted; mask clips with bytes biased towards 0 and 255; smart and
raw intersections, depth ≤ 3) over the pixel grid `[-6, 12)²`:

* coverage equals an independent reference (explicit comparisons, direct buffer reads, and
  safe-pdf's product formula `(a·b + 127) / 255`);
* range ≤ 255; commutativity; monotonicity (`cov (c ∩ d) ≤ cov c, cov d`);
* rect ∩ rect against the geometry (smart and raw intersections);
* a rectangle containing the bounds is the identity (both sides);
* confinement: coverage 0 outside `bounds`; `bounds (c ∩ d) = bounds c ∩ bounds d`;
* associativity within 1 (also on three overlapping soft masks, where exact associativity is
  refuted), exact where a coverage is 0 or 255 and for rectangle-only clips;
* `applyMask`: every byte is the product, and the result lies in `m.bounds ∩ c.bounds`.

The theorems are next to the code, in `LeanGtk.Graphics.Clip`.
-/

namespace Tests.Graphics.Clip

open LeanGtk LeanGtk.Clip Tests.Kit

/-- The pixel grid the properties look at: `[-6, 12)²`. -/
def grid : List (Int × Int) :=
  (List.range 18).flatMap fun (j : Nat) => (List.range 18).map fun (i : Nat) =>
    ((i : Int) - 6, (j : Int) - 6)

/-- A pseudo-random mask byte, `0` or `255` about 30 % of the time. -/
def byteOf (s : Int) (i : Nat) : UInt8 :=
  let v := (s * 7919 + (i : Int) * 104729 + 13) % 1024
  if v < 150 then 0 else if v < 300 then 255 else UInt8.ofNat (v.toNat % 256)

/-- A mask from raw material: origin `(x0, y0)`, sides `1 … 8`, bytes from seed `s`. -/
def maskOf (x0 y0 w h s : Int) : Mask :=
  let w' := (w % 8).toNat + 1
  let h' := (h % 8).toNat + 1
  Mask.ofFn x0 y0 w' h' fun x y => byteOf s ((y - y0) * w' + (x - x0)).toNat

/-- A rectangle from four raw integers (possibly empty or inverted). -/
def rectOf (xs : List Int) : IRect := ⟨xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0⟩

/-- Decodes a clip tree from raw material (depth ≤ `fuel`); returns the unread rest.
Tags: `0` rectangle, `1` mask, `2` smart intersection `∩`, `3` raw product `both`. When
`hard` is set, masks are replaced by rectangles. -/
def decodeClip (hard : Bool) : Nat → List Int → Clip × List Int
  | 0, xs => (.rect (rectOf xs), xs.drop 4)
  | _ + 1, [] => decodeClip hard 0 []
  | fuel + 1, t :: xs =>
    match (t % 4).toNat with
    | 0 => (.rect (rectOf xs), xs.drop 4)
    | 1 =>
      if hard then (.rect (rectOf xs), xs.drop 4)
      else (.mask (maskOf (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) (xs.getD 4 0)),
        xs.drop 5)
    | 2 =>
      let (a, r1) := decodeClip hard fuel xs
      let (b, r2) := decodeClip hard fuel r1
      (a ∩ b, r2)
    | _ =>
      let (a, r1) := decodeClip hard fuel xs
      let (b, r2) := decodeClip hard fuel r1
      (.both a b, r2)

/-- Three clips from one list of raw material. -/
def three (hard : Bool) (raw : List Int) : Clip × Clip × Clip :=
  let (a, r1) := decodeClip hard 3 raw
  let (b, r2) := decodeClip hard 3 r1
  let (c, _) := decodeClip hard 3 r2
  (a, b, c)

/-- Three overlapping mask clips (origins in `[0, 2]`, sides `5 … 8`), so that soft pixels of
all three meet: material for the associativity estimate. -/
def threeMasks (raw : List Int) : Clip × Clip × Clip :=
  let mk := fun (k : Nat) => Clip.mask (maskOf (raw.getD k 0 % 3) (raw.getD (k + 1) 0 % 3)
    (4 + raw.getD (k + 2) 0 % 4) (4 + raw.getD (k + 3) 0 % 4) (raw.getD (k + 4) 0))
  (mk 0, mk 5, mk 10)

/-- Raw material for `threeMasks`: 15 integers. -/
def genMasks : Gen (List Int) := Gen.vector 15 (Gen.intRange 0 1000)

/-- Raw material: 90 integers in `[-4, 9]`. -/
def genRaw : Gen (List Int) := Gen.vector 90 (Gen.intRange (-4) 9)

/-! ## Independent reference -/

/-- Reference coverage: explicit comparisons, direct buffer reads, and safe-pdf's product
`(a·b + 127) / 255`. -/
def covRef : Clip → Int → Int → Nat
  | .rect r, x, y => if r.x0 ≤ x && x < r.x1 && r.y0 ≤ y && y < r.y1 then 255 else 0
  | .mask m, x, y =>
    if m.x0 ≤ x && x < m.x0 + m.w && m.y0 ≤ y && y < m.y0 + m.h then
      (m.data[((y - m.y0) * m.w + (x - m.x0)).toNat]?.getD 0).toNat
    else 0
  | .both a b, x, y => (covRef a x y * covRef b x y + 127) / 255

/-! ## Properties -/

/-- Coverage equals the reference and is at most 255. -/
def matchesRef (raw : List Int) : Bool :=
  let (a, b, _) := three false raw
  let c := a ∩ b
  grid.all fun (x, y) => c.cov x y == covRef c x y && c.cov x y ≤ 255 &&
    a.cov x y == covRef a x y

/-- Commutative and monotone. -/
def commMono (raw : List Int) : Bool :=
  let (a, b, _) := three false raw
  grid.all fun (x, y) =>
    (a ∩ b).cov x y == (b ∩ a).cov x y && (a ∩ b).cov x y ≤ a.cov x y &&
      (a ∩ b).cov x y ≤ b.cov x y

/-- Rect ∩ rect is the geometric intersection (smart: structurally; raw: by coverage). -/
def rectRect (raw : List Int) : Bool :=
  let r := rectOf raw
  let s := rectOf (raw.drop 4)
  let geo := fun (x y : Int) =>
    if r.x0 ≤ x && x < r.x1 && r.y0 ≤ y && y < r.y1 &&
       s.x0 ≤ x && x < s.x1 && s.y0 ≤ y && y < s.y1 then 255 else 0
  (match Clip.rect r ∩ Clip.rect s with
   | .rect t => t == r ∩ s
   | _ => false) &&
  grid.all fun (x, y) =>
    (Clip.rect r ∩ Clip.rect s).cov x y == geo x y &&
      (Clip.both (.rect r) (.rect s)).cov x y == geo x y &&
      (Clip.rect (r ∩ s)).cov x y == geo x y

/-- A rectangle containing the bounds is the identity; any rectangle is the identity inside
and 0 outside. -/
def fullIdentity (raw : List Int) : Bool :=
  let (a, _, _) := three false raw
  let big : IRect := ⟨-20, -20, 30, 30⟩
  let r := rectOf (raw.drop 60)
  grid.all fun (x, y) =>
    (Clip.rect big ∩ a).cov x y == a.cov x y && (a ∩ Clip.rect big).cov x y == a.cov x y &&
      (Clip.rect a.bounds ∩ a).cov x y == a.cov x y &&
      (Clip.rect r ∩ a).cov x y == (if r.contains ⟨x, y⟩ then a.cov x y else 0)

/-- Confinement: coverage 0 outside the bounds; the bounds of an intersection are the
intersection of the bounds, in normal form. -/
def confined (raw : List Int) : Bool :=
  let (a, b, _) := three false raw
  let c := a ∩ b
  c.bounds == a.bounds ∩ b.bounds &&
  (decide (c.bounds.IsEmpty) → c.bounds == GRect.empty) &&
  grid.all fun (x, y) =>
    (c.bounds.contains ⟨x, y⟩ || c.cov x y == 0) && (a.bounds.contains ⟨x, y⟩ || a.cov x y == 0)

/-- Associativity: within 1 everywhere; exact where one coverage is 0 or 255. -/
def assocNear (raw : List Int) : Bool :=
  let (a, b, c) := three false raw
  grid.all fun (x, y) =>
    let l := (a ∩ b ∩ c).cov x y
    let r := (a ∩ (b ∩ c)).cov x y
    let hv := fun (v : Nat) => v == 0 || v == 255
    l ≤ r + 1 && r ≤ l + 1 &&
      (!(hv (a.cov x y) || hv (b.cov x y) || hv (c.cov x y)) || l == r)

/-- `assocNear` on three overlapping soft masks. -/
def assocMasks (raw : List Int) : Bool :=
  let (a, b, c) := threeMasks raw
  grid.all fun (x, y) =>
    let l := (a ∩ b ∩ c).cov x y
    let r := (a ∩ (b ∩ c)).cov x y
    l ≤ r + 1 && r ≤ l + 1

/-- Rectangle-only clips are hard and associate exactly. -/
def assocHard (raw : List Int) : Bool :=
  let (a, b, c) := three true raw
  grid.all fun (x, y) =>
    let v := (a ∩ b ∩ c).cov x y
    (v == 0 || v == 255) && v == (a ∩ (b ∩ c)).cov x y

/-- `applyMask`: each byte is the product; the result lies in `m.bounds ∩ c.bounds`. -/
def applies (raw : List Int) : Bool :=
  let (c, _, _) := three false raw
  let m := maskOf (raw.getD 70 0) (raw.getD 71 0) (raw.getD 72 0) (raw.getD 73 0) (raw.getD 74 0)
  let cm := c.applyMask m
  let rb := m.bounds ∩ c.bounds
  cm.data.size == cm.w * cm.h &&
  grid.all fun (x, y) =>
    (cm.get x y).toNat == covMul (m.get x y).toNat (c.cov x y) &&
      (!(cm.bounds.contains ⟨x, y⟩) || rb.contains ⟨x, y⟩)

/-- Property checks. -/
def props : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "clip coverage equals the reference, ≤ 255" genRaw matchesRef
    (trials := 60))
  fails := fails + (← check "intersection is commutative and monotone" genRaw commMono
    (trials := 60))
  fails := fails + (← check "rect ∩ rect is the geometric intersection" genRaw rectRect
    (trials := 100))
  fails := fails + (← check "full clip is the identity" genRaw fullIdentity (trials := 60))
  fails := fails + (← check "confinement and bounds of an intersection" genRaw confined
    (trials := 60))
  fails := fails + (← check "associativity within 1, exact on hard pixels" genRaw assocNear
    (trials := 60))
  fails := fails + (← check "associativity within 1 on overlapping soft masks" genMasks
    assocMasks (trials := 60))
  fails := fails + (← check "rectangle-only clips associate exactly" genRaw assocHard
    (trials := 60))
  fails := fails + (← check "applyMask multiplies by the clip" genRaw applies (trials := 60))
  return fails

/-! ## Examples -/

/-- Fixed examples. -/
def examples : IO Nat := do
  let mut fails := 0
  let vals := (List.range 16).map (· * 17)
  fails := fails + (← expect "covMul: 0 absorbs, 255 is the unit, product ≤ factors"
    ((List.range 256).all fun a => covMul a 255 == a && covMul 255 a == a && covMul a 0 == 0 &&
      covMul 0 a == 0 && (List.range 256).all fun b => covMul a b ≤ a && covMul a b ≤ b))
  fails := fails + (← expect "covMul 128 128 = 64; covMul 1 128 = 1 (round half up of 0.502)"
    (covMul 128 128 == 64 && covMul 1 128 == 1 && covMul 1 127 == 0))
  fails := fails + (← expect "associativity is not exact: (1·128)·128 = 1, 1·(128·128) = 0"
    (covMul (covMul 1 128) 128 == 1 && covMul 1 (covMul 128 128) == 0))
  fails := fails + (← expect "associativity within 1 on a 16³ value grid"
    (vals.all fun a => vals.all fun b => vals.all fun c =>
      let l := covMul (covMul a b) c
      let r := covMul a (covMul b c)
      l ≤ r + 1 && r ≤ l + 1))
  let r1 : IRect := ⟨0, 0, 4, 4⟩
  let r2 : IRect := ⟨2, 2, 6, 6⟩
  fails := fails + (← expect "rect ∩ rect: overlapping squares"
    (match Clip.rect r1 ∩ Clip.rect r2 with
     | .rect t => t == ⟨2, 2, 4, 4⟩
     | _ => false))
  fails := fails + (← expect "rect ∩ rect: disjoint squares give the empty rectangle"
    (match Clip.rect r1 ∩ Clip.rect ⟨5, 5, 7, 7⟩ with
     | .rect t => t == GRect.empty
     | _ => false))
  let m := Mask.ofFn 1 1 2 2 fun x y => if x == 1 && y == 1 then 128 else 255
  let c := Clip.mask m ∩ Clip.rect ⟨0, 0, 2, 3⟩
  fails := fails + (← expect "mask ∩ rect: coverage, bounds"
    (c.cov 1 1 == 128 && c.cov 1 2 == 255 && c.cov 2 1 == 0 && c.cov 0 0 == 0 &&
      c.bounds == ⟨1, 1, 2, 3⟩))
  let half := Clip.mask (Mask.ofFn 0 0 1 1 fun _ _ => 128)
  fails := fails + (← expect "mask ∩ mask: 128 ∩ 128 = 64"
    ((half ∩ half).cov 0 0 == 64 && (half ∩ half).cov 1 0 == 0))
  let cm := c.applyMask (Mask.ofFn 0 0 3 3 fun _ _ => 200)
  fails := fails + (← expect "applyMask: shape and bytes"
    (cm.x0 == 1 && cm.y0 == 1 && cm.w == 1 && cm.h == 2 && cm.get 1 1 == 100 &&
      cm.get 1 2 == 200 && cm.get 0 0 == 0))
  return fails

/-- The clip suite. -/
def suite : Suite where
  name := "graphics.clip"
  run := do
    return (← props) + (← examples)

end Tests.Graphics.Clip

import LeanGtk.Graphics.Image
import LeanGtk.Graphics.Paint
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Image sampling and paint tests (task 2.5, R-8)

Seeded property tests of the compiled code against its definitions and independent
references: nearest scaling against `img[x / k, y / k]` (also outside the image), the
letterbox mapping on random sizes against a box computed separately (every output pixel is
one in-range source pixel or the border, the box is inside the target and keeps the aspect
ratio), bilinear interpolation on random taps (between the minimum and maximum of the taps,
equal to the weighted mean, premultiplied), and gradients (exact stop colours at stop
positions, monotone ramps, padding beyond the ends, `ramp16 = round rampQ` on random stops).
The theorems are in `LeanGtk.Proofs.Correctness.Sampling`.
-/

namespace Tests.Graphics.Sampling

open LeanGtk Tests.Kit

/-- A premultiplied colour from four numbers (alpha `a % 256`, channels reduced modulo
`alpha + 1`). -/
def mkColour (r g b a : Nat) : Rgba :=
  let a := a % 256
  match Rgba.mk? (UInt8.ofNat (r % (a + 1))) (UInt8.ofNat (g % (a + 1)))
      (UInt8.ofNat (b % (a + 1))) (UInt8.ofNat a) with
  | some c => c
  | none => Rgba.transparent

/-- A colour from one seed; opaque and transparent a quarter of the time each. -/
def colourOf (n : Nat) : Rgba :=
  let a := match n % 4 with
    | 0 => 255
    | 1 => 0
    | _ => (n / 4) % 256
  mkColour (n / 7) (n / 131) (n / 2311) a

/-- A recognisable `w × h` image: pixel `(x, y)` is `colourOf ((x·37 + y·101 + seed)·7919)`. -/
def pattern (w h seed : Nat) : Image :=
  Image.ofFn w h fun x y => colourOf ((x * 37 + y * 101 + seed) * 7919)

/-- The channels of a colour as numbers. -/
def chans (c : Rgba) : List Nat := [c.r.toNat, c.g.toNat, c.b.toNat, c.a.toNat]

/-- Integers `lo … hi - 1`. -/
def irange (lo hi : Int) : List Int := (List.range (hi - lo).toNat).map fun (i : Nat) => lo + (i : Int)

/-! ## Nearest neighbour -/

/-- `(w, h, k, seed)`. -/
abbrev NearestCase := Nat × Nat × Nat × Nat

/-- `scaleNearest k img` has size `k·w × k·h` and `[x, y] = img[x / k, y / k]` on a window
reaching three pixels past every side. -/
def nearestOk (c : NearestCase) : Bool :=
  let (w, h, k, seed) := c
  let k := k + 1
  let img := pattern w h seed
  match Image.scaleNearest Limits.default k img with
  | .error _ => false
  | .ok s =>
    s.w == k * w && s.h == k * h &&
      (irange (-3) (k * w + 3)).all fun x => (irange (-3) (k * h + 3)).all fun y =>
        s.get x y == img.get (x / k) (y / k)

/-- Nearest scaling past the side limit is refused. -/
def nearestLimitOk : Bool :=
  let lim := { Limits.default with side := 10 }
  (match Image.scaleNearest lim 3 (pattern 4 3 0) with
    | .error (.limitExceeded .side 12 10) => true
    | _ => false) &&
  (match Image.scaleNearest lim 3 (pattern 3 3 0) with
    | .ok s => s.w == 9
    | _ => false)

/-! ## Letterbox -/

/-- `(w, h, tw, th, seed)`. -/
abbrev LetterboxCase := Nat × Nat × Nat × Nat × Nat

/-- The displayed box computed independently from the scale `min (tw / w, th / h)`: the
fitted side is the target's, the other one is rounded down. -/
def refBox (w h tw th : Nat) : Nat × Nat × Nat × Nat :=
  -- scale = min (tw / w, th / h); compare tw/w ≤ th/h as tw·h ≤ th·w
  let (dw, dh) := if tw * h ≤ th * w then (tw, tw * h / w) else (th * w / h, th)
  ((tw - dw) / 2, (th - dh) / 2, dw, dh)

/-- Every output pixel is one in-range source pixel (inside the box, at the expected
position) or the border (outside it); the box is inside the target, fills one side and keeps
the aspect ratio to within one pixel. -/
def letterboxOk (c : LetterboxCase) : Bool :=
  let (w, h, tw, th, seed) := c
  let img := pattern w h seed
  let border := colourOf (seed + 3)
  let (ox, oy, dw, dh) := Image.fitBox w h tw th
  let boxOk := (ox, oy, dw, dh) == refBox w h tw th && ox + dw ≤ tw && oy + dh ≤ th &&
    (dw == tw || dh == th) &&
    (w == 0 || h == 0 || (dh * w ≤ dw * h && dw * h < dh * w + w) ||
      (dw * h ≤ dh * w && dh * w < dw * h + h))
  match Image.letterbox Limits.default img tw th border with
  | .error _ => false
  | .ok s =>
    boxOk && s.w == tw && s.h == th &&
      (List.range tw).all fun x => (List.range th).all fun y =>
        let inside := 0 < w && 0 < h && ox ≤ x && x < ox + dw && oy ≤ y && y < oy + dh
        match Image.letterboxMap w h tw th x y with
        | some (sx, sy) =>
          inside && sx < w && sy < h && sx == (x - ox) * w / dw && sy == (y - oy) * h / dh &&
            s.get x y == img.get sx sy
        | none => !inside && s.get x y == border

/-- The NES case: 256 × 240 into 1000 × 700 is 746 × 700 centred, and every source column is
shown. -/
def letterboxNesOk : Bool :=
  let (ox, oy, dw, dh) := Image.fitBox 256 240 1000 700
  ox == 127 && oy == 0 && dw == 746 && dh == 700 &&
    ((List.range 746).map fun i =>
      (Image.letterboxMap 256 240 1000 700 (127 + i) 0).map (·.1)).eraseDups.length == 256

/-! ## Bilinear -/

/-- `(fx, fy, four colour seeds)`. -/
abbrev BilinCase := Nat × Nat × Nat × Nat × Nat × Nat

/-- Each channel of `bilerp` lies between the minimum and maximum of its taps, equals the
weighted mean with weights summing to `65536`, and the result is premultiplied. -/
def bilinOk (c : BilinCase) : Bool :=
  let (fx, fy, s0, s1, s2, s3) := c
  let fx := fx % 257
  let fy := fy % 257
  let (c00, c10, c01, c11) := (colourOf s0, colourOf s1, colourOf s2, colourOf s3)
  let r := Image.bilerp fx fy c00 c10 c01 c11
  let (w0, w1, w2, w3) := Image.bilinWeights fx fy
  w0 + w1 + w2 + w3 == 65536 &&
    r.r.toNat ≤ r.a.toNat && r.g.toNat ≤ r.a.toNat && r.b.toNat ≤ r.a.toNat &&
    ((List.range 4).all fun k =>
      let ts := [(c00.chan k).toNat, (c10.chan k).toNat, (c01.chan k).toNat, (c11.chan k).toNat]
      let v := (r.chan k).toNat
      let mean := ((c00.chan k).toNat * w0 + (c10.chan k).toNat * w1 +
        (c01.chan k).toNat * w2 + (c11.chan k).toNat * w3 + 32768) / 65536
      ts.foldl min 255 ≤ v && v ≤ ts.foldl max 0 && v == mean)

/-- `(w, h, tw, th, seed)` for image-level bilinear checks. -/
abbrev BilinImageCase := Nat × Nat × Nat × Nat × Nat

/-- Sampling at a source pixel centre returns the pixel; every sample of `scaleBilinear` lies
between the minimum and maximum of its four taps; a constant image scales to the same
constant. -/
def bilinImageOk (c : BilinImageCase) : Bool :=
  let (w, h, tw, th, seed) := c
  let (w, h) := (w + 1, h + 1)
  let img := pattern w h seed
  let centres := (List.range w).all fun i => (List.range h).all fun j =>
    Image.sampleBilinear img (256 * i + 128) (256 * j + 128) == img.get i j
  let samples := (irange (-300) (256 * w + 300) |>.filter (· % 37 == 0)).all fun u =>
    (irange (-300) (256 * h + 300) |>.filter (· % 41 == 0)).all fun v =>
      let (c00, c10, c01, c11) := Image.taps img u v
      let r := Image.sampleBilinear img u v
      (List.range 4).all fun k =>
        let ts := [(c00.chan k).toNat, (c10.chan k).toNat, (c01.chan k).toNat, (c11.chan k).toNat]
        ts.foldl min 255 ≤ (r.chan k).toNat && (r.chan k).toNat ≤ ts.foldl max 0
  let col := colourOf (seed * 5 + 2)
  let flat := Image.ofFn w h fun _ _ => col
  let constant := match Image.scaleBilinear Limits.default flat tw th with
    | .ok s => s.w == tw && s.h == th &&
        (List.range tw).all fun x => (List.range th).all fun y => s.get x y == col
    | .error _ => false
  centres && samples && constant

/-! ## Gradients -/

/-- An opaque grey. -/
def grey (v : Nat) : Rgba := Rgba.ofRgb (UInt8.ofNat v) (UInt8.ofNat v) (UInt8.ofNat v)

/-- A horizontal black-to-white linear gradient whose ends sit on the centres of pixels `0`
and `n`: pixel `0` is black, pixel `n` white, the ramp is non-decreasing, and it pads with
black before and white after. -/
def linearRampOk (n : Nat) : Bool :=
  let n := n + 1
  let p := Paint.linear ⟨1 / 2, 0⟩ ⟨(n : Rat) + 1 / 2, 0⟩ [(0, grey 0), (1, grey 255)]
  let row := (irange (-5) (n + 6)).map fun x => (p.color8 x 3).r.toNat
  let mono := (row.zip (row.drop 1)).all fun (a, b) => a ≤ b
  p.color8 0 7 == grey 0 && p.color8 n 7 == grey 255 && p.color8 (-4) 0 == grey 0 &&
    p.color8 (n + 4) 0 == grey 255 && mono &&
    (irange 0 (n + 1)).all fun x => (p.color8 x 0) == (p.color8 x 9)

/-- A radial gradient centred on the centre of pixel `(10, 10)`: that pixel has the first
stop's colour, the ramp is non-decreasing outwards along the row and the column, and pixels
beyond the radius have the last stop's colour. -/
def radialRampOk (r : Nat) : Bool :=
  let r := r + 1
  let p := Paint.radial ⟨21 / 2, 21 / 2⟩ r [(0, grey 0), (1 / 2, grey 100), (1, grey 255)]
  let row := (List.range (r + 4)).map fun (i : Nat) => (p.color8 (10 + (i : Int)) 10).r.toNat
  let col := (List.range (r + 4)).map fun (i : Nat) => (p.color8 10 (10 - (i : Int))).r.toNat
  let mono (xs : List Nat) := (xs.zip (xs.drop 1)).all fun (a, b) => a ≤ b
  p.color8 10 10 == grey 0 && p.color8 (10 + r + 1) 10 == grey 255 && mono row && mono col &&
    row == col

/-- `(positions, colour seeds, parameter)` for the fixed-point ramp. -/
abbrev RampCase := List Nat × Nat × Int

/-- `ramp16` equals `roundHalf (rampQ …)` on random non-decreasing integer stops, including
hard stops, and an exact stop position shows its colour when earlier stops lie before it. -/
def rampOk (c : RampCase) : Bool :=
  let (gaps, seed, t) := c
  let pos := (gaps.foldl (fun (acc : List Int × Int) (g : Nat) => (acc.1 ++ [acc.2 + (g : Int)], acc.2 + (g : Int)))
    ([], -300)).1
  let stops := (pos.zip (List.range pos.length)).map fun (p, i) => (p, colourOf (seed + 13 * i))
  let q := Gradient.rampQ (Gradient.castStops stops)
  let r := Gradient.ramp16 stops t
  let eq := (List.range 4).all fun k => ((r.chan k).toNat : Int) == roundHalf (q t k)
  let atStops := (List.range stops.length).all fun k =>
    match stops[k]? with
    | some (p, col) =>
      if (List.range k).all (fun j => match stops[j]? with | some (pj, _) => pj < p | none => false)
      then Gradient.ramp16 stops p == col else true
    | none => true
  eq && atStops

/-- Generates gaps (some zero, for hard stops) between up to six stops. -/
def genRamp : Gen RampCase := do
  let gaps ← Gen.listOf 6 (Gen.frequency (Gen.nat 200) [(1, Gen.pure 0)])
  let seed ← Gen.nat 1000000
  let t ← Gen.intRange (-400) 1000
  return (gaps, seed, t)

/-- The suite. -/
def suite : Suite where
  name := "Graphics.Sampling"
  run := do
    let mut fails := 0
    fails := fails + (← checkWith "R-8: scaleNearest k img [x, y] = img [x / k, y / k]"
      (do return (← Gen.nat 6, ← Gen.nat 6, ← Gen.nat 3, ← Gen.nat 100000)) (fun _ => [])
      nearestOk (trials := 150))
    fails := fails + (← expect "S-7: scaleNearest refuses sides past the limit" nearestLimitOk)
    fails := fails + (← checkWith "R-8: letterbox maps every pixel to one source pixel or the border"
      (do return (← Gen.nat 9, ← Gen.nat 9, ← Gen.nat 24, ← Gen.nat 24, ← Gen.nat 100000))
      (fun _ => []) letterboxOk (trials := 300))
    fails := fails + (← expect "R-8: letterbox 256x240 into 1000x700" letterboxNesOk)
    fails := fails + (← checkWith "R-8: bilinear channel within its four taps, weights sum to 65536"
      (do return (← Gen.nat 300, ← Gen.nat 300, ← Gen.nat 1000000, ← Gen.nat 1000000,
        ← Gen.nat 1000000, ← Gen.nat 1000000)) (fun _ => []) bilinOk (trials := 2000))
    fails := fails + (← checkWith "R-8: bilinear image sampling (centres, bounds, constant images)"
      (do return (← Gen.nat 5, ← Gen.nat 5, ← Gen.nat 12, ← Gen.nat 12, ← Gen.nat 100000))
      (fun _ => []) bilinImageOk (trials := 60))
    fails := fails + (← checkWith "gradients: linear endpoints, padding and monotone ramp"
      (Gen.nat 40) (fun _ => []) linearRampOk (trials := 40))
    fails := fails + (← checkWith "gradients: radial centre, padding and monotone ramp"
      (Gen.nat 20) (fun _ => []) radialRampOk (trials := 20))
    fails := fails + (← checkWith "gradients: ramp16 = roundHalf rampQ, stop colours at stops"
      genRamp (fun _ => []) rampOk (trials := 500))
    return fails

end Tests.Graphics.Sampling

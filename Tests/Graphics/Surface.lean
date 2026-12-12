import LeanGtk.Graphics.Surface
import LeanGtk.Graphics.PixelFormat
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Surface and pixel-format tests (task 1.6, S-7, R-10)

Seeded property tests of the compiled surface code against references written pixel by
pixel: `get`/`set` against a functional model, `fillRect` against one `set` per pixel,
`copyRows` (also onto itself, i.e. scrolling, which exercises the `copySlice` primitive)
against one `set` per pixel, the server-format round trips, and `rectBytes` against the
concatenation of the converted rows. Known answers pin the byte orders; a large surface
checks that `set` and `fillRect` update in place (a copying `set` would take minutes).
The theorems are in `LeanGtk.Proofs.Correctness.Surface`.
-/

namespace Tests.Graphics.Surface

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

/-- One operation: `(kind, a, b, c, d, seed)`. Kind `0` sets pixel `(a, b)`; `1` fills
`[a, c) × [b, d)`; `2` copies `[a, c) × [b, d)` of the other surface; `3` scrolls the surface
onto itself. The seed gives the colour and the offset. -/
abbrev Op := Nat × Int × Int × Int × Int × Nat

/-- A scenario: the sizes of the target and the source, and the operations. -/
abbrev Scenario := (Nat × Nat) × (Nat × Nat) × List Op

/-- Generates one operation with coordinates a little outside an 8 × 8 surface. -/
def genOp : Gen Op := do
  let k ← Gen.nat 3
  let a ← Gen.intRange (-3) 10
  let b ← Gen.intRange (-3) 10
  let c ← Gen.intRange (-3) 10
  let d ← Gen.intRange (-3) 10
  let s ← Gen.nat 1000000
  return (k, a, b, c, d, s)

/-- Generates a scenario: sizes in `[0, 8]` (zero sizes included) and up to 12 operations. -/
def genScenario : Gen Scenario := do
  let w ← Gen.nat 8
  let h ← Gen.nat 8
  let sw ← Gen.nat 8
  let sh ← Gen.nat 8
  let ops ← Gen.listOf 12 genOp
  return ((w, h), (sw, sh), ops)

/-- A new surface (sizes here are always within the default limits). -/
def blank (w h : Nat) : Surface :=
  match Surface.new Limits.default w h with
  | .ok s => s
  | .error _ => ⟨0, 0, ByteArray.empty, rfl⟩

/-- A source surface with recognisable content: pixel `(x, y)` gets
`colourOf (x·37 + y·101 + 5)`. -/
def pattern (w h : Nat) : Surface :=
  (List.range h).foldl (fun s (y : Nat) => (List.range w).foldl (fun s (x : Nat) =>
    s.set x y (colourOf (x * 37 + y * 101 + 5))) s) (blank w h)

/-- The offset of an operation. -/
def offsetOf (seed : Nat) : IPoint := ⟨(seed % 9 : Nat) - 4, ((seed / 9) % 9 : Nat) - 4⟩

/-- The model: a surface as a function, with the size it was made with. -/
structure Model where
  /-- Width. -/
  w : Nat
  /-- Height. -/
  h : Nat
  /-- Colour at each pixel. -/
  px : Int → Int → Rgba

/-- In bounds of a model. -/
def Model.inB (m : Model) (x y : Int) : Bool := 0 ≤ x && x < m.w && 0 ≤ y && y < m.h

/-- The model of a surface, read pixel by pixel. -/
def modelOf (s : Surface) : Model := ⟨s.w, s.h, fun x y => s.get x y⟩

/-- Applies an operation to the model, pixel by pixel. -/
def Model.apply (m : Model) (src : Model) (op : Op) : Model :=
  let (k, a, b, c, d, seed) := op
  let col := colourOf seed
  let off := offsetOf seed
  match k with
  | 0 => { m with px := fun x y => if x == a && y == b && m.inB a b then col else m.px x y }
  | 1 => { m with px := fun x y =>
      if a ≤ x && x < c && b ≤ y && y < d && m.inB x y then col else m.px x y }
  | _ =>
    let src := if k == 2 then src else m
    { m with px := fun x y =>
      let sx := x - off.x
      let sy := y - off.y
      if m.inB x y && a ≤ sx && sx < c && b ≤ sy && sy < d && src.inB sx sy then src.px sx sy
      else m.px x y }

/-- Applies an operation to the surface. -/
def applyOp (s src : Surface) (op : Op) : Surface :=
  let (k, a, b, c, d, seed) := op
  match k with
  | 0 => s.set a b (colourOf seed)
  | 1 => s.fillRect ⟨a, b, c, d⟩ (colourOf seed)
  | 2 => Surface.copyRows src ⟨a, b, c, d⟩ s (offsetOf seed)
  | _ => Surface.copyRows s ⟨a, b, c, d⟩ s (offsetOf seed)

/-- Surface and model agree on every pixel of `[-2, w + 2) × [-2, h + 2)` and on the size. -/
def agrees (s : Surface) (m : Model) : Bool :=
  s.w == m.w && s.h == m.h && s.bytes.size == 4 * s.w * s.h &&
    (List.range (m.h + 4)).all fun j => (List.range (m.w + 4)).all fun i =>
      let x : Int := (i : Int) - 2
      let y : Int := (j : Int) - 2
      s.get x y == m.px x y

/-- The premultiplied invariant on the raw bytes. -/
def premulOk (s : Surface) : Bool :=
  (List.range s.h).all fun y => (List.range s.w).all fun x =>
    let a := s.chanAt x y 3
    s.chanAt x y 0 ≤ a && s.chanAt x y 1 ≤ a && s.chanAt x y 2 ≤ a

/-- `get`/`set`/`fillRect`/`copyRows` against the functional model, after every step. -/
def modelOk (sc : Scenario) : Bool :=
  let ((w, h), (sw, sh), ops) := sc
  let src := pattern sw sh
  let srcM := modelOf src
  let (_, _, ok) := ops.foldl (fun (s, m, ok) op =>
    let s' := applyOp s src op
    let m' := m.apply srcM op
    (s', m', ok && agrees s' m' && premulOk s')) (pattern w h, modelOf (pattern w h), true)
  ok

/-- `fillRect` equals one `set` per pixel of the rectangle. -/
def fillVsSetOk (sc : Scenario) : Bool :=
  let ((w, h), _, ops) := sc
  let s := pattern w h
  ops.all fun (_, a, b, c, d, seed) =>
    let col := colourOf seed
    let viaSet := (List.range 14).foldl (fun t (j : Nat) =>
      (List.range 14).foldl (fun t (i : Nat) =>
      let x : Int := (i : Int) - 3
      let y : Int := (j : Int) - 3
      if a ≤ x && x < c && b ≤ y && y < d then t.set x y col else t) t) s
    (s.fillRect ⟨a, b, c, d⟩ col).bytes.toList == viaSet.bytes.toList

/-- `copyRows` equals one `set` per destination pixel, reading the old source. -/
def copyVsSetOk (sc : Scenario) : Bool :=
  let ((w, h), (sw, sh), ops) := sc
  let dst := pattern w h
  let srcs := [pattern sw sh, dst]
  ops.all fun (_, a, b, c, d, seed) => srcs.all fun src =>
    let off := offsetOf seed
    let viaSet := (List.range h).foldl (fun t (y : Nat) => (List.range w).foldl (fun t (x : Nat) =>
      let sx : Int := (x : Int) - off.x
      let sy : Int := (y : Int) - off.y
      if a ≤ sx && sx < c && b ≤ sy && sy < d && 0 ≤ sx && sx < src.w && 0 ≤ sy &&
          sy < src.h then
        t.set x y (src.get sx sy)
      else t) t) dst
    (Surface.copyRows src ⟨a, b, c, d⟩ dst off).bytes.toList == viaSet.bytes.toList

/-- A row of `n` pixels from seeds; `opaque` forces alpha `255` and leaves the colour bytes
arbitrary (not premultiplied: the conversion is a byte permutation). -/
def rowOf (seeds : List Nat) (opaq : Bool) : ByteArray :=
  seeds.foldl (fun b s =>
    let b := b.push (UInt8.ofNat s) |>.push (UInt8.ofNat (s / 256))
      |>.push (UInt8.ofNat (s / 65536))
    b.push (if opaq then 255 else UInt8.ofNat (s / 16777216))) ByteArray.empty

/-- Whether a format stores alpha. -/
def hasAlpha (fmt : PixelFormat) : Bool := fmt.dst 3 != none

/-- R-10 round trips on random rows: identity on opaque rows for every format, on every row
for the formats with alpha; the `X` formats read back opaque with the colour kept. -/
def roundTripOk (seeds : List Nat) : Bool :=
  PixelFormat.all.all fun fmt =>
    let op := rowOf seeds true
    let any := rowOf seeds false
    let back := fmt.fromServerRow (fmt.toServerRow any)
    (fmt.fromServerRow (fmt.toServerRow op)).toList == op.toList &&
      (fmt.toServerRow op).size == op.size &&
      (if hasAlpha fmt then back.toList == any.toList
       else (List.range seeds.length).all fun p =>
         Buf.rd back (4 * p + 3) == 255 &&
           (List.range 3).all fun k => Buf.rd back (4 * p + k) == Buf.rd any (4 * p + k))

/-- The reference for `rectBytes`: the rows of the clipped rectangle, each converted with
`toServerRow` and cut to the columns, concatenated. -/
def rectBytesRef (fmt : PixelFormat) (s : Surface) (r : IRect) : List UInt8 :=
  let x0 := (max r.x0 0).toNat
  let x1 := (min r.x1 s.w).toNat
  let y0 := (max r.y0 0).toNat
  let y1 := (min r.y1 s.h).toNat
  if x0 < x1 && y0 < y1 then
    (List.range (y1 - y0)).flatMap fun j =>
      ((fmt.toServerRow (s.row (y0 + j))).toList.drop (4 * x0)).take (4 * (x1 - x0))
  else []

/-- `rectBytes` equals the reference, for every format, and each pixel's bytes are the
encoding of `get`. -/
def rectBytesOk (sc : Scenario) : Bool :=
  let ((w, h), _, ops) := sc
  let s := pattern w h
  ops.all fun (_, a, b, c, d, _) =>
    let r : IRect := ⟨a, b, c, d⟩
    PixelFormat.all.all fun fmt =>
      let out := Surface.rectBytes fmt s r
      let x0 := (max r.x0 0).toNat
      let x1 := (min r.x1 s.w).toNat
      let y0 := (max r.y0 0).toNat
      let y1 := (min r.y1 s.h).toNat
      let bw := x1 - x0
      out.toList == rectBytesRef fmt s r &&
        (List.range (y1 - y0)).all fun j => (List.range bw).all fun i =>
          (List.range 4).all fun k =>
            Buf.rd out (4 * (j * bw + i) + k) ==
              fmt.encodeRgba (s.get (x0 + i : Nat) (y0 + j : Nat)) k

/-- Known answers: byte layout, server byte orders, limits. -/
def knownAnswers : IO Nat := do
  let mut fails := 0
  let red := Rgba.ofRgb 255 0 0
  let s := (blank 3 2).set 1 0 red
  fails := fails + (← expect "surface bytes are R, G, B, A, row-major"
    (s.bytes.toList == [0, 0, 0, 0, 255, 0, 0, 255] ++ List.replicate 16 0))
  fails := fails + (← expect "get outside is transparent"
    (s.get (-1) 0 == Rgba.transparent && s.get 3 0 == Rgba.transparent))
  fails := fails + (← expect "set outside changes nothing"
    ((s.set 3 0 red).bytes.toList == s.bytes.toList &&
      (s.set 0 (-1) red).bytes.toList == s.bytes.toList))
  let px := ByteArray.mk #[10, 20, 30, 255]
  let enc := fun fmt => (PixelFormat.toServerRow fmt px).toList
  fails := fails + (← expect "rgba keeps R, G, B, A" (enc .rgba == [10, 20, 30, 255]))
  fails := fails + (← expect "bgra is B, G, R, A" (enc .bgra == [30, 20, 10, 255]))
  fails := fails + (← expect "bgrx is B, G, R, 255" (enc .bgrx == [30, 20, 10, 255]))
  fails := fails + (← expect "argb is A, R, G, B" (enc .argb == [255, 10, 20, 30]))
  fails := fails + (← expect "xrgb is 255, R, G, B" (enc .xrgb == [255, 10, 20, 30]))
  let half := ByteArray.mk #[10, 20, 30, 128]
  fails := fails + (← expect "bgrx drops alpha: it reads back opaque"
    ((PixelFormat.fromServerRow .bgrx (PixelFormat.toServerRow .bgrx half)).toList ==
      [10, 20, 30, 255]))
  -- S-7: sides above the limit are rejected with the side limit named.
  fails := fails + (← expect "new rejects a side above 16 384"
    (match Surface.new Limits.default 16385 1 with
     | .error (.limitExceeded .side 16385 16384) => true
     | _ => false))
  fails := fails + (← expect "new rejects a height above 16 384"
    (match Surface.new Limits.default 1 16385 with
     | .error (.limitExceeded .side 16385 16384) => true
     | _ => false))
  let small : Limits := { Limits.default with side := 4 }
  fails := fails + (← expect "new honours a lowered limit"
    (match Surface.new small 5 3, Surface.new small 4 4 with
     | .error (.limitExceeded .side 5 4), .ok t => t.bytes.size == 64
     | _, _ => false))
  fails := fails + (← expect "new accepts a 0 × 0 surface"
    (match Surface.new Limits.default 0 0 with
     | .ok t => t.bytes.size == 0
     | _ => false))
  -- Scrolling: copy rows 1.. of a 1-wide column up by one.
  let col := (List.range 4).foldl (fun t y => t.set 0 y (colourOf (y * 4))) (blank 1 4)
  let up := Surface.copyRows col ⟨0, 1, 1, 4⟩ col ⟨0, -1⟩
  fails := fails + (← expect "scrolling up by one row"
    ((List.range 3).all (fun y => up.get 0 y == col.get 0 (y + 1)) && up.get 0 3 == col.get 0 3))
  return fails

/-- A large surface: 1024 × 1024 filled, then 20 000 single-pixel writes and 200 small
fills. In place this takes milliseconds; a copying `set` would copy 4 MiB per write. -/
def inPlace : IO Nat := do
  let start ← IO.monoMsNow
  let s ← IO.lazyPure fun _ =>
    let s := (blank 1024 1024).fillRect ⟨0, 0, 1024, 1024⟩ (Rgba.ofRgb 1 2 3)
    let s := (List.range 20000).foldl (fun t i =>
      t.set ((i * 7919) % 1024 : Nat) ((i * 104729) % 1024 : Nat) (colourOf i)) s
    (List.range 200).foldl (fun t i =>
      t.fillRect ⟨(i * 13 % 1000 : Nat), (i * 31 % 1000 : Nat), (i * 13 % 1000 + 20 : Nat),
        (i * 31 % 1000 + 20 : Nat)⟩ (colourOf (i + 1))) s
  let ok := s.get 0 0 == colourOf 1 && s.get 1023 0 == Rgba.ofRgb 1 2 3 &&
    s.get 1 1 == colourOf 1 && s.bytes.size == 4 * 1024 * 1024
  let ms := (← IO.monoMsNow) - start
  -- Generous bound: 20 000 copies of 4 MiB would take far longer.
  expect s!"in-place updates on a 1024 × 1024 surface ({ms} ms)" (ok && ms < 5000)

/-- The surface suite. -/
def suite : Suite where
  name := "Graphics.Surface"
  run := do
    let mut fails := 0
    fails := fails + (← checkWith "get/set/fillRect/copyRows agree with the pixel model"
      genScenario (fun _ => []) modelOk (trials := 300))
    fails := fails + (← checkWith "fillRect = one set per pixel" genScenario (fun _ => [])
      fillVsSetOk (trials := 200))
    fails := fails + (← checkWith "copyRows = one set per pixel (also onto itself)"
      genScenario (fun _ => []) copyVsSetOk (trials := 200))
    fails := fails + (← check "R-10: server format round trips"
      (Gen.listOf 20 (Gen.nat 4294967295))
      roundTripOk (trials := 300))
    fails := fails + (← checkWith "R-10: rectBytes = the rectangle's converted rows"
      genScenario (fun _ => []) rectBytesOk (trials := 200))
    fails := fails + (← knownAnswers)
    fails := fails + (← inPlace)
    return fails

end Tests.Graphics.Surface

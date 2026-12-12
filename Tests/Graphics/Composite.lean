import LeanGtk.Graphics.Composite
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Compositing tests (task 1.5, R-6 (a)–(c))

Exhaustive checks of the rounding kernel (`div255Fast` against `div255` and against the exact
rational `roundQ (x/255)` for every `x ≤ 255²`), exhaustive checks of the colour conversions,
and seeded property tests of `over₈` (reference and fast version) on random premultiplied
pairs. The theorems are in `LeanGtk.Proofs.Correctness.Compositing`; these tests guard the
compiled code path (`@[csimp]` replaces `over₈` by `over₈Fast`).
-/

namespace Tests.Graphics.Composite

open LeanGtk Tests.Kit

/-- A premultiplied colour from four numbers: alpha `a % 256`, each channel reduced modulo
`alpha + 1` so the invariant holds. -/
def mkColour (r g b a : Nat) : Rgba :=
  let a := a % 256
  match Rgba.mk? (UInt8.ofNat (r % (a + 1))) (UInt8.ofNat (g % (a + 1)))
      (UInt8.ofNat (b % (a + 1))) (UInt8.ofNat a) with
  | some c => c
  | none => Rgba.transparent

/-- Raw generated input: two colours as `(r, (g, (b, a)))` number tuples. -/
abbrev Raw := (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)

/-- Generates one raw colour; alpha is biased towards 0 and 255 a quarter of the time each. -/
def genRawColour : Gen (Nat × Nat × Nat × Nat) := do
  let a ← Gen.frequency (Gen.nat 255) [(2, Gen.nat 255), (1, Gen.pure 0), (1, Gen.pure 255)]
  let r ← Gen.nat 255
  let g ← Gen.nat 255
  let b ← Gen.nat 255
  return (r, g, b, a)

/-- Generates a source/destination pair. -/
def genRaw : Gen Raw := Gen.pair genRawColour genRawColour

/-- The colours of a raw input. -/
def colours (x : Raw) : Rgba × Rgba :=
  let ((r, g, b, a), (r', g', b', a')) := x
  (mkColour r g b a, mkColour r' g' b' a')

/-- Channel check against the exact rational definition. -/
def chanOk (out sc dc sa : UInt8) : Bool :=
  (out.toNat : Int) == roundQ (overQ sc.toNat dc.toNat sa.toNat)

/-- R-6 (a) on one pair, for the given compositor. -/
def roundedOk (f : Rgba → Rgba → Rgba) (x : Raw) : Bool :=
  let (s, d) := colours x
  let o := f s d
  chanOk o.r s.r d.r s.a && chanOk o.g s.g d.g s.a && chanOk o.b s.b d.b s.a &&
    chanOk o.a s.a d.a s.a

/-- R-6 (b) on one pair (the raw channels, before any byte conversion). -/
def invariantOk (x : Raw) : Bool :=
  let (s, d) := colours x
  let al := overChan s.a.toNat d.a.toNat s.a.toNat
  al ≤ 255 && overChan s.r.toNat d.r.toNat s.a.toNat ≤ al &&
    overChan s.g.toNat d.g.toNat s.a.toNat ≤ al && overChan s.b.toNat d.b.toNat s.a.toNat ≤ al

/-- R-6 (c) on one pair: a transparent or opaque version of the source. -/
def shortcutsOk (x : Raw) : Bool :=
  let ((r, g, b, _), (r', g', b', a')) := x
  let d := mkColour r' g' b' a'
  over₈ (mkColour r g b 0) d == d && over₈ (mkColour r g b 255) d == mkColour r g b 255

/-- Exhaustive checks of the rounding kernel and the conversions. -/
def exhaustive : IO Nat := do
  let mut fails := 0
  let xs := List.range 65026
  fails := fails + (← expect "div255Fast = div255 for all x ≤ 255²"
    (xs.all fun x => (div255Fast (UInt32.ofNat x)).toNat == div255 x))
  fails := fails + (← expect "div255 x = round (x / 255) in ℚ for all x ≤ 255²"
    (xs.all fun x => roundQ ((x : Rat) / 255) == (div255 x : Int)))
  fails := fails + (← expect "overChanFast = overChan for all byte triples with sc ≤ sa"
    ((List.range 256).all fun sa => (List.range 256).all fun dc => (List.range (sa + 1)).all
      fun sc => (overChanFast (UInt8.ofNat sc) (UInt8.ofNat dc) (UInt8.ofNat sa)).toNat ==
        overChan sc dc sa))
  let bytes := (List.range 256).map UInt8.ofNat
  fails := fails + (← expect "straight → premultiplied → straight is the identity when opaque"
    (bytes.all fun c => Rgba.toStraight (Rgba.ofStraight ⟨c, c, c, 255⟩) == ⟨c, c, c, 255⟩))
  fails := fails + (← expect "premultiplied → straight → premultiplied is the identity"
    (bytes.all fun a => (List.range (a.toNat + 1)).all fun c =>
      Rgba.premulChan (Rgba.unpremulChan (UInt8.ofNat c) a) a == UInt8.ofNat c))
  fails := fails + (← expect "premultiplying rounds c·a/255 to nearest"
    (bytes.all fun a => bytes.all fun c =>
      (Rgba.premulChan c a).toNat == (roundQ ((c.toNat * a.toNat : Nat) / (255 : Rat))).toNat))
  return fails

/-- Seeded property tests of `over₈`. -/
def properties : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "R-6 (a): over₈ (compiled) is correctly rounded" genRaw
    (roundedOk over₈) (trials := 5000))
  fails := fails + (← check "R-6 (a): over₈Fast is correctly rounded" genRaw
    (roundedOk over₈Fast) (trials := 5000))
  fails := fails + (← check "R-6 (b): source-over preserves the invariant" genRaw
    invariantOk (trials := 5000))
  fails := fails + (← check "R-6 (c): transparent and opaque sources" genRaw
    shortcutsOk (trials := 2000))
  -- Known answers: 50 % grey over opaque white, half-transparent red over blue.
  let grey := mkColour 64 64 64 128
  let white := mkColour 255 255 255 255
  fails := fails + (← expect "grey over white" (over₈ grey white == mkColour 191 191 191 255))
  let red := mkColour 128 0 0 128
  let blue := mkColour 0 0 255 255
  fails := fails + (← expect "red over blue" (over₈ red blue == mkColour 128 0 127 255))
  return fails

/-- The compositing suite. -/
def suite : Suite where
  name := "Graphics.Composite"
  run := do return (← exhaustive) + (← properties)

end Tests.Graphics.Composite

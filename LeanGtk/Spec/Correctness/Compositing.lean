import LeanGtk.Graphics.Composite

/-!
# Compositing correctness (Plan.md §4.3, R-6 (a)–(c))

Source-over on premultiplied 8-bit colours (`LeanGtk.over₈`, task 1.5). R-6 (d), opacity
groups, belongs to task 2.8.

Rounding is to nearest, halves upward (`LeanGtk.roundQ q = ⌊q + 1/2⌋`); since the rational
results have denominator dividing 255, an odd number, no tie occurs and the result is also the
round-to-nearest-even one.
-/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Source-over on 8-bit premultiplied colours is the correctly rounded rational operation: for
all colours `s` and `d`, each channel of `over₈ s d` (red, green, blue and alpha) equals
`s_c + d_c · (255 − s_a) / 255`, computed exactly in rationals and rounded to the nearest
integer (R-6 (a)). The compiled code runs the shift formula, proved equal to it. -/
def over8_correctly_rounded : Prop :=
  ∀ s d : Rgba,
    ((over₈ s d).r.toNat : Int) = roundQ (overQ s.r.toNat d.r.toNat s.a.toNat) ∧
    ((over₈ s d).g.toNat : Int) = roundQ (overQ s.g.toNat d.g.toNat s.a.toNat) ∧
    ((over₈ s d).b.toNat : Int) = roundQ (overQ s.b.toNat d.b.toNat s.a.toNat) ∧
    ((over₈ s d).a.toNat : Int) = roundQ (overQ s.a.toNat d.a.toNat s.a.toNat)

/-- PRIMARY SPEC
Source-over preserves the premultiplied invariant: whenever source and destination
channels are at most their alphas and the alphas are at most 255, the rounded composited
channel is at most the rounded composited alpha, and that alpha is at most 255 (R-6 (b)).
This is what lets `over₈` return an `Rgba`. -/
def over8_preserves_premultiplied : Prop :=
  ∀ sc sa dc da : Nat, sc ≤ sa → sa ≤ 255 → dc ≤ da → da ≤ 255 →
    overChan sc dc sa ≤ overChan sa da sa ∧ overChan sa da sa ≤ 255

/-- PRIMARY SPEC
Compositing a fully transparent source over any destination gives the destination
unchanged (R-6 (c)). -/
def over8_transparent_source : Prop :=
  ∀ s d : Rgba, s.a = 0 → over₈ s d = d

/-- PRIMARY SPEC
Compositing a fully opaque source over any destination gives the source (R-6 (c)). -/
def over8_opaque_source : Prop :=
  ∀ s d : Rgba, s.a = 255 → over₈ s d = s

end LeanGtk.Spec

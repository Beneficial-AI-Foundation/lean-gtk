import LeanGtk.Core.Len
import LeanGtk.Core.Scale

/-!
# Numbers: snapping and fixed point (Plan.md §3.5, §4.2 G-3, G-4)

Statements about `Len` (1/64 logical px), `Scale` (exact `Rat` device scale), `snap` (device
pixel edges) and the conversion to device subpixels (1/256 device px).

Not stated here: the third clause of G-4 ("under `Lim`, no fixed-width operation in an
optimised path overflows"). No optimised fixed-width path exists yet; it is stated with the
first such path.
-/

namespace LeanGtk.Spec

open LeanGtk

/-- PRIMARY SPEC
Snapping to device pixel edges is monotone: an edge that lies further right (or down) never
snaps to a pixel edge further left (or up) (G-3). -/
def snap_monotone : Prop :=
  ∀ x y : Rat, x ≤ y → snap x ≤ snap y

/-- PRIMARY SPEC
Moving an edge by a whole number of device pixels moves its snapped edge by exactly the same
number of pixels (G-3). -/
def snap_shift_whole_pixels : Prop :=
  ∀ (x : Rat) (n : Int), snap (x + n) = snap x + n

/-- PRIMARY SPEC
Two spans that share an edge, `[a, b)` and `[b, c)`, snap to `[snap a, snap b)` and
`[snap b, snap c)`, which together cover exactly the pixels of `[snap a, snap c)`: snapped
siblings leave no gap (G-3). -/
def snap_adjacent_no_gap : Prop :=
  ∀ a b c : Rat, a ≤ b → b ≤ c → ∀ p : Int,
    ((snap a ≤ p ∧ p < snap b) ∨ (snap b ≤ p ∧ p < snap c)) ↔ (snap a ≤ p ∧ p < snap c)

/-- PRIMARY SPEC
Two spans that share an edge snap to pixel spans with no pixel in common: snapped siblings
never overlap (G-3). -/
def snap_adjacent_no_overlap : Prop :=
  ∀ (a b c : Rat) (p : Int), ¬ ((snap a ≤ p ∧ p < snap b) ∧ (snap b ≤ p ∧ p < snap c))

/-- PRIMARY SPEC
Snapping logical edges to device pixels is monotone at every device scale, so the snapped
edges of a layout keep their order (G-3). -/
def len_edge_monotone : Prop :=
  ∀ (s : Scale) (x y : Len), x ≤ y → s.edge x ≤ s.edge y

/-- PRIMARY SPEC
Adding two lengths is exact: the value of the sum in logical pixels is the sum of the
values (G-4). -/
def len_add_exact : Prop :=
  ∀ a b : Len, (a + b).toRat = a.toRat + b.toRat

/-- PRIMARY SPEC
Subtracting two lengths is exact (G-4). -/
def len_sub_exact : Prop :=
  ∀ a b : Len, (a - b).toRat = a.toRat - b.toRat

/-- PRIMARY SPEC
Negating a length is exact (G-4). -/
def len_neg_exact : Prop :=
  ∀ a : Len, (-a).toRat = -a.toRat

/-- PRIMARY SPEC
Multiplying a length by a whole number is exact (G-4). -/
def len_mul_int_exact : Prop :=
  ∀ (k : Int) (a : Len), (k * a).toRat = (k : Rat) * a.toRat

/-- PRIMARY SPEC
Comparing two lengths gives the same answer as comparing their exact values (G-4). -/
def len_order_exact : Prop :=
  ∀ a b : Len, a ≤ b ↔ a.toRat ≤ b.toRat

/-- PRIMARY SPEC
Every length survives a round trip through its exact value: rounding the exact value back
to a length gives the same length, so representable literals such as `12.5` are exact (G-4). -/
def len_round_trip : Prop :=
  ∀ a : Len, Len.ofRat a.toRat = a

/-- PRIMARY SPEC
Rounding a rational number of logical pixels to a length (as non-representable literals do)
errs by at most half a unit, 1/128 logical pixel (G-4). -/
def len_rounding_error_le_half_unit : Prop :=
  ∀ q : Rat, -(1 / 128 : Rat) ≤ (Len.ofRat q).toRat - q ∧ (Len.ofRat q).toRat - q ≤ 1 / 128

/-- PRIMARY SPEC
Converting a logical length to device subpixels (1/256 device pixel) at any scale errs by at
most half a subpixel from the exact value `length × scale × 256` (G-4). -/
def device_conversion_error_le_half_subpixel : Prop :=
  ∀ (s : Scale) (x : Len),
    -(1 / 2 : Rat) ≤ (s.toSubpx x : Rat) - x.toRat * s.factor * 256 ∧
      (s.toSubpx x : Rat) - x.toRat * s.factor * 256 ≤ 1 / 2

/-- PRIMARY SPEC
Converting logical lengths to device subpixels preserves their order at every scale (G-4). -/
def device_conversion_monotone : Prop :=
  ∀ (s : Scale) (x y : Len), x ≤ y → s.toSubpx x ≤ s.toSubpx y

end LeanGtk.Spec

import LeanGtk.Core.Fast.EdgeInt

/-! # Snapped edges in integers (Plan.md §4.1 G-4, §4.2 G-3, §4.12 P-1; task 19.13) -/

namespace LeanGtk.Spec
namespace EdgeInt

/-- PRIMARY SPEC (P-1, G-3): snapping a logical edge to the device grid with one integer division
gives exactly the edge of the rational reference, for every scale and every length. -/
def edge_exact : Prop := ∀ (s : Scale) (x : Len), LeanGtk.EdgeInt.edge s x = s.edge x

/-- PRIMARY SPEC (P-1, G-4): the nearest length to a rational number of logical pixels, computed
with one integer division, is the reference length. Halves go upwards in both. -/
def ofRat_exact : Prop := ∀ q : Rat, LeanGtk.EdgeInt.ofRat q = Len.ofRat q

/-- PRIMARY SPEC (P-1, G-4): rounding a rational number with one integer division gives the
integer of the reference rounding. -/
def roundHalf_exact : Prop := ∀ q : Rat, LeanGtk.EdgeInt.roundHalf q = LeanGtk.roundHalf q

/-- SECONDARY SPEC (G-4): rounding does not depend on how the fraction is written. Any numerator
and positive denominator with the same value give the same integer. -/
def rounding_representation : Prop := ∀ (q : Rat) (a d : Int), 0 < d →
  q * (d : Rat) = (a : Rat) → LeanGtk.roundHalf q = (2 * a + d) / (2 * d)

end EdgeInt
end LeanGtk.Spec

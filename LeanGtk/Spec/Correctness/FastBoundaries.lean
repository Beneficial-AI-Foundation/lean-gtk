import LeanGtk.Text.Fast.Boundaries

/-! # Unicode break flag equality (Plan.md §4.4 T-4, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1, T-4. Every scalar boundary flag, including the initial and final
positions, agrees with the contextual Unicode algorithm on every string. -/
def fast_boundaries : Prop :=
  Unicode.LineBreak.boundaries = Unicode.LineBreak.boundariesFast

end LeanGtk.Spec

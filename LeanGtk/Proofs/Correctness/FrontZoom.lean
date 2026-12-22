import LeanGtk.Spec.Correctness.FrontZoom

/-! # Front recognition and reuse (Plan.md §4.12 P-1, P-3, §8.4 R-NES-8) -/

namespace LeanGtk.Proofs
open Presentation

/-- Recognition is complete for the guarded shape and sound for every returned source. -/
theorem front_zoom : Spec.front_zoom := by
  intro lim old
  refine ⟨source?_of_zoom old, ?_, blit3With?_of_source old⟩
  intro img
  cases source? lim old with
  | none => simp
  | some src =>
    simp only [Option.map_some,Option.some.injEq]
    intro h
    subst img
    exact src.property

end LeanGtk.Proofs

import LeanGtk.Core.Affine
import LeanGtk.Graphics.Denote

/-! # Notation for programs (Plan.md §3.5, §4.2 G-2, §4.3 R-0)

`import LeanGtk` and `open LeanGtk` bring these two notations. The files of the library do not import this
module: each that uses one declares it with a `local` line. So a program that imports single modules gets
no notation from them, and a tool can read them without knowing any.
-/

namespace LeanGtk

/-- Composition in diagram order: `t₁ ≫ t₂` applies `t₁` first, then `t₂` (`Aff.mul`). -/
scoped infixl:70 " ≫ " => LeanGtk.Aff.mul

/-- What a display list does to the colour of a pixel (`DisplayList.denote`). -/
scoped notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

end LeanGtk

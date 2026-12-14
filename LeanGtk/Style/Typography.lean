import LeanGtk.Core.Len

/-! # Semantic type scale (Plan.md §4.5 L-8, §5.5)

Sizes are base logical pixels. Apply the inherited text scale exactly once,
independently of the device scale used for rasterization.
-/

namespace LeanGtk

/-- The semantic size requested by a view or a widget. -/
inductive TypeStyle where
  | body | title | headline | caption | monospaced
  deriving DecidableEq, Repr, Inhabited

namespace Typography

/-- Logical em size at the default text scale. -/
def base : TypeStyle → Len
  | .body | .monospaced => 16
  | .title => 28
  | .headline => 20
  | .caption => 13

/-- Nonpositive factors restore the default size. Positive factors are exact. -/
def factor (scale : Rat) : Rat := if scale > 0 then scale else 1

/-- Round at the same boundary as text layout. Keep at least one 1/64 px unit. -/
def scaled (size : Len) (scale : Rat) : Len :=
  max (⟨1⟩ : Len) (Len.ofRat (size.toRat * factor scale))

/-- A token resolved at a given environment scale. -/
def size (style : TypeStyle) (scale : Rat := 1) : Len := scaled (base style) scale

/-- Even a very small positive input cannot round the em to zero. -/
theorem scaled_pos (s : Len) (scale : Rat) : 0 < scaled s scale := by
  unfold scaled
  change (0 : Int) < (if (⟨1⟩ : Len) ≤ _ then _ else (⟨1⟩ : Len)).units
  split
  · next h => exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) h
  · decide

/-- The default scale round-trips every semantic size. -/
theorem size_one (style : TypeStyle) : size style 1 = base style := by
  simp only [size,scaled,factor,show (1 : Rat) > 0 by decide,↓reduceIte,
    Rat.mul_one,Len.ofRat_toRat]
  cases style <;> decide

/-- Invalid scale requests use the unscaled token. -/
theorem size_nonpos (style : TypeStyle) (scale : Rat) (h : scale ≤ 0) :
    size style scale = base style := by
  rw [← size_one style]
  have eq : factor scale = factor 1 := by simp [factor,show ¬ scale > 0 by grind]
  simp only [size,scaled,eq]

end Typography
end LeanGtk

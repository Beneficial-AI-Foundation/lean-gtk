import LeanGtk.Spec.Correctness.SpansRowReuse

/-! # Refinement of rows over borrowed coverage and cached layers
(Plan.md §4.3 R-6, R-7, §4.12 P-1, P-4, §8.4) -/

namespace LeanGtk.Proofs

/-- The rows of a coverage window refine the reference fold. -/
theorem cover_rows : Spec.cover_rows := SolidRow.rowsIn_eq

/-- Bytes outside the window are never read. -/
theorem cover_storage : Spec.cover_storage := by
  intro s r m c b offset stride same
  rw [SolidRow.rowsIn_eq,SolidRow.rows_eq]
  congr 1
  funext p d
  have e : (⟨m.x0,m.y0,m.w,m.h,b,offset,stride⟩ : SolidRow.Cover).get p.1 p.2 =
      m.get p.1 p.2 := by
    rw [Mask.get]
    change (if m.bounds.contains ⟨p.1,p.2⟩ then _ else _) = _
    split
    · rename_i h
      simp only [Mask.bounds,GRect.contains] at h
      exact same (p.1-m.x0).toNat (p.2-m.y0).toNat (by omega) (by omega)
    · rfl
  rw [e]

/-- A moved mask refines the reference fold in band coordinates. -/
theorem cover_band : Spec.cover_band := by
  intro s r m oy c
  rw [SolidRow.rowsIn_eq]
  simp only [SolidRow.Cover.get_ofMask]

/-- The layer rows refine the reference fold. -/
theorem layer_rows : Spec.layer_rows := Layers.layerRows_eq

/-- The composite is one clipped pass for every destination. -/
theorem layer_composite_any : Spec.layer_composite_any := by
  intro d p region s
  rw [Layers.Prepared.composite_ref,Layers.Prepared.compositeRef,Blend.rows_eq]
  rfl

end LeanGtk.Proofs

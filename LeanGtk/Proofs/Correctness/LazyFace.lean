import LeanGtk.Spec.Correctness.LazyFace

/-! # Deferred font parsers and icon transforms (Plan.md §8.4 P-3) -/

namespace LeanGtk.Proofs

/-- Each result is certified for the directory that supplied its bytes. -/
theorem lazy_face_slots : Spec.lazy_face_slots := by
  intro d s
  exact ⟨s.metrics_ok,s.names_ok,s.post_ok,s.cmap_ok⟩

/-- Collecting the requested stages preserves the parser's first failure. -/
theorem lazy_face_file : Spec.lazy_face_file := by
  intro lim bytes f
  exact ⟨LazyFace.directory_eq f,f.tables_ok,LazyFace.face_eq f⟩

/-- Shared asset selection and full validation have their eager meanings. -/
theorem lazy_face_fonts : Spec.lazy_face_fonts := by
  intro source
  constructor
  · intro lim script bank
    exact ⟨bank.valid,fun _ => bank.valid _⟩
  · exact Driver.LazyFonts.layout_eq

/-- The fitted path and stroke style are independent of the ink. -/
theorem lazy_face_icons : Spec.lazy_face_icons := by
  intro frame sheet s ink
  rw [LazyIcon.Sheet.draw,LazyIcon.Sheet.lookup_eq,LazyIcon.prepare,Symbol.draw]
  dsimp only
  by_cases h : min (frame.x1 - frame.x0) (frame.y1 - frame.y0) ≤ 0 <;> simp only [h,↓reduceIte]

end LeanGtk.Proofs

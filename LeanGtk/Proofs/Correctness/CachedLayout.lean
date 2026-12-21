import LeanGtk.Spec.Correctness.CachedLayout
import LeanGtk.Proofs.Correctness.ParagraphCache

/-! # Complete editor result equality (Plan.md §4.12 P-3, §8.3 S5) -/

namespace LeanGtk.Proofs

/-- Replace the cached paragraph by the reference and reduce the remaining geometry. -/
theorem cached_layout_make : Spec.cached_layout_make := by
  intro lim fonts slots bytes c b v size height prev side
  unfold CachedLayout.make EditorLayout.make
  dsimp only
  rw [(paragraph_cache_get c size b.text _).1]
  cases shape fonts size b.text <;> rfl

/-- A rejected buffer bypasses layout. Valid buffers use the same geometry theorem. -/
theorem cached_layout_string : Spec.cached_layout_string := by
  intro lim fonts slots bytes c text v size height prev side
  unfold CachedLayout.ofString
  cases TextBuffer.ofString lim text with
  | error e => exact ⟨rfl, rfl⟩
  | ok b => exact ⟨rfl, cached_layout_make c b v size height prev side⟩

end LeanGtk.Proofs

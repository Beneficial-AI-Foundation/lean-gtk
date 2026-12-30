import LeanGtk.Spec.Correctness.X11FieldPaste

/-! # Proofs for the paste into a text field on X11 (Plan.md §4.6 H-10, §4.10 B-7) -/

namespace LeanGtk.Proofs
open X11

/-- Both requests read UTF-8 from the conventional clipboard. -/
theorem x11_paste_same_read : Spec.x11_paste_same_read := by
  intro σ μ ε ρ lim wire rt o command command' ticket deliver tag now
  rfl

/-- By the two ends of `Multi.State.clipboard`. -/
theorem x11_paste_text : Spec.x11_paste_text := by
  intro σ μ ε ρ lim s t out wire rt o r ticket c p session runtime slot ask waits done text live going ok
  exact Multi.clipboard_text session runtime slot (by rw [ask]; rfl) waits done text live going ok

/-- By the two ends of `Multi.State.clipboard`. -/
theorem x11_paste_no_text : Spec.x11_paste_no_text := by
  intro σ μ ε ρ lim s t out wire rt o r ticket session runtime slot ask ok refused other
  obtain ⟨settled,idle,eq,went⟩ :=
    Multi.clipboard_no_text session runtime slot (by rw [ask]; rfl) ok refused other
  exact ⟨settled,idle,⟨_,eq⟩,went⟩

/-- Both steps give an output in which the wire has no part. -/
theorem x11_paste_silent : Spec.x11_paste_silent := by
  intro σ μ ε ρ lim s t t' out out' wire wire' rt o r ticket c c' e e' session runtime slot ask waits
    done failed done' failed' other ok
  exact Multi.paste_silent session runtime slot (by rw [ask]; rfl) waits done failed done' failed' ok

/-- The first run of `Multi.State.clipboard`. -/
theorem x11_paste_waits : Spec.x11_paste_waits := by
  intro σ μ ε ρ lim s t out after ok
  exact Multi.clipboard_waits after ok

end LeanGtk.Proofs

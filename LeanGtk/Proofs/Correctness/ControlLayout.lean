import LeanGtk.Spec.Correctness.ControlLayout

/-! # Scale-independent control geometry (Plan.md §4.5 L-8, L-9) -/

namespace LeanGtk.Proofs

open MeasuredTree

/-- Combine exact placement and padding with preservation of every grapheme. -/
theorem control_natural : Spec.control_natural := by
  intro lim t field e
  have fit := control_tight t field e
  obtain ⟨size,clip,overflow,para⟩ := control_fits t field e _ fit
  refine ⟨size,clip,overflow,para,?_,?_⟩
  · rw [para,TextLeaf.natural,Paragraph.partition,TextLeaf.scaled_text]
  · rw [para]
    simp only [Box.w,Box.h,size]
    exact control_padding t field e

/-- Attachment passes the same full paragraph and absolute origin to paint. -/
theorem control_presentation : Spec.control_presentation := by
  intro μ lim m t b origin clip out kind text h
  rw [MeasuredTree.attach] at h
  simp only [text,Option.map_some,Option.getD_some,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      rcases kind with k | k <;> simp [k]

/-- Actual measured buttons and fields satisfy the target check. -/
theorem control_targets : Spec.control_targets := by
  intro lim t field e c hw hh
  cases layout_valid (control t field) e c with
  | intro fits _ _ _ => exact ⟨fits,control_target t field e c ⟨hw,hh⟩⟩

end LeanGtk.Proofs

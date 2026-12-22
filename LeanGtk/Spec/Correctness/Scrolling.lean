import LeanGtk.Layout.Scroll

/-! # Static scroll geometry (Plan.md §4.5 L-10) -/

namespace LeanGtk.Spec

open Scroll

/-- PRIMARY SPEC
Arbitrary requested positions clamp to the content interval, and resizing either
extent keeps the previous offset up to the new maximum (L-10). -/
def scroll_offset : Prop :=
  ∀ (a : Axis) (x : Len) (s : Scroll.State),
    0 ≤ a.clamp x ∧ a.clamp x ≤ max 0 (a.content - a.viewport) ∧
    (s.resize a).offset = min s.offset (max 0 (a.content - a.viewport)) ∧
    0 ≤ (s.resize a).offset ∧ (s.resize a).offset ≤ max 0 (a.content - a.viewport)

/-- PRIMARY SPEC
The thumb stays on its track even for out-of-range requested offsets. A dragged
thumb always gives an offset within the scroll range (L-10). -/
def scroll_thumb : Prop :=
  ∀ (b : Bar) (x : Len), 0 ≤ b.thumb ∧ 0 ≤ b.position x ∧
    b.position x + b.thumb ≤ b.length ∧ 0 ≤ b.offsetAt x ∧
    b.offsetAt x ≤ max 0 (b.axis.content - b.axis.viewport)

/-- PRIMARY SPEC
Both directions preserve order, including saturation and rounding to logical subpixels
(L-10). -/
def scroll_mono : Prop :=
  ∀ (b : Bar) (x y : Len), x ≤ y →
    b.axis.clamp x ≤ b.axis.clamp y ∧ b.position x ≤ b.position y ∧ b.offsetAt x ≤ b.offsetAt y

/-- SECONDARY SPEC
Nondegenerate travel reaches the far endpoint exactly in each direction (L-10). -/
def scroll_end : Prop :=
  ∀ b : Bar, (0 < b.axis.maxOffset → b.position b.axis.maxOffset = b.travel) ∧
    (0 < b.travel → b.offsetAt b.travel = b.axis.maxOffset)

end LeanGtk.Spec

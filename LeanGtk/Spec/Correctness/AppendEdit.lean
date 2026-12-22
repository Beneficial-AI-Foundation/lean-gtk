import LeanGtk.Text.Fast.Insert

/-! # End insertion preserves editing semantics (Plan.md §4.4 T-3, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For every edit, direct append with fallback returns exactly the reference
buffer or the same error, including the attempted and allowed byte counts
on a rejected insertion (T-3, P-1). -/
def appendEdit_apply : Prop :=
  @TextBuffer.apply = @TextBuffer.applyFast

/-- PRIMARY SPEC
With a collapsed selection at the end, a successful direct insertion
appends the original strings and places both endpoints after the final
grapheme of the complete text, even across a joining boundary (T-3). -/
def appendEdit_selection : Prop :=
  ∀ {lim} (b : TextBuffer lim) s, b.start = b.length →
    b.appendText s = b.apply (.insert s) ∧
    ∀ next, b.appendText s = .ok next →
      next.text = b.text ++ s ∧ next.anchor = next.length ∧ next.caret = next.length

end LeanGtk.Spec

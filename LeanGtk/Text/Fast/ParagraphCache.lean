import LeanGtk.Text.Fast.ShapeCache
import LeanGtk.Text.Paragraph

/-!
# Bounded paragraph layout cache (Plan.md §4 P-3, §4.4 T-6, §8.4)

Each retained paragraph carries a certified simple shaping entry for one
immutable fallback chain. A full hit needs the same text, size and entire
ParagraphStyle, including the distinction between unbounded and zero width.
On a style miss we can rewrap a resident run without shaping again. Each
style consumes a slot, and fonts change only through a cold cache.
-/

namespace LeanGtk

variable {lim : Limits}

/-- A shaped input and its exact line placement for one style. -/
structure ParagraphCache.Entry (fonts : Fallback lim) (maxBytes : Nat)
    extends ShapeCache.Entry fonts maxBytes where
  style : ParagraphStyle
  paragraph : Paragraph lim
  placed : paragraph = Paragraph.layout run style

/-- Newest insertion first. The per-entry budget counts UTF-8 source bytes. -/
structure ParagraphCache (fonts : Fallback lim) (slots maxBytes : Nat) where
  entries : List (ParagraphCache.Entry fonts maxBytes)
  bound : entries.length ≤ slots

namespace ParagraphCache

variable {fonts : Fallback lim} {slots maxBytes : Nat}

/-- Start with no layouts. Setting slots to zero disables retention. -/
def empty (fonts : Fallback lim) (slots maxBytes : Nat) : ParagraphCache fonts slots maxBytes :=
  ⟨[], Nat.zero_le _⟩

/-- Reset both shaping and layout when a font or the fallback order changes. -/
def reset (_ : ParagraphCache fonts slots maxBytes) (next : Fallback lim) :
    ParagraphCache next slots maxBytes :=
  empty next slots maxBytes

/-- Drop selected keys. For instance, an edit can invalidate all widths of one string. -/
def invalidate (c : ParagraphCache fonts slots maxBytes)
    (drop : Len → String → ParagraphStyle → Bool) : ParagraphCache fonts slots maxBytes :=
  ⟨c.entries.filter (fun e => !drop e.size e.text e.style),
    Nat.le_trans (List.length_filter_le _ _) c.bound⟩

/-- A full hit returns the retained paragraph, including line breaks and baselines. -/
def lookup (c : ParagraphCache fonts slots maxBytes) (size : Len) (text : String)
    (style : ParagraphStyle) : Option (Paragraph lim) :=
  (c.entries.find? fun e =>
    decide (e.size = size ∧ e.style = style ∧ e.text = text)).map Entry.paragraph

/-- Reuse shaping across style variants. Only the exact font size and text may match. -/
def resolve (c : ParagraphCache fonts slots maxBytes) (size : Len) (text : String) :
    Result (ShapedRun lim) :=
  match c.entries.find? (fun e => decide (e.size = size ∧ e.text = text)) with
  | some e => .ok e.run
  | none => shape fonts size text

/-- Even when rewrapping a cached run, the shaping input is exact. -/
theorem resolve_eq (c : ParagraphCache fonts slots maxBytes) (size : Len) (text : String) :
    c.resolve size text = shape fonts size text := by
  unfold resolve
  split
  · rename_i e found
    have same := List.find?_some found
    simp only [decide_eq_true_eq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact e.correct.symm
  · rfl

/-- Preserve full results on every miss. Errors and oversized strings leave the cache alone. -/
def get (c : ParagraphCache fonts slots maxBytes) (size : Len) (text : String)
    (style : ParagraphStyle) : Result (Paragraph lim) × ParagraphCache fonts slots maxBytes :=
  match c.lookup size text style with
  | some p => (.ok p, c)
  | none =>
    match ok : c.resolve size text with
    | .error e => (.error e, c)
    | .ok run =>
      let p := Paragraph.layout run style
      if fits : text.utf8ByteSize ≤ maxBytes then
        let shaped : ShapeCache.Entry fonts maxBytes :=
          ⟨size, text, run, fits, (c.resolve_eq size text).symm.trans ok⟩
        let e : Entry fonts maxBytes := ⟨shaped, style, p, rfl⟩
        (.ok p, ⟨(e :: c.entries).take slots, List.length_take_le _ _⟩)
      else (.ok p, c)

end ParagraphCache
end LeanGtk

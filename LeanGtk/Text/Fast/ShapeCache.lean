import LeanGtk.Text.Shape

/-!
# Bounded simple shaping cache (Plan.md §4 P-3, §8.4)

Each cache belongs to one immutable fallback chain, including its parsed
faces, order and limits. A key is the exact logical size and source string.
Lookup reads only the keys and retained run. The equality certificate is
erased. The caller chooses a slot count and per-entry UTF-8 byte limit.
Successful misses displace the oldest insertion first. This cache is for
`shape` only. Advanced shaping has additional inputs.
-/

namespace LeanGtk

variable {lim : Limits}

/-- One successful result, including every glyph's face and metrics. -/
structure ShapeCache.Entry (fonts : Fallback lim) (maxBytes : Nat) where
  size : Len
  text : String
  run : ShapedRun lim
  fits : text.utf8ByteSize ≤ maxBytes
  correct : shape fonts size text = .ok run

/-- A newest-first list with fixed capacity, indexed by the entire font chain. -/
structure ShapeCache (fonts : Fallback lim) (slots maxBytes : Nat) where
  entries : List (ShapeCache.Entry fonts maxBytes)
  bound : entries.length ≤ slots

namespace ShapeCache

variable {fonts : Fallback lim} {slots maxBytes : Nat}

/-- Start cold. Zero slots disables caching while preserving shaping errors. -/
def empty (fonts : Fallback lim) (slots maxBytes : Nat) : ShapeCache fonts slots maxBytes :=
  ⟨[], Nat.zero_le _⟩

/-- Changing any face or its precedence discards all entries. -/
def reset (_ : ShapeCache fonts slots maxBytes) (next : Fallback lim) :
    ShapeCache next slots maxBytes :=
  empty next slots maxBytes

/-- Probe without running the shaper or changing replacement order. -/
def lookup (c : ShapeCache fonts slots maxBytes) (size : Len) (text : String) :
    Option (ShapedRun lim) :=
  (c.entries.find? fun e => decide (e.size = size ∧ e.text = text)).map Entry.run

/-- Forget all sizes of one source after an edit. -/
def invalidate (c : ShapeCache fonts slots maxBytes) (text : String) :
    ShapeCache fonts slots maxBytes :=
  ⟨c.entries.filter (fun e => e.text != text), Nat.le_trans (List.length_filter_le _ _) c.bound⟩

/-- Retain an exact success when it fits. Oversized runs bypass the cache. -/
def remember (c : ShapeCache fonts slots maxBytes) (size : Len) (text : String)
    (run : ShapedRun lim) (ok : shape fonts size text = .ok run) :
    ShapeCache fonts slots maxBytes :=
  if fits : text.utf8ByteSize ≤ maxBytes then
    ⟨(Entry.mk size text run fits ok :: c.entries).take slots, List.length_take_le _ _⟩
  else c

/-- Shape on a miss. Errors leave even a full cache untouched. -/
def get (c : ShapeCache fonts slots maxBytes) (size : Len) (text : String) :
    Result (ShapedRun lim) × ShapeCache fonts slots maxBytes :=
  match c.lookup size text with
  | some run => (.ok run, c)
  | none =>
    match ok : shape fonts size text with
    | .error e => (.error e, c)
    | .ok run => (.ok run, c.remember size text run ok)

end ShapeCache
end LeanGtk

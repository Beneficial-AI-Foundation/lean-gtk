<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Text editing

`TextField` needs none of this. `TextEditor.editable` shows an `EditorLayout`, which an
application builds from its text.

[All pages](README.md)

## LeanGtk.Text.Buffer

Defined in [LeanGtk/Text/Buffer.lean](../../LeanGtk/Text/Buffer.lean).

### `TextBuffer`

```lean
structure TextBuffer (lim : Limits) : Type
```

A text snapshot with its exact segmentation, size limit and two bounded positions.

- `text : String`
- `clusters : Array String`
- `anchor : Nat`
- `caret : Nat`
- `bytes_le : text.utf8ByteSize ≤ lim.paragraphBytes` — A proof.
- `segmented : clusters = Grapheme.clusters text` — A proof.
- `anchor_le : anchor ≤ clusters.size` — A proof.
- `caret_le : caret ≤ clusters.size` — A proof.

### `TextBuffer.ofString`

```lean
def TextBuffer.ofString (lim : Limits) (s : String) : Result (TextBuffer lim)
```

Create a buffer with no selection and the caret at the end.

### `TextBuffer.length`

```lean
def TextBuffer.length {lim : Limits} (b : TextBuffer lim) : Nat
```

Number of extended grapheme clusters in the buffer.

### `TextBuffer.selected`

```lean
def TextBuffer.selected {lim : Limits} (b : TextBuffer lim) : String
```

The selected text, in logical order.

### `TextBuffer.select`

```lean
def TextBuffer.select {lim : Limits} (b : TextBuffer lim) (anchor caret : Nat) : TextBuffer lim
```

Set both endpoints, clamping requests beyond the buffer to the end.

## LeanGtk.Text.EditorLayout

Defined in [LeanGtk/Text/EditorLayout.lean](../../LeanGtk/Text/EditorLayout.lean).

### `EditorLayout`

```lean
structure EditorLayout (lim : Limits) : Type
```

A reflowed buffer with a visible active endpoint. Retain the paragraph for
navigation, search highlights and painting without another shaping pass.

- `buffer : TextBuffer lim`
- `paragraph : Paragraph lim`
- `viewport : Size`
- `affinity : Affinity`
- `scroll : Point`
- `caret : Rect`

### `EditorLayout.make`

```lean
def EditorLayout.make {lim : Limits} (fonts : Fallback lim) (buffer : TextBuffer lim)
    (viewport : Size) (fontSize : Len := 16) (lineHeight : Len := 0)
    (previous : Point := { x := 0, y := 0 }) (affinity : Affinity := Affinity.downstream)
    : Result (EditorLayout lim)
```

Wrap at allowed break opportunities, retaining a line for an empty buffer
and after a terminal separator. The window excludes any surrounding padding.

### `EditorLayout.resize`

```lean
def EditorLayout.resize {lim : Limits} (e : EditorLayout lim) (viewport : Size) : EditorLayout lim
```

Resize without reshaping and keep the current scroll where possible.

### `EditorLayout.move`

```lean
def EditorLayout.move {lim : Limits} (e : EditorLayout lim) (index : Nat)
    (affinity : Affinity := Affinity.downstream) (extend : Bool := false)
    : EditorLayout lim
```

Place the moving endpoint at a requested boundary, optionally extending
from the original anchor. The buffer clamps out-of-range positions.

## LeanGtk.Text.Search

Defined in [LeanGtk/Text/Search.lean](../../LeanGtk/Text/Search.lean).

### `TextSearch.Mode`

```lean
inductive TextSearch.Mode : Type
```

Literal comparison with optional ASCII case folding. No normalization.

`.exact`, `.ignoreAsciiCase`

### `TextSearch.Range`

```lean
structure TextSearch.Range : Type
```

Half-open extended-grapheme offsets suitable for selection in a text buffer.

- `start : Nat`
- `stop : Nat`

### `TextSearch.Results`

```lean
structure TextSearch.Results (lim : Limits) : Type
```

Retain the searched snapshot, the checked ranges and the combined
number of grapheme comparisons in preprocessing and matching.

- `source : TextBuffer lim`
- `query : String`
- `mode : TextSearch.Mode`
- `hits : Array TextSearch.Range`
- `comparisons : Nat`
- `queryBound : query.utf8ByteSize ≤ lim.paragraphBytes` — A proof.
- `hitBound : hits.size ≤ lim.children` — A proof.
- `work : comparisons ≤ 2 * ((Grapheme.clusters query).size + source.length)` — A proof.
- `valid : ∀ (r : TextSearch.Range), r ∈ hits → TextSearch.Matches source query mode r` — A proof.

### `TextSearch.find`

```lean
def TextSearch.find {lim : Limits} (b : TextBuffer lim) (query : String)
    (mode : TextSearch.Mode := TextSearch.Mode.exact) : Result (TextSearch.Results lim)
```

Find leftmost nonoverlapping occurrences in source order. The source and
query each obey the paragraph byte limit. Exceeding the hit budget returns a
limit error instead of a truncated count.

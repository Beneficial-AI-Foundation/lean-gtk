import LeanGtk.Text.Fast.Rope

/-! # Piece-table representation guarantees (Plan.md §4.4 T-3, §8.4 P-2) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-2. Every table denotes an exact grapheme buffer with bounded endpoints
and bounded, nonempty pieces. The cached length counts bytes and clusters.
A contextual representation keeps the full reference invariant. -/
def rope_valid : Prop :=
  ∀ {lim : Limits} (r : Rope.Buffer lim),
    r.abs.Valid ∧ match r with
    | .contextual b => b.Valid
    | .table t =>
      t.abs.length = t.size ∧ t.abs.text.utf8ByteSize = t.size ∧
      t.abs.text.toList = Rope.contents t.pieces ∧
      (∀ p ∈ t.pieces, 0 < p.count ∧ p.first + p.count ≤ p.source.size)

/-- PRIMARY SPEC
P-2, T-3. Creation, importing, compacting and every individual command
simulate the same reference operations, including byte-limit failures. -/
def rope_simulation : Prop :=
  ∀ (lim : Limits),
    (∀ s, (Rope.ofString lim s).map Rope.Buffer.abs = TextBuffer.ofString lim s) ∧
    (∀ b : TextBuffer lim, (Rope.ofBuffer b).abs = b) ∧
    (∀ r : Rope.Buffer lim, r.compact.abs = r.abs ∧
      ∀ e, (r.apply e).map Rope.Buffer.abs = r.abs.apply e)

/-- SECONDARY SPEC
P-2. Every command history has the same first error or final snapshot. -/
def rope_history : Prop :=
  ∀ {lim : Limits} (r : Rope.Buffer lim) (edits : List Edit),
    (r.applyAll edits).map Rope.Buffer.abs = edits.foldlM TextBuffer.apply r.abs

/-- SECONDARY SPEC
S-4, T-3. The piece table has at most one piece for each character, whatever edits made it, so the loops over its
pieces have at most as many rounds as the limit for the bytes of a text. -/
def rope_pieces_bounded : Prop :=
  ∀ {lim : Limits} (t : Rope.Table lim), t.pieces.length ≤ t.size ∧ t.size ≤ lim.paragraphBytes

end LeanGtk.Spec

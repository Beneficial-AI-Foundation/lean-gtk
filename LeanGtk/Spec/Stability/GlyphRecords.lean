import LeanGtk.Text.Font.Glyf

/-! # Location and glyph record bounds (Plan.md §4.4 T-5) -/

namespace LeanGtk.Spec

open Sfnt.Glyf

/-- PRIMARY SPEC
Every decoded glyph has an index inside the face. A simple glyph contains at most the
configured number of points across all contours. A composite references only glyphs
inside this face, before expansion or cycle detection (T-5). -/
def glyph_record_valid : Prop :=
  ∀ (lim : Limits) (n : Nat) (f : Font lim n) (gid : Nat) (g : Glyph),
    f.glyph gid = .ok g → gid < n ∧
      match g.shape with
      | .empty => True
      | .simple cs => numPoints cs ≤ lim.glyphPoints
      | .composite parts => ∀ c ∈ parts, c.glyph < n

/-- PRIMARY SPEC
A glyph slice has the length of its checked interval, with ordered endpoints inside the
font byte limit. The location index has exactly one interval per glyph (T-5). -/
def glyph_slice_bounds : Prop :=
  ∀ (lim : Limits) (n : Nat) (f : Font lim n) (gid : Nat) (b : ByteArray),
    f.slice gid = some b → gid < n ∧ f.spans.size = n ∧ f.data.size ≤ lim.fontBytes ∧
      ∃ r, f.spans[gid]? = some r ∧ r.start ≤ r.stop ∧ r.stop ≤ f.data.size ∧ b.size = r.stop - r.start

/-- SECONDARY SPEC
Both short and long loca offsets are wholly contained in the supplied slice (T-5). -/
def glyph_loca_read : Prop :=
  ∀ (loca : ByteArray) (long : Bool) (k v : Nat), locaAt loca long k = some v →
    (if long then 4 else 2) * (k+1) ≤ loca.size

end LeanGtk.Spec

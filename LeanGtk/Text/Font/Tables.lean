import LeanGtk.Text.Font.Cmap
import LeanGtk.Text.Font.Metrics
import LeanGtk.Text.Font.Name
import LeanGtk.Text.Font.Post

/-!
# Validated font tables (Plan.md §4.4 T-5)

One maximum-profile glyph count governs all lookups. Outlines and kerning can be added
to this face using checked slices of the original file via `directory.table`.
-/

namespace LeanGtk.Sfnt

/-- A parsed TrueType face up to the outline boundary. -/
structure Tables where
  directory : Directory
  metrics : Metrics directory.numGlyphs
  names : NameTable
  post : Post directory.numGlyphs
  cmap : Cmap
  /-- The character map was parsed from this face's directory. -/
  cmap_ok : directory.cmap = .ok cmap

private def assemble (d : Directory) : Result {t : Tables // t.directory = d} := do
  let metrics ← d.metrics
  let names ← d.names
  let post ← d.post
  match h : d.cmap with
  | .error e => throw e
  | .ok cmap => return ⟨⟨d, metrics, names, post, cmap, h⟩, rfl⟩

/-- Load the mandatory horizontal metrics, names, post, and cmap. OS/2 is validated
when present, allowing older TrueType faces to use the horizontal header as fallback. -/
def Directory.tables (d : Directory) : Result Tables := do
  return (← assemble d).val

/-- The table loader preserves the source directory and all of its byte-range checks. -/
theorem Directory.tables_directory {d : Directory} {t : Tables} (h : d.tables = .ok t) :
    t.directory = d := by
  unfold tables at h
  cases ha : assemble d with
  | error e => rw [ha] at h; cases h
  | ok out => rw [ha] at h; cases h; exact out.property

/-- Parse one face from a file, enforcing the file limit before reading its directory. -/
def parseTablesAt (lim : Limits) (bytes : ByteArray) (dir : Nat) : Result Tables := do
  let d ← parseAt lim bytes dir
  d.tables

/-- Load a standalone TrueType face's checked tables. -/
def parseTables (lim : Limits) (bytes : ByteArray) : Result Tables := parseTablesAt lim bytes 0

/-- Successful parsing retains exactly the directory that passed the input checks. -/
theorem parseTablesAt_directory {lim : Limits} {bytes : ByteArray} {dir : Nat} {t : Tables}
    (h : parseTablesAt lim bytes dir = .ok t) : parseAt lim bytes dir = .ok t.directory := by
  unfold parseTablesAt at h
  cases hd : parseAt lim bytes dir with
  | error e => rw [hd] at h; cases h
  | ok d =>
    rw [hd] at h
    rw [Directory.tables_directory (d := d) (t := t) h]

namespace Tables

/-- The number of glyphs, including glyph zero. -/
def numGlyphs (t : Tables) : Nat := t.directory.numGlyphs

/-- The scale denominator for font-unit coordinates and advances. -/
def unitsPerEm (t : Tables) : Nat := t.directory.head.unitsPerEm

/-- Map a Unicode scalar to a nonzero glyph. -/
def glyphOfUnicode (t : Tables) (u : Nat) : Option Nat := t.cmap.glyphOfUnicode u

/-- Resolve a PostScript glyph name, if this face supplies one. -/
def glyphOfName (t : Tables) (name : String) : Option Nat := t.post.glyphOfName name

/-- The glyph's advance in font design units. -/
def advanceOfGlyph (t : Tables) (gid : Nat) : Option Nat := t.metrics.advanceOfGlyph gid

/-- A Unicode or PostScript lookup yields a nonzero glyph of this face. -/
theorem glyph_lt (t : Tables) {gid : Nat}
    (h : (∃ u, t.glyphOfUnicode u = some gid) ∨ (∃ name, t.glyphOfName name = some gid)) :
    0 < gid ∧ gid < t.numGlyphs := by
  rcases h with ⟨u,hu⟩ | ⟨s,hs⟩
  · have hc := Cmap.glyphOfUnicode_lt (f := t.cmap) (u := u) hu
    rw [Directory.cmap_glyphs t.cmap_ok] at hc
    exact hc
  · exact Post.glyphOfName_lt (f := t.post) (name := s) hs

/-- Every valid glyph has an advance. In particular, this applies to glyph zero as well
as each successful lookup. -/
theorem advance_iff (t : Tables) (gid : Nat) :
    (∃ w, t.advanceOfGlyph gid = some w) ↔ gid < t.numGlyphs := by
  constructor
  · rintro ⟨w, hw⟩
    exact Metrics.advanceOfGlyph_lt (f := t.metrics) hw
  · intro hg
    obtain ⟨w, _, hw, _⟩ := t.metrics.metric_exists gid hg
    exact ⟨w, hw⟩

/-- The character map's checked records refer to a slice of this same file. -/
theorem cmap_bytes (t : Tables) : t.directory.table "cmap" = some t.cmap.bytes := by
  have h := t.cmap_ok
  unfold Directory.cmap Directory.requireTable need at h
  cases hc : t.directory.table "cmap" with
  | none => rw [hc] at h; cases h
  | some b =>
    rw [hc] at h
    rw [(parseCmap_info (d := b) (numGlyphs := t.numGlyphs) (c := t.cmap) h).1]

end Tables
end LeanGtk.Sfnt

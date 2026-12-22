import LeanGtk.Text.Fast.AtlasRead
import LeanGtk.Text.Fast.GlyphCache

/-!
# Glyph runs with persistent packed coverage (Plan.md §4.3 R-9, §4.12 P-1/P-3, §8.4)

Use the exact device-space key from GlyphCache. Paint and clip holes can
change between hits because blending still uses the current paint and clip.
Only the page stores coverage bytes between calls. On a miss use the fresh
mask directly and try to pack it for later calls. A full page bypasses new
entries until the caller starts another page.
-/

namespace LeanGtk

/-- Per-glyph metadata, with an independent cap on retained path commands. -/
structure AtlasCache.Entry (maxCommands : Nat) where
  glyph : OutlineGlyph
  window : IRect
  bounds : IRect
  region : GlyphAtlas.Region
  bounded : glyph.outline.cmds.size ≤ maxCommands

/-- A coverage source with the exact device bounds used to restrict painting. -/
structure AtlasCache.Coverage where
  bounds : IRect
  read : Int → Int → UInt8

/-- Use a standalone mask until the next lookup. -/
def AtlasCache.fresh (m : Mask) : Coverage := ⟨m.bounds, m.get⟩

/-- A bounded page and an index of exact glyph keys. The coherence proof
relates every resident handle to fresh rasterization on the current page. -/
structure AtlasCache (w h slots maxCommands : Nat) where
  page : GlyphAtlas w h slots
  entries : Array (AtlasCache.Entry maxCommands)
  bounded : entries.size ≤ slots
  coherent : ∀ e ∈ entries, e.region ∈ page.regions ∧
    (⟨e.bounds, page.get e.region⟩ : AtlasCache.Coverage) =
      AtlasCache.fresh (TextPaint.glyphMask e.glyph e.window)

namespace AtlasCache

variable {w h slots maxCommands : Nat}

/-- Allocate a blank page of trusted dimensions with no retained keys. -/
def empty (w h slots maxCommands : Nat) : AtlasCache w h slots maxCommands :=
  ⟨.empty w h slots, #[], Nat.zero_le _, by simp⟩

/-- Compare the window and full transform before the potentially long path. -/
def lookup (c : AtlasCache w h slots maxCommands) (g : OutlineGlyph) (window : IRect) :
    Option Coverage :=
  (c.entries.find? fun e => decide (e.window = window ∧ e.glyph.placement = g.placement ∧
    e.glyph.outline = g.outline)).map fun e => ⟨e.bounds, c.page.get e.region⟩

/-- An exact-key hit gives both the bounds and the read function of a fresh mask. -/
theorem lookup_eq (c : AtlasCache w h slots maxCommands) (g : OutlineGlyph)
    (window : IRect) (v : Coverage) (hit : c.lookup g window = some v) :
    v = fresh (TextPaint.glyphMask g window) := by
  unfold lookup at hit
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  have same := Array.find?_some found
  simp only [decide_eq_true_eq] at same
  have eq : e.glyph = g := congr (congrArg OutlineGlyph.mk same.2.2) same.2.1
  rw [← eq, ← same.1]
  exact (c.coherent e (Array.mem_of_find?_eq_some found)).2

private def insert (c : AtlasCache w h slots maxCommands) (g : OutlineGlyph) (window : IRect)
    (m : Mask) (correct : m = TextPaint.glyphMask g window) : AtlasCache w h slots maxCommands :=
  if fits : c.entries.size < slots ∧ g.outline.cmds.size ≤ maxCommands then
    match hit : c.page.pack m with
    | none => c
    | some (r, page) =>
      let e : Entry maxCommands := ⟨g, window, m.bounds, r, fits.2⟩
      ⟨page, c.entries.push e, by rw [Array.size_push]; exact fits.1, by
        intro k hk
        rcases Array.mem_push.mp hk with old | rfl
        · obtain ⟨mem, eq⟩ := c.coherent k old
          obtain ⟨next, reads⟩ := GlyphAtlas.pack_old hit mem
          exact ⟨next, by rw [funext fun x => funext (reads x), eq]⟩
        · obtain ⟨mem, reads⟩ := GlyphAtlas.pack_new hit
          refine ⟨mem, ?_⟩
          dsimp only [e, fresh]
          rw [funext fun x => funext (reads x), correct]⟩
  else c

/-- Hits read from the atlas. Misses rasterize once even when packing fails. -/
def get (c : AtlasCache w h slots maxCommands) (g : OutlineGlyph) (window : IRect) :
    Coverage × AtlasCache w h slots maxCommands :=
  match c.lookup g window with
  | some v => (v, c)
  | none =>
    let m := TextPaint.glyphMask g window
    (fresh m, insert c g window m rfl)

/-- Cached and uncached coverage sources agree as functions on all pixels. -/
theorem get_eq (c : AtlasCache w h slots maxCommands) (g : OutlineGlyph) (window : IRect) :
    (c.get g window).1 = fresh (TextPaint.glyphMask g window) := by
  unfold get
  split
  · exact c.lookup_eq _ _ _ (by assumption)
  · rfl

/-- A fitting miss is immediately reusable without rasterizing again. -/
theorem get_lookup (c : AtlasCache w h slots maxCommands) (g : OutlineGlyph) (window : IRect)
    (miss : c.lookup g window = none) (space : c.entries.size < slots)
    (cap : g.outline.cmds.size ≤ maxCommands) {r page}
    (packed : c.page.pack (TextPaint.glyphMask g window) = some (r, page)) :
    (c.get g window).2.lookup g window = some (fresh (TextPaint.glyphMask g window)) := by
  simp only [get, miss, insert, space, cap, and_self, ↓reduceDIte]
  split
  · rename_i failed
    rw [packed] at failed
    contradiction
  · rename_i region next hit
    have reads := (GlyphAtlas.pack_new hit).2
    unfold lookup at miss ⊢
    rw [Option.map_eq_none_iff] at miss
    simp only [Array.find?_push, miss]
    simp [funext fun x => funext (reads x), fresh]

private def draw (paint : Paint) (clip : IRegion) (s : Surface) (v : Coverage) : Surface :=
  s.mapRegion (clip ∩ GRegion.ofRect v.bounds) fun p dst =>
    over₈ ((DisplayList.samplePaint Aff.id p paint).modulate (v.read p.1 p.2)) dst

private def step (paint : Paint) (clip : IRegion)
    (state : Surface × AtlasCache w h slots maxCommands) (g : OutlineGlyph) :
    Surface × AtlasCache w h slots maxCommands :=
  let (s, c) := state
  let (v, next) := c.get g (clip.bounds ∩ s.bounds)
  (draw paint clip s v, next)

/-- Render a run in source order and keep the resulting page for later runs.
The initial pass canonicalizes destination pixels even for an empty run. -/
def render (c : AtlasCache w h slots maxCommands) (t : TextPaint) (clip : IRegion)
    (s : Surface) : Surface × AtlasCache w h slots maxCommands :=
  t.glyphs.foldl (step t.paint clip) (s.mapRegion clip fun _ color => color, c)

private theorem fold_eq (paint : Paint) (clip : IRegion) (gs : List OutlineGlyph)
    (s : Surface) (c : AtlasCache w h slots maxCommands) :
    (gs.foldl (step paint clip) (s, c)).1 =
      gs.foldl (fun dst g =>
        draw paint clip dst (fresh (TextPaint.glyphMask g (clip.bounds ∩ dst.bounds)))) s := by
  induction gs generalizing s c with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    simp only [step]
    rw [ih, get_eq]

/-- For every initial page, clip and background the packed run agrees
byte for byte with the reference display-list interpreter. -/
theorem render_eq (c : AtlasCache w h slots maxCommands) (t : TextPaint)
    (clip : IRegion) (s : Surface) :
    (c.render t clip s).1 = LeanGtk.render t.displayList clip s := by
  rw [← t.renderMasks_eq, render, TextPaint.renderMasks, ← Array.foldl_toList,
    ← Array.foldl_toList, fold_eq]
  rfl

end AtlasCache
end LeanGtk

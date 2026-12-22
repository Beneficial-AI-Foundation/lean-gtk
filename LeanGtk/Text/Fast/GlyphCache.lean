import LeanGtk.Text.Render

/-!
# Bounded glyph coverage (Plan.md §4.3 R-9, §4.12 P-3, §8.4)

A positioned outline carries the entire size and affine transform. Compare
both translations exactly, including fractional phase, and include the
raster window because it clips the returned mask. Paint is independent of
coverage. Callers can reuse the same entry with another brush.

Keep a newest-first prefix subject to a total coverage byte budget and a
slot limit, including empty masks. Cap the number of path commands per
entry independently. These are retention limits. The caller still supplies
validated outlines and a bounded device window as for TextPaint.glyphMask.
-/

namespace LeanGtk

/-- An atlas can retain this exact device mask and its erased freshness proof. -/
structure GlyphCache.Entry (maxCommands : Nat) where
  glyph : OutlineGlyph
  window : IRect
  mask : Mask
  commandBound : glyph.outline.cmds.size ≤ maxCommands
  correct : mask = TextPaint.glyphMask glyph window

/-- A FIFO cache with a bound on both coverage data and the number of keys. -/
structure GlyphCache (slots budget maxCommands : Nat) where
  entries : List (GlyphCache.Entry maxCommands)
  countBound : entries.length ≤ slots
  byteBound : (entries.map fun e => e.mask.data.size).sum ≤ budget

namespace GlyphCache
variable {slots budget maxCommands : Nat}

/-- Create an empty cache. Zero slots disables retention. -/
def empty (slots budget maxCommands : Nat) : GlyphCache slots budget maxCommands :=
  ⟨[], Nat.zero_le _, Nat.zero_le _⟩

/-- Check the window and transform before comparing the potentially long path. -/
def lookup (c : GlyphCache slots budget maxCommands) (g : OutlineGlyph) (window : IRect) :
    Option Mask :=
  (c.entries.find? fun e => decide (e.window = window ∧ e.glyph.placement = g.placement ∧
    e.glyph.outline = g.outline)).map Entry.mask

/-- The exact device-space key identifies every input of the rasterizer. -/
theorem lookup_eq (c : GlyphCache slots budget maxCommands) (g : OutlineGlyph)
    (window : IRect) (m : Mask) (hit : c.lookup g window = some m) :
    m = TextPaint.glyphMask g window := by
  unfold lookup at hit
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  have same := List.find?_some found
  simp only [decide_eq_true_eq] at same
  have eq : e.glyph = g :=
    congr (congrArg OutlineGlyph.mk same.2.2) same.2.1
  rw [← eq, ← same.1]
  exact e.correct

-- Charge each remaining entry once, stopping before the first overflow.
private def retain (rest rev : List (Entry maxCommands)) (count used : Nat)
    (hc : rev.length = count) (hu : (rev.map fun e => e.mask.data.size).sum = used)
    (hs : count ≤ slots) (hb : used ≤ budget) : GlyphCache slots budget maxCommands :=
  let finish := fun (_ : Unit) =>
    (⟨rev.reverse, by simpa [hc], by simpa [List.sum_reverse, hu]⟩ :
      GlyphCache slots budget maxCommands)
  match rest with
  | [] => finish ()
  | e :: es =>
    if ok : count+1 ≤ slots ∧ e.mask.data.size + used ≤ budget then
      retain es (e :: rev) (count+1) (e.mask.data.size + used)
        (by simp [hc]) (by simp [hu]) ok.1 ok.2
    else finish ()

private def insert (c : GlyphCache slots budget maxCommands) (g : OutlineGlyph)
    (window : IRect) (m : Mask) (correct : m = TextPaint.glyphMask g window) :
    GlyphCache slots budget maxCommands :=
  if fits : 0 < slots ∧ m.data.size ≤ budget ∧ g.outline.cmds.size ≤ maxCommands then
    let tail := retain (slots := slots-1) (budget := budget-m.data.size)
      c.entries [] 0 0 rfl rfl (Nat.zero_le _) (Nat.zero_le _)
    let e : Entry maxCommands := ⟨g,window,m,fits.2.2,correct⟩
    ⟨e :: tail.entries, by have := tail.countBound; simp; omega,
      by have := tail.byteBound; simp only [List.map_cons, List.sum_cons, e]; omega⟩
  else c

/-- Return the resident mask on a hit. On a miss rasterize once and bypass
retention when the new entry cannot fit, preserving earlier entries. -/
def get (c : GlyphCache slots budget maxCommands) (g : OutlineGlyph) (window : IRect) :
    Mask × GlyphCache slots budget maxCommands :=
  match c.lookup g window with
  | some m => (m, c)
  | none =>
    let m := TextPaint.glyphMask g window
    (m, insert c g window m rfl)

/-- A cache can be threaded through a renderer without changing the mask. -/
theorem get_eq (c : GlyphCache slots budget maxCommands) (g : OutlineGlyph) (window : IRect) :
    (c.get g window).1 = TextPaint.glyphMask g window := by
  unfold get
  split
  · exact c.lookup_eq _ _ _ (by assumption)
  · rfl

/-- Every fitting result, including a newly rasterized one, is immediately reusable. -/
theorem get_lookup (c : GlyphCache slots budget maxCommands) (g : OutlineGlyph)
    (window : IRect) (hs : 0 < slots) (hb : (TextPaint.glyphMask g window).data.size ≤ budget)
    (hk : g.outline.cmds.size ≤ maxCommands) :
    (c.get g window).2.lookup g window = some (TextPaint.glyphMask g window) := by
  unfold get
  split
  · rename_i m hit
    rw [← c.lookup_eq g window m hit]
    exact hit
  · simp [insert, hs, hb, hk, lookup]

end GlyphCache
end LeanGtk

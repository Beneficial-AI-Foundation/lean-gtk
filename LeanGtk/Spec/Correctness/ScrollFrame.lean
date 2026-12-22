import LeanGtk.App.Fast.Scroll

/-! # Scroll presentation and translated tiles (Plan.md §8.4 R-7, P-1, P-3) -/

namespace LeanGtk.Spec
open Presentation

/-- PRIMARY SPEC
Every accepted page displacement yields a byte-identical fresh surface
after copying the overlap and repainting the exposed strip (R-7, P-1). -/
def scroll_frame_raster : Prop :=
  ∀ {t old} (p : PaintedTree) (plan : PageScroll t old p.displayList),
    scrollRaster p plan = fresh t p.displayList

/-- PRIMARY SPEC
The scroll selector with its normal fallback preserves the entire frame,
damage, native transfers and refusals of presentation (P-1, R-4). -/
def scroll_frame_present : Prop :=
  @Presentation.present = @Presentation.scrollPresent

/-- PRIMARY SPEC
A translated tile lookup succeeds exactly for cached source coordinates
and then returns the current front pixel (R-7, P-3). -/
def scroll_frame_read : Prop :=
  ∀ {s g slots} (tiles : ScrollTiles s g slots) x y,
    tiles.read x y = ((g.locate x (y - tiles.offset)).bind tiles.cache.lookup).map
      (fun _ => s.get x y)

/-- PRIMARY SPEC
A scroll advances the accumulated displacement and retains exactly the
tiles wholly covered in both viewports, preserving priority and pixels
even for shifts smaller than a tile (P-2, P-3, R-7). -/
def scroll_frame_tiles : Prop :=
  ∀ {old : Front} {g slots} (tiles : ScrollTiles old.surface g slots)
    (next : Front) (plan : PageScroll next.target old next.displayList),
    let result := tiles.retain next plan
    result.offset = tiles.offset + plan.dy ∧
    result.cache.entries.map (fun e => (e.key,e.image)) =
      (tiles.cache.entries.filter (fun e =>
        ScrollTiles.keep old.surface tiles.offset plan.dy (g.rect e.key))).map
          (fun e => (e.key,e.image))

/-- PRIMARY SPEC
Copying the clipped rows of a scrolling RGBA surface preserves the exact
transfer bytes, including partial-width uploads (P-1, R-10). -/
def scroll_frame_bytes : Prop :=
  ∀ s r, scrollBytes s r = Surface.rectBytes .rgba s r

end LeanGtk.Spec

import LeanGtk.Tree.Fast.Spans
import LeanGtk.App.Fast.Blit
import LeanGtk.Graphics.Fast.Solid

/-! # Clipped fresh presentation (Plan.md §4.3 R-1, R-4, R-10, §8.4 P-1)

A prepared tree cannot paint beyond its outer device clip. Start from a
packed solid canvas and visit only the visual bounds intersected with the
canvas. The immutable result can serve as its own full RGBA upload.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Presentation

variable {σ μ ε : Type} {lim : Limits}

/-- Prepare and run only the part of the display list inside the root clip.
The surface mapper intersects this rectangle with the device bounds. -/
def clippedRaster (t : Target) (p : PaintedTree) : Surface :=
  Spans.renderFresh p (.ofRect p.visualBounds) t.w t.h t.background

/-- Even with a translucent clear, skipping the margin preserves every byte. -/
theorem clippedRaster_eq (t : Target) (p : PaintedTree) :
    clippedRaster t p = fresh t p.displayList := by
  rw [clippedRaster,← Spans.renderFresh_eq,PaintedTree.render_eq,FastSolid.image_eq,fresh]
  have premul := Image.ofFn_premul t.w t.h (fun _ _ => t.background)
  apply Surface.ext_get (by simp) (by simp) (render_premul _ _ premul) (render_premul _ _ premul)
  intro x y
  rw [render_eq_denote _ _ _ (x,y),render_eq_denote _ _ _ (x,y)]
  simp only [GRegion.contains_ofRect,Surface.InB,Image.ofFn_w,Image.ofFn_h]
  by_cases h : p.visualBounds.contains ⟨x,y⟩
  · simp only [h,true_and]
    simp only [GRect.contains,and_self]
  · have same (c : Rgba) : ⟦p.displayList⟧ (x,y) c = c := by
      exact Classical.byContradiction fun ne => h (p.contains_ink (x,y) c ne)
    simp only [same,ite_self]

private def directShape : DisplayList → Bool
  | .clip (.rect _) (.container [.clip (.rect _) (.image _ .nearest)]) => true
  | _ => false

/-- Try the integer blit first. Keep the original direct-image and reusable
front paths. A cold, resized or forced frame gets the clipped solid canvas. -/
def surfaceChoice : RasterChoice σ μ ε lim := fun t previous f =>
  match blit? lim t f.displayList with
  | some s => some s
  | none =>
    if directShape f.displayList || previous.any (fun old => decide (reusable t old)) then none
    else some ⟨clippedRaster t f.painted,by rw [clippedRaster_eq,f.displayList_eq]⟩

/-- Optional full-surface and integer blit dispatch with packed RGBA transfer. -/
def surfacePresent (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) :=
  presentWith surfaceChoice t previous f

/-- Both side refusals, the frame, front, damage and every operation agree. -/
theorem present_eq_surfacePresent : @present = @surfacePresent := by
  funext σ μ ε lim
  exact presentWith_eq surfaceChoice

end LeanGtk.Presentation

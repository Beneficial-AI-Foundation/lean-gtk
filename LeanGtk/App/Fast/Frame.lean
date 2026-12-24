import LeanGtk.Tree.Fast.Cull
import LeanGtk.App.Fast.Reuse

/-! # Incremental presentation on reusable fronts (Plan.md §8.4 R-4, P-1, P-3)

The upload rectangle already covers every changed pixel. Clearing and
replaying that rectangle handles overlapping and disjoint damage alike.
Only the raster work expands to the hull. Presentation keeps exact damage.
-/

namespace LeanGtk.Presentation

variable {σ μ ε : Type} {lim : Limits}

private theorem fresh_premul (t : Target) (d : DisplayList) : (fresh t d).Premul :=
  render_premul _ _ (Image.ofFn_premul _ _ _)

private theorem front_premul (b : Front) : b.surface.Premul :=
  b.correct.symm ▸ fresh_premul b.target b.displayList

/-- Reuse unchanged storage, start fresh for a complete upload, or clear
the cropped rows with a packed solid run and replay premultiplied spans. -/
def incrementalRaster (t : Target) (b : Front) (p : PaintedTree) : Surface :=
  let r := uploadRect b.surface (dirty t (some b) p.displayList)
  if r.IsEmpty then b.surface
  else if r = b.surface.bounds then clippedRaster t p
  else Occlusion.renderPremul p (.ofRect r) (FastSolid.fillRect b.surface r t.background)
    (by rw [FastSolid.fillRect_eq]; exact Surface.fillRect_premul (front_premul b) _ _)

/-- Outside the upload rectangle the previous front already has the desired
pixels. Inside, the packed clear supplies the exact fresh background. -/
theorem incrementalRaster_eq (t : Target) (b : Front) (p : PaintedTree) (ok : reusable t b) :
    incrementalRaster t b p = fresh t p.displayList := by
  let d := p.displayList
  let delta := dirty t (some b) d
  let r := uploadRect b.surface delta
  have hw : b.surface.w = t.w := by rw [b.correct]; simp [fresh,ok.2.1]
  have hh : b.surface.h = t.h := by rw [b.correct]; simp [fresh,ok.2.2.1]
  have same (x y : Int) (outside : ¬ r.contains ⟨x,y⟩) :
      b.surface.get x y = (fresh t d).get x y := by
    by_cases hin : b.surface.InB x y
    · apply Classical.byContradiction
      intro ne
      have hd : delta.contains (x,y) := changed_dirty t b d x y
        (by simpa [fresh,Surface.InB,hw,hh] using hin) ne
      have hr : (delta.onSurface b.surface).contains ⟨x,y⟩ := by
        cases he : delta with
        | full => exact (GRegion.contains_ofRect ..).mpr hin
        | region g => rw [he] at hd; exact hd
      exact outside ((GRect.contains_inter ..).mpr ⟨GRegion.contains_bounds _ _ hr,hin⟩)
    · rw [Surface.get_of_not_inB hin,Surface.get_of_not_inB]
      simpa [fresh,Surface.InB,hw,hh] using hin
  unfold incrementalRaster
  dsimp only
  split
  · rename_i empty
    apply Surface.ext_get (by simp [fresh,hw]) (by simp [fresh,hh])
      (front_premul b) (fresh_premul _ _)
    exact fun x y => same x y ((GRect.isEmpty_iff r).mp empty _)
  split
  · exact clippedRaster_eq ..
  rw [Occlusion.renderPremul_eq,← Spans.renderPremul_eq,PaintedTree.render_eq,FastSolid.fillRect_eq]
  apply Surface.ext_get (by simp [fresh,hw]) (by simp [fresh,hh])
    (render_premul _ _ (Surface.fillRect_premul (front_premul b) _ _)) (fresh_premul _ _)
  intro x y
  rw [render_eq_denote _ _ _ (x,y),Surface.get_fillRect]
  by_cases inside : r.contains ⟨x,y⟩
  · have hin : b.surface.InB x y := ((GRect.contains_inter ..).mp inside).2
    have hb : (b.surface.fillRect r t.background).InB x y := by simpa [Surface.InB] using hin
    rw [Buf.ite_pos ⟨(GRegion.contains_ofRect ..).mpr inside,hb⟩,Buf.ite_pos ⟨inside,hin⟩]
    have h : (fresh t d).InB x y := by simpa [fresh,Surface.InB,hw,hh] using hin
    have e := frame_get d t.background (fresh t d) x y h
    simpa [frame,Surface.bounds,fresh,d] using e.symm
  · rw [Buf.ite_neg (fun h => inside ((GRegion.contains_ofRect ..).mp h.1)),
        Buf.ite_neg (fun h => inside h.1)]
    exact same x y inside

/-- Retain the certified blit and fresh paths, delegating direct nearest
images to the original opacity check. -/
def incrementalChoice : RasterChoice σ μ ε lim := fun t prev f =>
  match reuseChoice t prev f with
  | some s => some s
  | none =>
    match prev, he : f.displayList with
    | _, .clip (.rect _) (.container [.clip (.rect _) (.image _ .nearest)]) => none
    | some b, _ =>
      if h : reusable t b then
        some ⟨incrementalRaster t b f.painted,by rw [incrementalRaster_eq t b _ h,← he,f.displayList_eq]⟩
      else none
    | none, _ => none

/-- Pack full RGBA transfers directly from the certified raster. -/
def incrementalPresent (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) :=
  presentWith incrementalChoice t prev f

/-- Inactive selector for paired evaluation at the runtime call site. -/
theorem present_eq_incrementalPresent : @present = @incrementalPresent := by
  funext σ μ ε lim
  exact presentWith_eq incrementalChoice

end LeanGtk.Presentation

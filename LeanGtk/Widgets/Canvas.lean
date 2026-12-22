import LeanGtk.View.Basic
import LeanGtk.Graphics.Render

/-! # A canvas of local drawing commands (Plan.md §4.3 R-1, §5.5)

The display list uses logical pixels relative to the top left of the canvas.
Layout supplies a snapped device frame. Tree paint places a rectangular clip
outside the custom drawing, so even a nested transform cannot expand the frame.
-/

namespace LeanGtk

/-- Translate to the snapped origin and scale the local coordinate system. -/
def Canvas.place (drawing : DisplayList) (frame : IRect) (scale : Scale) : DisplayList :=
  .transform ⟨scale.factor,0,0,scale.factor,frame.x0,frame.y0⟩ drawing

/-- Display user drawing commands at their logical size. The preferred size
controls layout, while the actual frame controls clipping. -/
def Canvas {μ : Type} (drawing : DisplayList) (size : Size)
    (label : Option String := none) : View μ :=
  .emit { kind := .custom "Canvas", props := {
    minimum := size, clipped := true, accessibilityLabel := label, accessibilityRole := some .image
    draw := some fun frame scale _ => Canvas.place drawing frame scale } }

/-- R-1 for the clipped command emitted by tree paint. Even if the external
damage region is larger than the canvas, out-of-frame pixels cannot change. -/
theorem Canvas.render_outside (drawing : DisplayList) (frame : IRect) (scale : Scale)
    (clip : IRegion) (dst : Surface) (p : Px) (outside : ¬ frame.contains ⟨p.1,p.2⟩) :
    (render (.clip (.rect frame) (Canvas.place drawing frame scale)) clip dst).get p.1 p.2 =
      dst.get p.1 p.2 := by
  rw [render_eq_denote, DisplayList.denote_clip_rect, Buf.ite_neg outside, ite_self]

end LeanGtk

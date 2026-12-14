import LeanGtk.Tree.Scroll
import LeanGtk.Event.Scroll
import LeanGtk.View.Basic
import LeanGtk.View.Binding

/-! # A separately bindable vertical scrollbar (Plan.md §4.5 L-9, L-10, §5.5)

ScrollView paints its bar directly from the measured box. Use this control
when the application owns the scroll position, for example when two panes
share a position. All operations go through the same bounded Scroll.State.
-/

namespace LeanGtk

variable {μ : Type}

private def Scrollbar.draw (s : Scroll.State) (frame : IRect) (scale : Scale) (ink : Rgba) :
    DisplayList :=
  let extent := Len.ofRat ((frame.height : Rat) / scale.factor)
  let bar : Scroll.Bar := ⟨s.axis,extent,Target.minimum⟩
  let pos := bar.position s.offset
  let top := frame.y0 + scale.edge pos
  let bottom := frame.y0 + scale.edge (pos + bar.thumb)
  let inset := frame.width / 3
  .roundedRect ⟨.ofPx (frame.x0 + inset),.ofPx top,.ofPx (frame.x1 - inset),.ofPx bottom⟩
    (Len.ofRat (4*scale.factor)) (.solid ink)

/-- Pointer and keyboard adjustments use a downward-positive content offset.
The generic input dispatcher calls the up arrow an increment. -/
def Scrollbar.adjust (s : Scroll.State) : Adjustment → Scroll.State
  | .increment => s.move (0 - Scroll.line s)
  | .decrement => s.move (Scroll.line s)
  | .minimum => s.axis.atOffset 0
  | .maximum => s.axis.atOffset s.axis.maxOffset
  | .pageUp => s.move (0 - s.axis.viewport)
  | .pageDown => s.move s.axis.viewport
  | .wheel delta => s.move delta.y
  | .point p size =>
    let bar : Scroll.Bar := ⟨s.axis,size.h,Target.minimum⟩
    let offset := if bar.travel == 0 then Scroll.project bar.length s.axis.maxOffset p.y
      else bar.offsetAt (p.y - Len.mk (bar.thumb.units / 2))
    s.axis.atOffset offset

/-- Expose a named, adjustable bar. A stationary bar is disabled, and
saturated movements decline the event so an enclosing viewport can scroll. -/
def Scrollbar (label : String) (position : Binding Scroll.State μ) : View μ :=
  let s := position.get
  .emit { kind := .custom "Scrollbar"
          props := {
            minimum := ⟨Target.minimum,max Target.minimum s.axis.viewport⟩
            clipped := true, disabled := s.axis.maxOffset == 0
            accessibilityRole := some .slider
            accessibilityLabel := some (if label.trimAscii.isEmpty then "Scroll" else label)
            accessibilityValue := some s!"{s.offset} / {s.axis.maxOffset}"
            foregroundToken := some .boundary, backgroundToken := some .control
            draw := some (Scrollbar.draw s) }
          handlers := {onAdjust := some fun action =>
            let next := Scrollbar.adjust s action
            if next.offset == s.offset then none else some (position.set next)} }

/-- The standalone and integrated controls agree on downward navigation. -/
theorem Scrollbar.down (s : Scroll.State) (code : UInt32) :
    Scroll.key s {physical := code, logical := .down, down := true} =
      some (adjust s .decrement) := rfl

/-- The standalone and integrated controls agree on wheel displacement. -/
theorem Scrollbar.wheel (s : Scroll.State) (event : ScrollEvent) :
    adjust s (.wheel event.delta) = Scroll.wheel s event := rfl

end LeanGtk

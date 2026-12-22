import LeanGtk.View.Primitives
import LeanGtk.View.Theme

/-! # Horizontal slider (Plan.md §4.9 X-2, X-4, X-8, §5.5)

The binding drives drawing and narration. Prepare candidate values in exact
rational arithmetic. A captured pointer can leave the control in either
direction. Keyboard and wheel adjustments share the same endpoint policy.
-/

namespace LeanGtk

/-- Signed adjustment units shared by sliders and steppers. Up and right
advance the value. A scroll with no displacement has no effect. -/
def Adjustment.steps : Adjustment → Int
  | .increment => 1
  | .decrement => -1
  | .pageUp => 10
  | .pageDown => -10
  | .wheel delta =>
    let n := if delta.y == 0 then delta.x.units else -delta.y.units
    if n > 0 then 1 else if n < 0 then -1 else 0
  | _ => 0

namespace Slider

/-- Ordered bounds and positive keyboard step in the same units as the value. -/
structure Range where
  low : Rat
  high : Rat
  step : Rat
  ordered : low ≤ high
  positive : 0 < step

/-- Reversed endpoints are accepted. An invalid step restores 1/100. -/
def range (a b step : Rat) : Range :=
  ⟨min a b,max a b,if step > 0 then step else 1/100,by grind,by split <;> grind⟩

/-- Clamp both the observed model value and every outgoing adjustment. -/
def Range.clamp (r : Range) (v : Rat) : Rat := max r.low (min r.high v)

/-- Position in the track, from zero on the left to one on the right. -/
def Range.fraction (r : Range) (v : Rat) : Rat :=
  if r.low == r.high then 0 else (r.clamp v - r.low) / (r.high - r.low)

private def coordinate (p : Point) (size : Size) : Rat :=
  let w := size.w.toRat
  if w ≤ 20 then (if p.x.toRat < w / 2 then 0 else 1)
  else (p.x.toRat - 10) / (w - 20)

private def candidate (r : Range) (v : Rat) (a : Adjustment) : Rat :=
  match a with
  | .minimum => r.low
  | .maximum => r.high
  | .point p size =>
    let t := coordinate p size
    if t ≤ 0 then r.low else if t ≥ 1 then r.high else
      let raw := t * (r.high - r.low)
      let snapped := (roundHalf (raw / r.step) : Rat) * r.step
      -- The last interval may be shorter than a whole step.
      if r.high - r.low - raw < raw - snapped then r.high else r.low + snapped
  | _ =>
    let n := a.steps
    let pos := (v - r.low) / r.step
    let origin := if n > 0 then pos.floor else -(-pos).floor
    if n == 0 then v else r.low + ((origin + n : Int) : Rat) * r.step

private def sample : Adjustment → Bool
  | .point .. => true
  | _ => false

/-- Suppress outward adjustments at stops. A point still sends the observed
value when a drag returns to its starting position before the next repaint. -/
def Range.adjust (r : Range) (current : Rat) (a : Adjustment) : Option Rat :=
  let v := r.clamp current
  let next := r.clamp (candidate r v a)
  let absolute := sample a && r.low != r.high
  if next == v && !absolute then none else some next

/-- No adjustment can emit a value outside the configured interval. -/
theorem Range.adjust_bounds (r : Range) (current : Rat) (a : Adjustment) (v : Rat)
    (h : r.adjust current a = some v) : r.low ≤ v ∧ v ≤ r.high := by
  simp only [adjust] at h
  split at h
  · contradiction
  · cases h
    have := r.ordered
    unfold clamp
    grind

private def track (t : Rat) (frame : IRect) (s : Scale) (ink : Rgba) : DisplayList :=
  let x := frame.x0 + min (s.edge 10) (frame.width / 2)
  let y := frame.y0 + frame.height / 2
  let endX := frame.x1 - (x - frame.x0)
  let thumb := x + roundHalf (t * (endX - x))
  let radius := max 1 (s.edge 7)
  let line := max 1 (s.edge 2)
  let rect := fun (x₀ y₀ x₁ y₁ : Int) =>
    (⟨.ofPx x₀,.ofPx y₀,.ofPx x₁,.ofPx y₁⟩ : Rect)
  .container [
    .border (rect x (y-line) endX (y+line)) (.ofPx line) (.ofPx (max 1 (s.edge 1))) (.solid ink),
    .roundedRect (rect x (y-line) thumb (y+line)) (.ofPx line) (.solid ink),
    .roundedRect (rect (thumb-radius) (y-radius) (thumb+radius) (y+radius))
      (.ofPx radius) (.solid ink)]

end Slider

/-- A named slider with discrete stops. At zero span it displays the single
possible value and offers no adjustments. -/
def Slider {μ : Type} (title : String) (value : Binding Rat μ)
    (minimum : Rat := 0) (maximum : Rat := 1) (step : Rat := 1/100)
    (width : Len := 160) : View μ :=
  let r := Slider.range minimum maximum step
  let label := if title.trimAscii.isEmpty then "Slider" else title
  .emit { kind := .custom "Slider"
          props := { label, accessibilityRole := some .slider
                     accessibilityValue := some (toString (r.clamp value.get))
                     minimum := ⟨max 24 width,28⟩, disabled := r.low == r.high
                     draw := some (Slider.track (r.fraction value.get)) }
          handlers.onAdjust := some fun a => (r.adjust value.get a).map value.set }

end LeanGtk

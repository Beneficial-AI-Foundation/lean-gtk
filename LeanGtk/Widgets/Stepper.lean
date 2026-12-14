import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.Button
import LeanGtk.View.Builder

/-! # Integer stepper (Plan.md §4.9 X-2, X-4, X-8, §5.5)

A focusable spin button supports adjustment commands. Two named buttons
offer the same changes as ordinary activations. Neither the buttons nor the
accessibility bridge advertise a change past a stop.
-/

namespace LeanGtk

namespace Stepper

/-- Use the slider's stepping policy, including a final shorter interval.
Point samples have no linear interpretation on a stepper. -/
def adjust (minimum maximum step current : Int) (a : Adjustment) : Option Int :=
  match a with
  | .point .. => none
  | _ =>
    let r := Slider.range minimum maximum (max 1 step : Int)
    (r.adjust current a).map Rat.floor

private def control {μ : Type} (title : String) (symbol : String) (message : Option μ) : Node μ :=
  {kind := .button
   props := {label := symbol, accessibilityLabel := some title, disabled := message.isNone}
   handlers.onTap := message}

end Stepper

/-- A named integer editor. Reversed endpoints are accepted, and the minimum
step is one. Home, End, arrows, pages, scrolling and buttons use the same range. -/
def Stepper {μ : Type} (title : String) (value : Binding Int μ)
    (minimum : Int := 0) (maximum : Int := 100) (step : Int := 1) : View μ :=
  let name := if title.trimAscii.isEmpty then "Value" else title
  let current := max (min minimum maximum) (min (max minimum maximum) value.get)
  let change := fun a => (Stepper.adjust minimum maximum step current a).map value.set
  let shown := toString current
  .emit {kind := .hstack
         props := {label := name, spacing := 6, accessibilityValue := some shown
                   accessibilityRole := some .spinButton, disabled := minimum == maximum}
         handlers.onAdjust := some change
         children := #[(Text name).one,Stepper.control ("Decrease " ++ name) "−" (change .decrement),
           (Text shown |>.monospacedDigits).one,Stepper.control ("Increase " ++ name) "+" (change .increment)]}

end LeanGtk

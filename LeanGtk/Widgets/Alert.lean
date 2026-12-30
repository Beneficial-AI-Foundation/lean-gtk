import LeanGtk.Widgets.Sheet
import LeanGtk.Widgets.Button

/-! # Alerts and confirmation dialogs (Plan.md §4.6 H-5, H-8)

The default is visually prominent and requires the secure pointer gate.
Do not bind its message to an independent Enter accelerator. The ordinary
cancel button stays keyboard accessible. An alert that fades or slides in cannot be confirmed before the
transition is over and the full rest after it, and one with `.opacity` below 1 can never be confirmed. Supply a distinct sheet key for
each distinct confirmation so an earlier dwell cannot transfer.
-/

namespace LeanGtk

variable {μ : Type}

/-- A named decision with model-computed enablement. -/
structure Alert.Action (μ : Type) where
  /-- Text of the button. A blank title becomes "OK". -/
  title : String
  /-- Sent when the button is activated. -/
  message : μ
  /-- Whether the button can be used. -/
  enabled : Bool := true
  /-- Use the warning color, for an action that destroys something. -/
  destructive : Bool := false

/-- The reserved tag identifies the real activation node even when
reconciliation falls back to positional identities. -/
def Alert.primary (action : Action μ) : Node μ :=
  let label := if action.title.trimAscii.isEmpty then "OK" else action.title
  {kind := .button, stateTag := some "LeanGtk.Alert.default"
   props := {label, disabled := !action.enabled
             buttonStyle := some (if action.destructive then .destructive else .prominent)}
   handlers := {onTap := if action.enabled then some action.message else none}}

/-- Alert content for a Sheet. Keep Cancel before the secure default in
tab order. Do not make it translucent: then the default can never be pressed. The title and explanation remain separate readable labels. -/
def Alert (title explanation : String) (primary : Alert.Action μ)
    (cancel : Option μ := none) : View μ :=
  let heading := if title.trimAscii.isEmpty then "Alert" else title
  let body : View μ := VStack (alignment := .leading) (spacing := 12) do
    (Text heading).font .headline
    Text explanation
    HStack do
      if let some message := cancel then Button.standard "Cancel" message
      ViewM.emit (Alert.primary primary)
  (body.padding 16).accessibilityLabel heading

/-- A two-choice, modal confirmation with an explicit cancellation path. -/
def ConfirmationDialog (window : Size) (base : ViewM μ PUnit) (key title explanation : String)
    (confirm : Alert.Action μ) (cancel : μ) (size : Size := ⟨320,160⟩)
    (direction : LayoutDirection := .ltr) : View μ :=
  Sheet window base key size (Alert title explanation confirm (some cancel)) direction

end LeanGtk

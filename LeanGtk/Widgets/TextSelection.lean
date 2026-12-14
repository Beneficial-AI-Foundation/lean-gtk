import LeanGtk.Event.Dispatch
import LeanGtk.Event.TextSelection
import LeanGtk.Event.Shortcut
import LeanGtk.Widgets.TextEditor

/-! # Selectable text, captured pointer gestures and navigation (Plan.md §4.4 T-3, §4.6 H-4, H-7)

Keep one State per live text owner. Install handler and bindings in the route
configuration for that presentation. EventDispatch carries pointer phases and
the scoped shortcut table arbitrates keys. Supply monotonic host nanoseconds.
Reset on owner loss or external edits. A selection never changes buffer text.
-/

namespace LeanGtk

namespace TextSelection

variable {lim : Limits} {μ : Type}

private def enabled (n : LaidOut μ lim) : Bool :=
  !n.style.disabled && !n.style.hidden && !n.source.props.disabled && !n.source.props.hidden &&
    n.source.props.opacity != 0 && !decide n.visibleFrame.IsEmpty

private def eligible (n : LaidOut μ lim) : Bool :=
  n.source.kind == .custom "SelectableText" || n.source.kind == .custom "TextEditor"

/-- Install in Route.Config.handler. Supply a sender only for participating
owners. The ordinary controls handler still handles all unrelated signals.
Use a TextEditor without a separate onPoint to avoid a second motion callback. -/
def handler (now : Nat) (resolve : NodeId → Option (Input → μ))
    (fallback : EventDispatch.Handler μ lim := EventDispatch.controls) :
    EventDispatch.Handler μ lim := fun target signal slot => Id.run do
  let n := slot.node
  let other := fun _ : Unit => fallback target signal slot
  if slot.phase != .bubble || n.id != target || !eligible n then return other ()
  let some send := resolve target | return other ()
  let translate := fun e => event now n.origin n.box.size e
  let input := match signal with
    | .down 1 p | .up 1 p _ => translate ⟨.pointer p,false⟩
    | .cancel 1 => some Input.cancel
    | .input e => translate e
    | _ => none
  let some i := input | return other ()
  if !enabled n && i != .cancel then return {}
  return {message := some (send i),consumed := true}

/-- Add these to the current presentation's shortcut table. Subtree scope
keeps navigation local to the focused text leaf. -/
def bindings (n : LaidOut μ lim) (send : Input → μ) : List (Shortcut.Binding μ) := Id.run do
  if !eligible n || !enabled n then return []
  let mut out := []
  for logical in [LogicalKey.left,.right,.up,.down,.home,.end,.pageUp,.pageDown,.character 'a'] do
    for shift in [false,true] do
      for mods in [Modifiers.mk shift false false false false false,
          {shift,control := true},{shift,«meta» := true}] do
        let k : KeyEvent := {physical := 0,logical,down := true,modifiers := mods}
        if let some input := key k then
          let b : Shortcut.Binding μ := {
            chord := .ofKey k, scope := .subtree n.id, message := send input
            allowRepeat := (key {k with «repeat» := true}).isSome }
          out := b :: out
  return out.reverse

end TextSelection

/-- Turn a matching Text leaf into a read-only, focusable selection surface.
Prepare the desired type size and viewport with EditorLayout.make. The same
layout paints the glyphs and highlights. A stale layout leaves Text untouched.
Install TextSelection.handler and TextSelection.bindings for input. -/
def ViewM.selectable {μ : Type} {lim : Limits} (v : ViewM μ PUnit) (layout : EditorLayout lim)
    (tint : Rgba := ({} : TextEditor.Style).selection) : View μ :=
  v.mapNodes fun n =>
    if n.kind != .text || n.props.text != layout.buffer.text then n else
    {n with
      kind := .custom "SelectableText"
      props := {n.props with
        minimum := layout.viewport, clipped := true, accessibilityRole := some .staticText
        accessibilityLabel := some (n.props.accessibilityLabel.getD n.props.text)
        draw := some (TextEditor.draw layout {selection := tint,showCaret := false})}
      handlers.onAdjust := some fun _ => none}

end LeanGtk

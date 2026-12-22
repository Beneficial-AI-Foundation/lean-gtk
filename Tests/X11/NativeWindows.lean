import LeanGtk.App.Program
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives

/-! # Two-window native smoke fixture (Plan.md §4.10 B-9, §5.7)
The two surfaces have deliberately different colours and sizes. Both titles
reflect the shared model. Only the addressed surface changes colour on tap.
-/

namespace Tests.X11.NativeWindows
open LeanGtk

/-- Shared counters and the declaration switch for the second window. -/
structure Model where
  left : Nat := 0
  right : Nat := 0
  auxiliary : Bool := true
  full : Bool := false

/-- The second pane changes via a deferred task to test response routing. -/
inductive Msg where
  | left | request | right | key (event : KeyEvent)

private def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .left, s => ({s with left := s.left+1},[])
  | .request, s => (s,[.task ⟨fun _ => .right⟩])
  | .right, s => ({s with right := s.right+1},[])
  | .key e, s =>
    if !e.down || e.repeat then (s,[])
    else if e.logical == .function 2 then ({s with auxiliary := !s.auxiliary},[])
    else if e.logical == .function 3 then ({s with full := !s.full},[])
    else if e.logical == .escape then (s,[.closeWindow])
    else (s,[])

private def windows (s : Model) : Scene Msg :=
  let suffix := s!"{s.left}-{s.right}-{if s.auxiliary then "on" else "off"}"
  let left := if s.left % 2 == 0 then Rgba.ofRgb 22 83 154 else .ofRgb 15 116 101
  let right := if s.right % 2 == 0 then Rgba.ofRgb 180 64 50 else .ofRgb 112 62 151
  let main := Window ("Left-" ++ suffix) (Spacer |>.background left |>.onTap Msg.left)
  if !s.auxiliary then main
  else main.addWindow (.named "aux") ("Right-" ++ suffix)
    (Spacer |>.background right |>.onTap Msg.request) {
      initial := some ⟨144,96⟩,minimum := some ⟨100,60⟩,maximum := some ⟨220,160⟩,
      fullScreen := s.full}

/-- F2 toggles the declaration, F3 requests full screen on the right, and
Escape closes just the focused window. -/
def program : Program Model Msg Empty Unit where
  init := ({},[])
  scene := windows
  update := update
  subscriptions _ := [.rawKeys Msg.key]

end Tests.X11.NativeWindows

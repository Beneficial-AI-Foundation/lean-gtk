import LeanGtk.App.Program
import LeanGtk.View.DragDrop
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives

/-! # External XDND probe (Plan.md §4.11 C-4)
Use with scripts/x11-drop.sh on a private Xvfb, or on Windows with scripts/win-clipboard.py. Neither file path needs
to exist. The title changes only on exact ordered data at the expected
logical point. F2 changes registration on the same mapped top level.
-/

namespace Tests.X11.ExternalDrop
open LeanGtk

/-- Initial title Drop-0, followed by the number of successful transfers. -/
structure Model where
  count : Nat := 0
  enabled : Bool := true
  failed : Bool := false

/-- Native drop callback and independent keyboard probe controls. -/
inductive Msg where
  | received (data : DroppedFiles)
  | key (event : KeyEvent)

private def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .received data, s =>
    let expected := #["/tmp/Lean GTK.txt","/tmp/東京+#.txt"].map fun p =>
      if System.Platform.isWindows then "/C:" ++ p else p
    if s.enabled && data.files.map (·.path) == expected && data.position == ⟨20,25⟩ then
      ({s with count := s.count+1},[])
    else ({s with failed := true},[])
  | .key e, s =>
    if !e.down || e.repeat then (s,[])
    else if e.logical == .function 2 then ({s with enabled := !s.enabled},[])
    else if e.logical == .escape then (s,[.quit])
    else (s,[])

private def scene (s : Model) : Scene Msg :=
  let title := if s.failed then "Drop-failed"
    else s!"Drop-{s.count}" ++ (if s.enabled then "" else "-off")
  let paint := if s.enabled then Rgba.ofRgb 15 116 101 else Rgba.ofRgb 52 67 91
  let surface : View Msg := Spacer |>.background paint
  Window title (if s.enabled then surface.onFileDrop .received else surface)

/-- No application effects, file reads, timers or synthetic activation. -/
def program : Program Model Msg Empty Unit where
  init := ({},[])
  scene := scene
  update := update
  subscriptions _ := [.rawKeys Msg.key]

end Tests.X11.ExternalDrop

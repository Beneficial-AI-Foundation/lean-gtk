import LeanGtk.Driver.Run
import LeanGtk.View.Primitives
import LeanGtk.Widgets.TextField

/-! # The mouse pointer on a real server (Plan.md §3.4, §4.10 B-4; docs/requests-plan.md §5.4)

Run only by `scripts/x11-pointer.sh`, on a private Xvfb. The script moves the pointer and asks the
server which cursor it shows. From left to right the window has a view that draws two halves itself and
names a shape for each, a text field, and a plain area. A click on the plain area changes its shape in
each of 60 frames, and at last to `help`. Escape ends the program.
-/

namespace Tests.Driver.PointerLive
open LeanGtk LeanGtk.Driver

private inductive Msg where
  | edit (text : String) | start | frame | key (e : KeyEvent)

private structure Model where
  text : String := ""
  frames : Option Nat := none

/-- Two halves, 40 pixels wide each at scale 1. -/
private def halves (r : IRect) (_ : Scale) (_ : Rgba) : DisplayList :=
  let half (x0 x1 : Int) (c : Rgba) : DisplayList :=
    .roundedRect ⟨.ofPx x0,.ofPx r.y0,.ofPx x1,.ofPx r.y1⟩ 0 (.solid c)
  .container [half r.x0 (r.x0 + 40) (.ofRgb 22 83 154),half (r.x0 + 40) r.x1 (.ofRgb 180 64 50)]

private def program : Program Model Msg Empty Unit where
  init := ({},[])
  update msg m := match msg with
    | .edit text => ({m with text},[])
    | .start => ({m with frames := m.frames <|> some 0},[])
    | .frame => ({m with frames := m.frames.map (· + 1)},[])
    | .key e => (m,if e.down && e.logical == .escape then [.quit] else [])
  subscriptions m := .rawKeys .key :: if m.frames.any (· < 60) then [.frames fun _ => .frame] else []
  scene m := Window "Pointer" <| HStack (spacing := 0) (alignment := .top) do
    ViewM.mapNodes (fun n => {n with props := {n.props with draw := some halves}}) (View.Spacer ⟨80,120⟩ 0)
      |>.pointerAt fun p => some (if p.x < 40 then .pointer else .crosshair)
    (TextField "Name" ⟨m.text,.edit⟩).frame (width := some 80) (height := some 40)
    let plain := View.Spacer ⟨80,120⟩ 0 |>.onTap Msg.start
    match m.frames with
    | none => plain
    | some n => plain.pointer (if n ≥ 60 then .help else if n % 2 == 0 then .wait else .move)

/-- Connect to `$DISPLAY`, which must be the private display that the script made. -/
def run : IO Unit := do
  let some name ← IO.getEnv "DISPLAY" | throw (.userError "DISPLAY")
  if (← IO.getEnv "LGTK_XVFB") != some s!"{name}:{(← IO.getEnv "XAUTHORITY").getD ""}" then
    throw (.userError "not a private display, use scripts/x11-pointer.sh")
  let stats ← Driver.run program {size := ⟨240,120⟩,scale := some .one,stopAfter := some 25000000000}
  if stats.code != 0 || stats.refused != 0 then throw (.userError s!"FAIL {repr stats}")
  IO.println s!"  ok the program ended with {stats.frames} frames, nothing was refused"

end Tests.Driver.PointerLive

/-- No arguments. -/
def main : IO Unit := Tests.Driver.PointerLive.run

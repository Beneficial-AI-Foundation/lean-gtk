import LeanGtk.Driver.Assets
import LeanGtk.Test.Harness
import LeanGtk.Backend.Headless
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.ForEach
import LeanGtk.View.Primitives
import Tests.Kit.Golden
import Tests.Kit.Suite

/-! # Counter demo and full-window script checks (Plan.md §5.2, §5.9, §9) -/

namespace Tests.Apps

open LeanGtk

/-- The headless host and the native demo use the same linked typefaces. -/
def fonts : Result (LayoutFonts .default) := do
  let body ← Face.parse .default Driver.FontAsset.interRegular.bytes
  let strong ← Face.parse .default Driver.FontAsset.interSemiBold.bytes
  let mono ← Face.parse .default Driver.FontAsset.jetBrainsMono.bytes
  return { face := fun
    | .title | .headline => {primary := strong}
    | .monospaced => {primary := mono}
    | _ => {primary := body} }

/-- Record the actual displayed PNGs for the standard golden comparison.
Replay starts from init and checks every step, including unpublished ones. -/
def checkScript (width height : Nat) (paper : Rgba) (test : UITest Unit) : IO Nat := do
  let .ok f := fonts | return ← expect "parse application fonts" false
  let cfg : UITest.Config := {fonts := f,width,height,background := paper,record := true}
  match UITest.run cfg test with
  | .error e => expect s!"script failed ({e})" false
  | .ok (_,report) =>
    if let .error e := report.replay () then return ← expect s!"replay failed ({e})" false
    let mut failures ← expect "captured frames" (!report.snapshots.isEmpty)
    for (name,png) in report.snapshots do
      failures := failures + (← Kit.golden ("apps" / s!"{name}.png") png)
    return failures

namespace Counter

/-- Device width used in the headless and native Counter comparison. -/
def width : Nat := 320
/-- Device height used in the headless and native Counter comparison. -/
def height : Nat := 198
/-- Clear color for the entire content area. -/
def paper := Rgba.ofRgb 242 246 251

private def ink := Rgba.ofRgb 24 46 78
private def blue := Rgba.ofRgb 36 74 186

/-- Persistent count and optional name shown in the greeting. -/
structure Model where
  count : Nat := 0
  name : String := ""

/-- A counter whose primary actions are reachable by pointer or keyboard. -/
def view (m : Model) : View (Update Model) :=
  (VStack (spacing := 14) do
    Text (if m.name.isEmpty then "Hello there" else s!"Hello, {m.name}")
      |>.font .title |>.foreground ink
    TextField "Your name" ⟨m.name, fun name s => {s with name}⟩
    HStack (spacing := 14) do
      Button "−" (fun s => {s with count := s.count - 1})
        |>.font .headline |>.disabled (m.count == 0)
      Text (toString m.count) |>.font .title |>.monospacedDigits |>.foreground ink
        |>.frame (width := some 52)
      Button "+" (fun s => {s with count := s.count + 1})
        |>.font .headline |>.foreground (.ofRgb 255 255 255) |>.background blue
    Button "Reset" (fun s => {s with count := 0}) |>.font .caption |>.disabled (m.count == 0))
    |>.padding 16

/-- The same program value can be hosted by either backend. -/
def program := App.simple ({} : Model) view "Counter"

/-- The native smoke test can stop at counter-ada after one click and one edit. -/
def script : UITest Unit := do
  let app ← launch program
  app.expectSnapshot "counter-start"
  app.tap (.button "+")
  app.expect (.text "1")
  app.type (.textField "Your name") "Ada"
  app.expect (.text "Hello, Ada")
  app.expectSnapshot "counter-ada"
  app.tap (.button "+")
  app.expect (.text "2")
  app.tap (.button "−")
  app.expect (.text "1")
  app.tap (.button "Reset")
  app.expect (.text "0")

/-- The first frame at 150 percent, for `scripts/win-smoke.sh`. -/
private def checkDense : IO Nat := do
  let png : Result ByteArray := do
    let some scale := Scale.ofRat? (3/2) | throw (.invalidArgument "scale")
    let start ← Headless.start program {
      context := {fonts := ← fonts,scale,constraints := .tight ⟨Len.ofPx width,Len.ofPx height⟩}
      target := {w := width * 3 / 2,h := height * 3 / 2,background := paper}}
    start.png
  match png with
  | .error e => expect s!"150 percent failed ({e})" false
  | .ok png => Kit.golden ("apps" / "counter-start-150.png") png

/-- Counter interactions and exact frame replay, and the first frame at 150 percent. -/
def suite : Suite := ⟨"apps.counter",do return (← checkScript width height paper script) + (← checkDense)⟩

end Counter
end Tests.Apps

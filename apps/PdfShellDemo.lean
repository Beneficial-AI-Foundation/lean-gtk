import LeanGtk.App.PdfShell
import LeanGtk.Backend.Headless
import LeanGtk.Driver.Run
import LeanGtk.Driver.Assets

/-! # Coast atlas (Plan.md §1.4 R-PDF, §5.8)

Run demo-pdf for X11 or pass --headless for a deterministic worker replay.
Ctrl+F searches chapter titles. Ctrl+G jumps to a page. Ctrl+N edits a note.
Open and save use grants in a virtual directory and never touch disk.
-/
open LeanGtk LeanGtk.PdfShell

private def replay (fonts : LayoutFonts .default) (p : Program Model Msg Fx Reply) : Bool := Id.run do
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight opening},target := {w := 680,h := 492}}
  let .ok pending := Headless.start p cfg | return false
  let #[(id,fx)] := pending.steps.flatMap (·.output.effects) | return false
  let .ok ready := Headless.send p pending (.effectDone id (render fx)) | return false
  let .ok frame := ready.surface | return false
  let .ok placeholder := pending.surface | return false
  return ready.steps.all (·.output.errors.isEmpty) && ready.state.model.canvas.cache.pending.isEmpty &&
    frame.bytes != placeholder.bytes

/-- Both hosts run the same program and mock document provider. -/
def main (args : List String) : IO UInt32 := do
  let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes | return 2
  let fonts : LayoutFonts .default := .single face
  let .ok p := program fonts | return 3
  if args == ["--headless"] then
    unless replay fonts p do return 4
    IO.println "Coast atlas headless placeholder and first page OK"
    return 0
  unless args.isEmpty do return 2
  let stats ← Driver.run (PdfShell.background p) {size := opening,applicationName := "Coast atlas"}
  return stats.code

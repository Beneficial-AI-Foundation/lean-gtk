import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives

/-! # Two live Wayland publications and their headless references (Plan §4.10 B-9) -/
open LeanGtk

private def app : Program Bool Bool Bool Unit where
  init := (false,[.app false])
  update changed _ := if changed then (true,[.app true,.after 3000000000 false]) else (true,[.quit])
  onEffect id _ := some (id == 0)
  scene changed := Window "Wayland smoke" (Button (if changed then "Updated" else "Initial") false)

private def references (fonts : LayoutFonts .default) : IO Unit := do
  let cfg : Runtime.Config Bool .default := {
    context := {fonts,constraints := .tight ⟨640,480⟩}
    target := {w := 640,h := 480,background := .ofRgb 255 255 255}
    controlMotion := false}
  let initial ← Driver.checked (Headless.start app cfg)
  let updated ← Driver.checked (Headless.send app initial (.effectDone 0 ()))
  let first ← Driver.checked initial.surface
  let second ← Driver.checked updated.surface
  if first.bytes == second.bytes then throw (.userError "unchanged headless reference")
  IO.FS.writeBinFile "initial.rgba" first.bytes
  IO.FS.writeBinFile "updated.rgba" second.bytes

/-- The first effect returns after the initial image has been observed.
Allow the compositor to release its first frame before closing. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (.userError "expected private compositor socket")
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let fonts := LayoutFonts.single face
  references fonts
  let cfg : Wayland.Loop.Config Bool .default := {
    backend := {fonts,width := 640,height := 480,controlMotion := false}
    path,poolBudget := 8*640*480}
  let stages ← IO.mkRef #[]
  let stats ← Driver.Wayland.run app cfg fun changed => do
    stages.modify (·.push changed)
    unless changed do
      IO.println "initial"
      (← IO.getStdout).flush
      unless (← (← IO.getStdin).getLine) == "update\n" do throw (.userError "missing update")
      return some ()
    return none
  unless (← stages.get) == #[false,true] && stats.frames ≥ 2 &&
      stats.code == 0 && !stats.disconnected do
    throw (.userError s!"incomplete Wayland smoke test {repr stats}")
  IO.println s!"wayland-smoke: {stats.frames} uploads, update and shutdown OK"
  return 0

import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # Native AppKit frame readback (Plan.md §3.4, §4.10 B-9)

Change the rendered text on a timer. The worker verifies each submitted
layer image before issuing that turn's effects, including the acknowledgement
that triggers shutdown. Native exposure and focus events may add frames.
-/
open LeanGtk

private def app : Program Bool Bool Unit Unit where
  init := (false,[.after 50000000 true])
  update change _ := if change then (true,[.app ()]) else (true,[.quit])
  onEffect _ _ := some false
  scene changed := Window "LeanGtk smoke" (Text (if changed then "Updated" else "Initial"))

/-- Require a real update and byte-for-byte layer readback on every publication. -/
def main : IO UInt32 := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Mac.Loop.Config Bool .default := {
    backend := {fonts := .single face},size := ⟨240,112⟩,checkFrames := true}
  let updated ← IO.mkRef false
  let stats ← Driver.Mac.run app cfg (services := {
    appearance := true
    accessibility := true
    menu := some fun n => MenuCommands.build n [
      {group := "File",key := "run",title := "Run λ",message := n},
      {group := "File",key := "stop",title := "Stop",message := n,enabled := fun _ => false}]}) fun _ => do
    updated.set true
    return some ()
  unless (← updated.get) && stats.code == 0 && stats.frames ≥ 2 && stats.checked == stats.frames do
    throw (.userError s!"incomplete AppKit smoke test {repr stats}")
  IO.println s!"macos-smoke: verified {stats.checked} AppKit layer images"
  return 0

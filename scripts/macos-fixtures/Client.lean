import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # Portable AppKit driver link and teardown test (Plan.md §3.4, §4.10 B-9) -/
open LeanGtk

private def app : Program Nat Nat Nat Nat where
  init := (0,[.clipboardRead fun _ => 99,.app 1])
  update n _ := (n,[])
  onEffect id n := if id == 0 then some n else none
  scene n := Window "Mac λ" (Text (toString n))

/-- The stand-in corrupts the first readback. Retry in a new window and
require the application effect to produce a second checked publication. -/
def main : IO UInt32 := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Mac.Loop.Config Nat .default := {
    backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true}
  let calls ← IO.mkRef #[]
  let run := Driver.Mac.run app cfg (services := {
    appearance := true
    accessibility := true
    pasteboard := true
    menu := some fun n => MenuCommands.build n [
      {group := "File",key := "run",title := "Run λ",message := n},
      {group := "File",key := "stop",title := "Stop",message := n,enabled := fun _ => false}]}) fun n => do
    calls.modify (·.push n)
    return some 7
  try
    discard run
    return 1
  catch e =>
    unless e.toString.contains "layer readback mismatch" do throw e
  let stats ← run
  unless stats == {frames := 2,checked := 2} && (← calls.get) == #[1] do
    throw (.userError s!"unexpected AppKit transcript {repr stats}")
  return 0

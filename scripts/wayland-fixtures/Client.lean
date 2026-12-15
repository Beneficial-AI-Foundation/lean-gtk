import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # Private Wayland driver ABI and cleanup fixture (Plan.md §3.4, §4.10 B-9) -/
open LeanGtk

private def app : Program Unit Unit Nat Unit where
  init := ((),[])
  update _ _ := ((),[.app 7])
  scene _ := Window "Fixture" (Text "A")
  subscriptions _ := [.activated fun _ _ => ()]

/-- Fail after an upload with a queued descriptor, then run a second session
in the same process and require one activation from its keyboard. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (.userError "expected private socket path")
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Wayland.Loop.Config Unit .default := {
    backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
    path,poolBudget := 8192}
  let calls ← IO.mkRef #[]
  let run := Driver.Wayland.run app cfg fun n => do
    calls.modify (·.push n)
    return none
  try
    discard run
    throw (.userError "corrupt event accepted")
  catch e =>
    unless e.toString.contains "null sender" do throw e
  let stats ← run
  unless stats == {frames := 1} && (← calls.get) == #[7] do
    throw (.userError s!"unexpected client result {repr stats}")
  return 0

import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives

/-! # Private Wayland driver ABI and cleanup fixture (Plan.md §3.4, §4.10 B-9) -/
open LeanGtk

private inductive Msg where
  | activate
  | confirmed (controls : WindowControls)

private def app : Program Unit Msg Nat Unit where
  init := ((),[])
  update msg _ := match msg with
    | .activate => ((),[.app 7])
    | .confirmed w => ((),if w.maximized then [.app 8] else [])
  scene _ := Window "Fixture" ((Text "A").pointer .pointer)
  subscriptions _ := [.activated fun _ _ => .activate]

/-- Fail after an upload with a queued descriptor, then run a second session
in the same process and require one activation followed by a confirmed maximize.
The compositor of the second session offers shapes for the pointer and checks the requests. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (.userError "expected private socket path")
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Wayland.Loop.Config Msg .default := {
    backend := {
      fonts := .single face,width := 32,height := 32,controlMotion := false
      controls := some {
        action := fun msg => match msg with
          | .activate => some .maximize
          | .confirmed _ => none
        confirmed := .confirmed }}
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
  unless stats == {frames := 1} && (← calls.get) == #[7,8] do
    throw (.userError s!"unexpected client result {repr stats}")
  return 0

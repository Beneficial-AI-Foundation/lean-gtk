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

/-! ## Copy and paste -/

/-- A transfer may take this long here, so that the test need not wait for long. -/
private def brief : Limits := {Limits.default with activationWindow := 2000000000}

private inductive Press where
  | key (code : UInt32) (token : UserActivation)
  | heard (text : String)

/-- The peer knows this text too: 3 MiB in lines of 16 bytes. -/
private def long : String := String.join (List.replicate 196608 "0123456789abcd\u00e9")

/-- V pastes, B copies the long text. The effect prints what the program heard. -/
private def clips : Program Unit Press String Unit where
  init := ((),[])
  update msg _ := ((),match msg with
    | .key 47 _ => [.clipboardRead .heard]
    | .key 48 token => [.clipboardWrite token long]
    | .key .. => []
    | .heard text => [.app (if text == long then "long" else if text.utf8ByteSize < 100 then text else "wrong")])
  scene _ := Window "Clipboard" (Text "A")
  subscriptions _ := [.activated fun e token => match e.raw with
    | .key k => .key k.physical token
    | _ => .key 0 token]

/-- The peer is the compositor and the other programs. The last line is what the driver counted. -/
private def clipboard (path : String) : IO Unit := do
  let face ← Driver.checked (Face.parse brief Driver.FontAsset.interRegular.bytes)
  let print := fun (line : String) => do
    IO.println line
    (← IO.getStdout).flush
  let cfg : Wayland.Loop.Config Press brief := {
    backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
    path,poolBudget := 8192}
  let stats ← Driver.Wayland.run clips cfg fun text => do
    print s!"heard {text}"
    return none
  print s!"refused {stats.refused}, code {stats.code}, disconnected {stats.disconnected}"

/-! ## Held keys -/

/-- Says every key event. -/
private def keys : Program Unit KeyEvent String Unit where
  init := ((),[])
  update k _ := ((),[.app s!"{if !k.down then "up" else if k.repeat then "again" else "down"} {k.physical}"])
  scene _ := Window "Keys" (Text "A")
  subscriptions _ := [.rawKeys id]

private def held (path : String) : IO Unit := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Wayland.Loop.Config KeyEvent .default := {
    backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
    path,poolBudget := 8192}
  discard <| Driver.Wayland.run keys cfg fun line => do
    IO.println line
    (← IO.getStdout).flush
    return none

/-- Fail after an upload with a queued descriptor, then run a second session
in the same process and require one activation followed by a confirmed maximize.
The compositor of the second session offers shapes for the pointer and checks the requests.
The third session copies and pastes. In the fourth one keys are held. -/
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
  clipboard path
  held path
  return 0

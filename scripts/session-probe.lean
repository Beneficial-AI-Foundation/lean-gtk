import LeanGtk.Tree.Fast.LayoutSession
import LeanGtk.A11y.Tree
import LeanGtk.View.Builder
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.Toggle
import Tests.Tree.UpdateSession
import LeanGtk.App.Fast.Input

/-! # Retained placement on the settings form (Plan.md §4.5, §8.4 S7) -/

namespace Placement
open LeanGtk LeanGtk.LayoutSession

private def settings : View Nat :=
    (Form do
      Section "Appearance" do
        Toggle "Dark mode" ⟨false,fun b => if b then 1 else 0⟩
        Checkbox "Reduce motion" ⟨false,fun b => if b then 2 else 0⟩
        Slider "Text size" ⟨100,fun v => v.floor.toNat⟩ 75 200 5 240
      Section "Sync" do
        Toggle "Save drafts" ⟨true,fun _ => 3⟩
        Button.prominent "Apply" 4)
    |>.frame (some 384) (some 360) |>.clipped

private def small : Request := { constraints := .tight ⟨1280,800⟩ }
private def large : Request := { constraints := .tight ⟨1920,1080⟩ }

/-- Alternate two fixed proposals, after the initial measurement and placement. -/
def time (fast : Bool) (n : Nat) : IO Nat := do
  let data ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
  let .ok face := Face.parse .default data | throw (.userError "invalid fixture font")
  let .ok t := (build settings.one).toLayout (.single face) | throw (.userError "settings")
  let mut session := start t 2 small
  let .ok first := session.current.result | throw (.userError "initial placement")
  let mut work := 0
  let begin ← IO.monoNanosNow
  for i in [:n] do
    let q := if i % 2 == 0 then large else small
    let result ← if fast then do
      session := session.resize q
      pure session.current.result
    else pure (reference t q)
    let .ok layout := result | throw (.userError "placement")
    work := work + layout.pass.calls
  let stop ← IO.monoNanosNow
  unless work == first.pass.calls * n do throw (.userError "call count")
  return stop - begin

end Placement

namespace Motion
open LeanGtk LeanGtk.Runtime

private def button : Program Nat Nat Nat Nat where
  init := (0,[])
  update msg n := (n+msg,[])
  scene n := Window (toString n) (Button (toString n) 1)

private def pointer (a : PointerAction) (x : Len) : RawEvent :=
  .pointer {action := a, position := ⟨x,3⟩}

/-- Route 64 moves per batch after entry. Each iteration consumes a bridge update. -/
def time (fast : Bool) (n : Nat) : IO Nat := do
  let data ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse .default data | throw (.userError "invalid fixture font")
  let cfg : Config Nat .default :=
    {context := {fonts := .single face, constraints := .tight ⟨80,40⟩},target := {w := 80,h := 40}}
  let (s,_) := start button cfg
  let (initial,_) := Input.step .everySample .ordinary button s [pointer .enter 3]
  let raw := (List.range 64).map fun i => pointer .move (.ofPx ((i%32+1 : Nat) : Int))
  let mode := if fast then Coalesce.Mode.hover else .everySample
  let mut current : (s : State Nat Nat .default) × Accessibility.Cache s :=
    ⟨initial,Accessibility.initial initial⟩
  let mut events := 0
  let begin ← IO.monoNanosNow
  for _ in [:n] do
    let r := Input.stepAccessible mode .ordinary button current.1 current.2 raw
    let out := r.1.2
    unless out.errors.isEmpty && out.retry.isEmpty && out.retryCommands.isEmpty &&
        r.2.change.apply current.2.tree == r.2.cache.tree do throw (.userError "delivery")
    events := events + out.events.length
    current := ⟨r.1.1,r.2.cache⟩
  let stop ← IO.monoNanosNow
  unless events == (if fast then n else 64*n) &&
      current.2.tree == current.1.accessibility &&
      current.1.host.route.pointer == (Input.dispatch .everySample initial raw).state.route.pointer do
    throw (.userError s!"unexpected events {events} or final state")
  return stop - begin

end Motion

def main (args : List String) : IO Unit := do
  let [scene,arm,count] := args | throw (.userError "session SCENE ref|fast COUNT")
  let some n := count.toNat? | throw (.userError "count")
  unless n > 0 && ["ref","fast"].contains arm do throw (.userError "arguments")
  let run ← match scene with
    | "placement" => pure Placement.time
    | "motion" => pure Motion.time
    | "snapshot" => pure Tests.Tree.UpdateSession.probe
    | _ => throw (.userError "scene")
  IO.println (← run (arm == "fast") n)

import LeanGtk.App.Commands
import Tests.Kit.Suite

/-! # Command batches, deadlines, ownership and asynchronous replies (Plan.md §4.7 V-10, §4.11 C-1) -/

namespace Tests.App.Commands

open LeanGtk LeanGtk.Commands

private abbrev Command := Cmd Nat String
private def lim : Limits := {Limits.default with eventQueue := 2, activationWindow := 5}
private abbrev State := LeanGtk.Commands.State Nat lim
private def ledger := Activation.State.initial.tick lim 10
private def click : Event := {raw := .pointer {action := .down 1, position := ⟨1,1⟩}}
private def root : Retained Nat := build (.group #[])
private def app : Program Nat Nat String Nat where
  init := (0,[])
  update _ n := (n,[])
  scene _ := Window "" (pure ())
  onEffect id response := some (id + response)

private def ordered : Bool := Id.run do
  let (a,some token) := ledger.observe click | return false
  let cmds : List Command := [.app "a",.after 7 1,.openURI token "test",.app "b",
    .focus root.id,.clipboardRead String.length,.announce "ready",.quit,.closeWindow]
  let out := Commands.run a Lifecycle.empty ({} : State) cmds
  let [.app 0 "a",.scheduled 17,.privileged _ (.openURI "test"),.app 1 "b",.focus _,
    .clipboardRead read,.announce "ready",.quit,.closeWindow] := out.records.map Receipt.request
    | return false
  let some (1,q) := out.state.timers.fire 17 | return false
  let (u,some 41) := effectDone app out.state 1 40 | return false
  let (v,none) := effectDone app u 1 40 | return false
  let (w,true) := acknowledge v 0 | return false
  return out.effects == [(0,"a"),(1,"b")] && out.focusRequests == [root.id] &&
    out.guarded == [(token,.openURI "test")] && out.errors.isEmpty && read "abc" == 3 &&
    out.quit && out.closeWindow && out.retry.isEmpty && (out.state.timers.fire 16).isNone &&
    q.entries.isEmpty && w.effects.isEmpty && w.nextEffect == 2

private def retry : Bool := Id.run do
  let (a,some token) := ledger.observe click | return false
  let cmds : List Command := [.after 1 1,.after 2 2,.after 3 3,.clipboardWrite token "late",
    .app "x",.app "y",.app "z",.quit]
  let x := Commands.run a Lifecycle.empty ({} : State) cmds
  let [.after 3 3,.clipboardWrite _ "late",.app "x",.app "y",.app "z",.quit] := x.retry
    | return false
  let some (1,q) := x.state.timers.fire 16 | return false
  let b := a.tick lim 16
  let y := Commands.run b Lifecycle.empty {x.state with timers := q} x.retry x.owner
  let [.scheduled 19,.denied _,.app 0 "x",.app 1 "y"] := y.records.map Receipt.request
    | return false
  let (next,true) := acknowledge y.state 0 | return false
  let z := Commands.run b Lifecycle.empty next y.retry y.owner
  return x.records.length == 2 && y.guarded.isEmpty && y.errors == [Cmd.denied] &&
    y.retry.length == 2 && z.effects == [(2,"z")] && z.retry.isEmpty && z.quit

private def jobs : Bool := Id.run do
  let (active,_) := Lifecycle.step Lifecycle.empty (some root)
  let some owner := Lifecycle.owner? active root.id | return false
  let batch : List Command := [.task ⟨fun _ => 1⟩,.task ⟨fun _ => 2⟩,.task ⟨fun _ => 3⟩]
  let x := Commands.run ledger active ({} : State) batch (some owner)
  let [(0,j),(1,_)] := x.tasks | return false
  let (u,some 1) := taskDone active x.state 0 (j.run ()) | return false
  let (_,none) := taskDone active u 0 99 | return false
  let y := Commands.run ledger active u x.retry
  let [(2,_)] := y.tasks | return false
  let (gone,_) := Lifecycle.step active none
  let (again,_) := Lifecycle.step gone (some root)
  let (_,none) := taskDone again y.state 1 2 | return false
  let (v,[1]) := cancelDead again y.state | return false
  let (w,some 3) := taskDone again v 2 3 | return false
  let z := Commands.run ledger again w batch (some owner)
  return x.retry.length == 1 && z.tasks.isEmpty && z.errors.length == 3 &&
    z.state.nextTask == 3 && z.state.jobs.isEmpty

/-- Check actual timer admission, delayed authority expiry, stable ids and stale completions. -/
def suite : Suite where
  name := "app.commands"
  run := do
    let x ← expect "mixed requests retain order and replies retire once" ordered
    let y ← expect "backpressure, retry and execution-time checks" retry
    let z ← expect "task generations and window-wide jobs" jobs
    return x+y+z

end Tests.App.Commands

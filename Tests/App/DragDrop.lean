import LeanGtk.Test.Trace
import LeanGtk.View.DragDrop
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Guarded internal drag traces (Plan.md §4.6 H-4, §4.11 C-1, C-4) -/

namespace Tests.App.DragDrop
open LeanGtk

-- A release emits both a completion and a passive subscription. Force the
-- host to retry after one item and check the actual processing order.
private def lim := {Limits.default with eventQueue := 1,msgsPerFrame := 1,clipboard := 4,activationWindow := 10000000}

private inductive Panel where
  | ready | revised | covered | disabled | replaced | reject
  deriving BEq

private inductive Msg where
  | start (token : UserActivation)
  | seen
  | tap
  | drop (d : TextDrop)
  | text (value : String)
  | panel (value : Panel)
  deriving BEq

private structure Model where
  panel : Panel := .ready
  log : List Msg := []

private abbrev App := Program Model Msg Nat Unit
private abbrev Cfg := Runtime.Config Msg lim
private abbrev Machine := Headless.Machine Model Msg Nat lim

private def leaf : View Msg := View.Spacer ⟨16,16⟩ 0

private def view (m : Model) : View Msg :=
  HStack (spacing := 0) do
    (leaf.onTap Msg.tap).onDropText Msg.text |>.id (m.panel == .replaced)
    let target := leaf.onDrop Msg.drop
    match m.panel with
    | .covered => target.overlay (leaf.background (.ofRgb 0 0 0))
    | .disabled => target.disabled true
    | .reject => leaf
    | .revised => View.map (fun _ => Msg.text "new") target
    | _ => target

private def app (payload : String := "🦊") (blocked : Bool := false)
    (extra : Bool := false) : App where
  init := ({},[])
  scene m := Window "Drop" (view m)
  subscriptions model :=
    [.activated fun e token => match e.raw with
      | .pointer {action := .down 1,..} => Msg.start token
      | _ => .seen] ++ (if extra && model.log.isEmpty then [.activated fun _ _ => .seen] else [])
  update msg m :=
    let m := {m with log := m.log ++ [msg]}
    match msg with
    | .start token =>
      let cmds := if blocked then [Cmd.app 1,.app 2] else []
      (m,cmds ++ [.startDrag token payload])
    | .panel value => ({m with panel := value},[])
    | _ => (m,[])

private def pointer (action : PointerAction) (x : Len := 4) : HostInput Msg Unit :=
  .native (.pointer {action,position := ⟨x,6⟩})

private def press (p : App) (cfg : Cfg) : Result Machine := do
  let m ← Headless.start p cfg
  let m ← Headless.send p m (pointer .enter)
  Headless.send p m (pointer (.down 1))

private def delivery (cfg : Cfg) : Bool := Id.run do
  let p := app "🦊" false true
  let .ok m := press p cfg | return false
  let [.start token,.seen] := m.state.model.log | return false
  let some first := m.steps[0]? | return false
  let [⟨.startDrag t text,.privileged t' (.startDrag value)⟩] := first.output.records | return false
  let some transfer := m.state.host.route.transfer | return false
  let some root := m.state.host.route.root | return false
  let some target := root.locate [1] | return false
  let .ok over := Headless.send p m (pointer .move 22) | return false
  let .ok done := Headless.send p over (pointer (.up 1) 24) | return false
  let some release := done.steps[0]? | return false
  let [.drop d] := release.output.processed | return false
  let .ok again := Headless.send p done (pointer (.up 1) 24) | return false
  let .ok (_,trace) := Headless.record p cfg #[pointer .enter,pointer (.down 1),
    pointer .move 22,pointer (.up 1) 24,pointer (.up 1) 24] | return false
  let .ok replay := trace.replay p cfg | return false
  return replay.state.model.log == again.state.model.log && !first.output.published && t == token && t' == token && value == text && text == "🦊" &&
    m.state.stagedDrag.isNone && over.state.model.log == m.state.model.log &&
    release.output.retry.length == 1 && done.steps.size == 2 && d.position == ⟨24,6⟩ &&
    d.text == text && d.source == transfer.source.owner.id && d.target == target.id &&
    done.state.host.route.transfer.isNone && done.state.host.route.dragClaim.isNone &&
    again.state.model.log == [.start token,.seen,.drop d,.seen]

private def target (cfg : Cfg) (panel : Panel) : Option (List Msg) := do
  let p := app "safe"
  let m ← (press p cfg).toOption
  let m ← (Headless.send p m (.retry [{message := .panel panel}])).toOption
  let m ← (Headless.send p m (pointer (.up 1) 24)).toOption
  guard (m.state.host.route.transfer.isNone && m.state.host.route.grab.isNone)
  return m.state.model.log.drop 2

private def repair (cfg : Cfg) : Bool :=
  target cfg .revised == some [.text "new",.seen] &&
    [.covered,.disabled,.replaced,.reject].all (fun panel => target cfg panel == some [.seen]) &&
    target {cfg with host.routing.secure := fun id => id.path.reversed.head? == some (.position 1)} .ready == some [.seen]

private def cancel (cfg : Cfg) : Bool := Id.run do
  let p := app "same"
  let .ok m := press p cfg | return false
  let .ok done := Headless.send p m (pointer (.up 1)) | return false
  let .ok escaped := Headless.send p m (.native (.key {physical := 1,logical := .escape,down := true}))
    | return false
  let .ok leave := Headless.send p m (pointer .leave) | return false
  let .ok blur := Headless.send p m (.native (.window (.focus false))) | return false
  let .ok a := Headless.send p escaped (pointer (.up 1)) | return false
  let .ok b := Headless.send p leave (pointer (.up 1)) | return false
  let (closed,_) := Runtime.step p m.state .pump [.quit]
  return done.state.model.log.drop 1 == [.text "same",.seen] &&
    escaped.state.host.route.transfer.isNone && escaped.state.host.route.dragClaim.isSome &&
    a.state.model.log.drop 1 == [.seen,.seen] && b.state.model.log.drop 1 == [.seen] &&
    blur.state.host.route.transfer.isNone && blur.state.model.log.length == 1 &&
    closed.host.route.transfer.isNone && closed.stagedDrag.isNone

private def blocked (cfg : Cfg) : Bool := Id.run do
  let p := app "ok" true
  let .ok m := press p cfg | return false
  let [.app 2,.startDrag token "ok"] := m.pending | return false
  let .ok accepted := Headless.send p m (.acknowledge 0) | return false
  let .ok delivered := Headless.send p accepted (pointer (.up 1)) | return false
  let .ok old := Headless.send p m (.clock (lim.activationWindow + 1)) | return false
  let .ok denied := Headless.send p old (.acknowledge 0) | return false
  let some step := denied.steps[0]? | return false
  let [_,⟨.startDrag t _,.denied _⟩] := step.output.records | return false
  let .ok clicked := Headless.send p denied (pointer (.up 1)) | return false
  return m.state.host.route.transfer.isNone && accepted.state.host.route.transfer.isSome &&
    delivered.state.model.log == [.start token,.text "ok",.seen] &&
    denied.state.host.route.transfer.isNone && t == token && !step.output.errors.isEmpty &&
    clicked.state.model.log == [.start token,.tap,.seen]

private def invalid (cfg : Cfg) : Bool := Id.run do
  for bad in ["12345","a\x00b"] do
    let .ok m := press (app bad) cfg | return false
    if m.state.host.route.transfer.isSome || m.steps.all (·.output.errors.isEmpty) then return false
  let p := app "good"
  let .ok m := press p cfg | return false
  let [.start token] := m.state.model.log | return false
  let (dup,o) := Runtime.step p m.state .pump [.startDrag token "late"]
  let (released,_) := Runtime.step p dup (pointer (.up 1))
  let (after,err) := Runtime.step p released .pump [.startDrag token "late"]
  return !o.errors.isEmpty && released.model.log == [.start token,.text "good"] &&
    !err.errors.isEmpty && after.host.route.transfer.isNone

/-- Check issuance, queue retries and the callbacks of the installed targets. -/
def suite : Suite where
  name := "app.dragDrop"
  run := do
    let .ok face := Face.parse lim Driver.FontAsset.interRegular.bytes
      | return ← expect "internal drop font" false
    let cfg : Cfg := {context := {fonts := .single face,constraints := .tight ⟨32,16⟩}
                      target := {w := 32,h := 16}}
    let a ← expect "guarded receipt, staged drag and one drop across retries" (delivery cfg)
    let b ← expect "current handler, overlay, protection and lost owner" (repair cfg)
    let c ← expect "completion, blur, Escape and leave consume the click" (cancel cfg)
    let d ← expect "blocked command admission and expired token refusal" (blocked cfg)
    let e ← expect "oversized, NUL, repeated and ungrabbed drags" (invalid cfg)
    return a+b+c+d+e

end Tests.App.DragDrop

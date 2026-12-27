import LeanGtk.App.Program
import LeanGtk.Event.Validate
import Tests.Kit.Suite

/-! # Application API and activation traces (Plan.md §4.11 C-1, C-2, §5.2, §5.7–5.9) -/

namespace Tests.App.Program

open LeanGtk

private def click : LeanGtk.Event := ⟨.pointer ⟨.down 1, ⟨4,8⟩, {},none⟩,false⟩

private def operations : List Privileged :=
  [.clipboardWrite "draft",.openURI "https://example.org",.openDialog {id := 1,mode := .openFile,title := "Open"},
   .startDrag "card"]

private abbrev Request := Cmd Nat String

private def checks : Bool := Id.run do
  let lim := { Limits.default with activationWindow := 5 }
  let start := Activation.State.initial.tick lim 10
  let (s, some first) := start.observe click | return false
  let key : LeanGtk.Event := ⟨.key {physical := 32,logical := .space,down := true},false⟩
  let (next, some second) := (s.tick lim 12).observe key | return false
  let deadline := (next.tick lim 15).tick lim 4
  let later := deadline.tick lim 16
  return first.serial == 0 && second.serial == 1 && deadline.now == 15 &&
    operations.all fun op =>
      let cmd : Request := .guarded first op
      let ok := match cmd.execute lim deadline with
        | .ok (.privileged token payload) => token == first && op == payload
        | _ => false
      ok && !(cmd.execute lim start).isOk && !(cmd.execute lim later).isOk &&
        later.accepts lim second && !s.accepts lim second

private def barriers : Bool := Id.run do
  let raw := [click.raw,.window (.focus false)]
  let [press,release,loss] := (Validator.run .default {} raw).events | return false
  let repeated : LeanGtk.Event := ⟨.key {physical := 38,logical := .character 'a',down := true,«repeat» := true},false⟩
  let passive : LeanGtk.Event := ⟨.pointer ⟨.move,⟨0,0⟩,{},none⟩,false⟩
  return Activation.genuine press && release.synthetic &&
    [release,loss,repeated,passive,{ click with synthetic := true }].all fun e =>
      (Activation.State.initial.observe e).2.isNone

private def trace : Bool := Id.run do
  let lim := { Limits.default with activationWindow := 3 }
  let pre : List (Activation.Action Nat String) := [.clock 8,.input click]
  let (_,some token) := (Activation.State.initial.tick lim 8).observe click | return false
  let cmd : Request := .clipboardWrite token "old"
  let trace := pre ++ [.command cmd,.clock 12,.clock 7,.command (.app "new")]
  let now := Activation.replay lim trace
  return now.issued == 1 && now.now == 12 && !(cmd.execute lim now).isOk &&
    match Cmd.execute lim now (.app "new" : Request) with
    | .ok (.app effect) => effect == "new"
    | _ => false

private inductive Msg where
  | frame (info : FrameInfo)
  | key (e : KeyEvent)
  | copy (act : UserActivation)

private def program : LeanGtk.Program Nat Msg String Unit where
  init := (0, [.app "start"])
  update msg s :=
    match msg with
    | .frame info => (info.time, [.app "audio"])
    | .key _ => (s + 1, [])
    | .copy act => (s, [.clipboardWrite act (toString s)])
  scene _ := Window "NES" (pure ⟨⟩)
  subscriptions _ := [.frames Msg.frame, .rawKeys Msg.key, .activated fun _ => Msg.copy]

private def api : Bool :=
  let view : Nat → View (Update Nat) := fun _ => Group (pure ⟨⟩)
  let counter := App.simple (title := "Counter") (init := 1) view
  let plain := App.simple (init := 2) view
  (counter.scene 0).title == "Counter" && (counter.update (· + 1) 5).1 == 6 &&
    plain.init.1 == 2 && (plain.update id 8).2.isEmpty &&
    (program.scene 0).title == "NES" && (program.subscriptions 0).length == 3 &&
    (program.update (.frame ⟨45,5⟩) 0).1 == 45 && (program.onEffect 0 ()).isNone

/-- Verify fresh, unknown, expired and repaired events, host effects and sample APIs. -/
def suite : Suite where
  name := "app.program"
  run := do
    let mut failures := 0
    failures := failures + (← expect "four guarded operations at the deadline" checks)
    failures := failures + (← expect "synthetic and passive input do not mint" barriers)
    failures := failures + (← expect "clock rollback cannot restore authority" trace)
    failures := failures + (← expect "simple and effectful program APIs" api)
    return failures

end Tests.App.Program

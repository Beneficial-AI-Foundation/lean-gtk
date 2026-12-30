import LeanGtk.Test.Harness
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import Tests.App.HostedBacklog
import Tests.Kit.Suite

/-! # Pure test harness, golden bytes and step-by-step replay (Plan.md §5.9, §9) -/

namespace Tests.Backend.Headless

open LeanGtk

private structure Counter where
  count : Nat := 0
  name : String := ""

private def counterView (s : Counter) : View (Update Counter) :=
  VStack do
    Text s!"Hello, {s.name}"
    TextField "Your name" ⟨s.name,fun name old => {old with name}⟩
    Button "+" (fun old => {old with count := old.count + 1})
    Text (toString s.count)

private def counterTest : UITest Unit := do
  let app ← launch (App.simple (init := ({} : Counter)) counterView)
  app.tap (.button "+")
  app.type (.textField "Your name") "Ada"
  app.expect (.text "Hello, Ada")
  app.expectSnapshot "counter-ada"

private def actions : UITest Unit := do
  let app ← launch (App.simple (init := ({} : Counter)) counterView)
  app.type (.role .textField "Your name") "abc"
  app.key .backspace
  app.expect (.text "Hello, ab")
  app.scroll (.button "+") ⟨0,2⟩
  app.advance 12345

private def check (cfg : UITest.Config) : Bool := Id.run do
  let .ok (_,report) := UITest.run {cfg with record := true} counterTest | return false
  let #[("counter-ada",png)] := report.snapshots | return false
  let .ok _ := report.replay () | return false
  let .ok _ := UITest.run {cfg with goldens := report.snapshots} counterTest | return false
  let .error _ := UITest.run {cfg with goldens := #[("counter-ada",.empty)]} counterTest
    | return false
  -- Boot, then enter/down/up on the button, move/down/up on the field and commit.
  -- Visual-only publications must never submit extra application messages.
  return png.size > 8 && (report.samples.filter (·.published)).size == 8 &&
    report.samples.map (·.processed) == #[0,0,0,1,0,0,0,1]

private def input (cfg : UITest.Config) : Bool := Id.run do
  let .ok (_,report) := UITest.run cfg actions | return false
  let some last := report.samples.back? | return false
  return last.clock == 12345 && report.samples.any fun sample =>
    sample.events.any fun event => match event.raw with | .scroll _ => true | _ => false

private def crossings (cfg : UITest.Config) : Bool := Id.run do
  let script : UITest Unit := do
    let app ← launch (App.simple (init := ({} : Counter)) counterView)
    app.scroll (.button "+") ⟨0,2⟩
    app.event (.pointer {action := .leave, position := ⟨0,0⟩})
    app.tap (.button "+")
    app.expect (.text "1")
  let .ok (_,report) := UITest.run cfg script | return false
  let events := report.samples.toList.flatMap fun s => s.events
  return (events.filter fun e => match e.raw with
    | .pointer p => p.action == .enter
    | _ => false).length == 2 && events.any fun e => match e.raw with
      | .scroll _ => true
      | _ => false

private def typed (c : UITest.Config) : Bool := Id.run do
  let cfg : Runtime.Config Nat .default :=
    {context := {fonts := c.fonts,constraints := .tight ⟨120,50⟩},target := {w := 120,h := 50}}
  let p : Program Nat Nat Nat Nat :=
    { init := (0,[.app 7,.after 1 2]), onEffect := fun _ r => some r
      update := fun m n => (n+m,[]), scene := fun n => Window "" (Text (toString n)) }
  let .ok (a,t) := LeanGtk.Headless.record p cfg #[.clock 1,.effectDone 0 4] | return false
  let .ok b := t.replay p cfg | return false
  let some middle := t.samples[1]? | return false
  let corrupt := {t with samples := t.samples.setIfInBounds 1 {middle with pixels := none}}
  let .error _ := corrupt.replay p cfg | return false
  return a.state.model == 6 && b.state.model == 6 && t.samples.size == 3

/-- Verify the public script, native keyboard and scroll path, and replay failures. -/
def suite : Suite where
  name := "backend.headless"
  run := do
    let data ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default data | return ← expect "headless font" false
    let cfg : UITest.Config := {fonts := .single face,width := 200,height := 150}
    let a ← expect "counter, snapshot bytes and replay" (check cfg)
    let b ← expect "key, scroll and virtual clock" (input cfg)
    let c ← expect "typed effects, timer and changed intermediate pixels" (typed cfg)
    let d ← expect "scroll on first entry and tap after leaving" (crossings cfg)
    let e ← Tests.App.HostedBacklog.headless data
    return a+b+c+d+e

end Tests.Backend.Headless

import LeanGtk.App.Runtime
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Headless host transactions against real programs (Plan.md §3.3, §4.7, §5.9) -/

namespace Tests.App.Runtime

open LeanGtk
open LeanGtk.Runtime

private def lim : Limits := {Limits.default with eventQueue := 2, msgsPerFrame := 1}
private abbrev Cfg := Config Nat lim

private def pointer {μ : Type} (a : PointerAction) : HostInput μ Nat :=
  .native (.pointer {action := a, position := ⟨3,3⟩})

private def counter : Program Nat Nat Nat Nat where
  init := (0,[])
  update msg n := (n+msg,[.app (n+msg)])
  scene n := Window (toString n) (Button (toString n) 1)
  onEffect _ r := some r

private def click (cfg : Cfg) : Bool := Id.run do
  let (s,o) := start counter cfg
  let some first := s.front | return false
  let (pressed,down) := step counter s (pointer (.down 1))
  let some held := pressed.front | return false
  let (released,up) := step counter pressed (pointer (.up 1))
  let some second := released.front | return false
  let (n,reply) := step counter released (.effectDone 0 4)
  let (_,idle) := step counter n .pump
  let (exposed,refresh) := step counter n (.native (.window .expose))
  let (resized,changed) := step counter exposed (.native (.window (.resized ⟨64,32⟩)))
  let #[full] := refresh.present | return false
  let #[smaller] := changed.present | return false
  let (closed,last) := step counter resized (.native (.window .closeRequested))
  return closed.closed && last.exit == some 0 && o.published && !o.frame && down.published &&
    pressed.model == 0 && down.processed.isEmpty && held.surface.bytes != first.surface.bytes &&
    held.surface.bytes != second.surface.bytes &&
    up.published && up.effects == #[(0,1)] && released.model == 1 &&
    first.surface.bytes != second.surface.bytes && released.title == "1" &&
    n.model == 5 && reply.effects == #[(1,5)] &&
    !idle.published && !idle.frame && idle.wakeAt.isNone &&
    full.bytes.size == 80*40*4 && resized.cfg.target.w == 64 && smaller.bytes.size == 64*32*4

-- Visual state alone invalidates the frame. A key release repaints without
-- dispatching the button again, and a focus reset cancels a held key.
private def interactions (cfg : Cfg) : Bool := Id.run do
  let app := {counter with update := fun _ n => (n,[])}
  let key := fun code logical down => HostInput.native (μ := Nat) (ρ := Nat)
    (.key {physical := code,logical,down})
  let (a,_) := start app cfg
  let (b,hover) := step app a (pointer .enter)
  let (c,leave) := step app b (pointer .leave)
  let (d,tab) := step app c (key 1 .tab true)
  let (e,press) := step app d (key 2 .space true)
  let (f,release) := step app e (key 2 .space false)
  let (g,_) := step app f (key 3 .enter true)
  let (h,blur) := step app g (.native (.window (.focus false)))
  let pixels := fun (s : State Nat Nat lim) => s.front.map (·.surface.bytes)
  return hover.published && leave.published && pixels a != pixels b && pixels a == pixels c &&
    tab.published && pixels d != pixels c && press.processed == [1] && pixels d != pixels e &&
    release.published && release.processed.isEmpty && pixels f == pixels d &&
    g.host.route.keyboard.isSome && h.host.route.keyboard.isNone && h.host.route.focus.isNone &&
    blur.published && pixels h == pixels a

private def burst : Program Nat Nat Nat Nat where
  init := (0,[])
  update d n := (10*n+d,[.app d])
  scene n := Window (toString n) (if n == 1 then
    .emit {kind := .text, props := {environment := #[(EnvKey.textScale.name,.unit)]}}
    else Button (toString n) n)
  subscriptions _ := [1,2,3,4].map fun d => .rawKeys (fun _ => d)

private def overflow (cfg : Cfg) : Bool := Id.run do
  let (init,_) := start burst cfg
  let (a,x) := step burst init (.native (.key {physical := 1, logical := .space, down := true}))
  let some one := continuation (ρ := Nat) a x | return false
  let (b,y) := step burst a one x.retryCommands
  let some two := continuation (ρ := Nat) b y | return false
  let (c,z) := step burst b two y.retryCommands
  let some three := continuation (ρ := Nat) c z | return false
  let (d,q) := step burst c three z.retryCommands
  let (f,u) := step burst d (.acknowledge 0) q.retryCommands
  let (_,v) := step burst f (.acknowledge 1) u.retryCommands
  return a.model == 1 && b.model == 12 && c.model == 123 && d.model == 1234 &&
    a.title == "0" && c.title == "0" && d.title == "1234" && x.errors.isEmpty &&
    x.frame && y.frame && z.frame && !q.frame && x.retry.map (·.message) == [3,4] &&
    !x.published && !y.published && !z.published && q.published && q.retryCommands.length == 2 &&
    x.effects ++ y.effects ++ z.effects ++ q.effects ++ u.effects ++ v.effects ==
      #[(0,1),(1,2),(2,3),(3,4)] && v.retryCommands.isEmpty && f.host.route.activation.issued == 1

private def localCounter : Program Nat (LocalMsg Nat) Nat Nat where
  init := (0,[])
  update _ _ := (999,[.quit])
  scene _ := Window "" (stateful "count" (0 : Nat) fun n set => Button (toString n) (set (n+1)))

private def localClick (cfg : Cfg) : Bool := Id.run do
  let (s,_) := startLocal localCounter {context := cfg.context,target := cfg.target}
  let (pressed,_) := stepLocal localCounter s (pointer (.down 1))
  let (released,out) := stepLocal localCounter pressed (pointer (.up 1))
  let some tree := released.tree | return false
  let some child := tree.locate [0] | return false
  return released.model == 0 && child.props.label == "1" && out.published &&
    out.exit.isNone && out.errors.isEmpty

private def lifecycle : Program Nat Nat Nat Nat where
  init := (0,[.task ⟨fun _ => 3⟩,.after 5 2])
  update msg n := (n+msg,if msg == 2 then [.quit] else [])
  scene n := Window (toString n) (.emit {
    kind := .button, handlers := {onAppear := some 1,onDisappear := some 4}})

private def departures (cfg : Cfg) : Bool := Id.run do
  let (a,x) := start lifecycle cfg
  let some tree := a.tree | return false
  let (b,y) := step lifecycle a .pump [.focus tree.id]
  let (c,z) := step lifecycle b (.clock 5)
  let (d,q) := step lifecycle c .pump
  return x.tasks.size == 1 && x.frame && b.model == 1 && b.host.route.focus == some tree.id &&
    y.wakeAt == some 5 && c.closed && c.front.isNone && z.cancelTasks == [0] &&
    z.exit.isNone && d.model == 7 && q.exit == some 0 && !q.frame

/-- Exercise native dispatch, partial publication barriers and command retries. -/
def suite : Suite where
  name := "app.runtime"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "runtime font" false
    let cfg : Cfg := {context := {fonts := .single face, constraints := .tight ⟨80,40⟩}
                      target := {w := 80,h := 40}}
    let a ← expect "counter click, reply, idle, exposure and resize" (click cfg)
    let b ← expect "one publication across four budgets, retries and effect order" (overflow cfg)
    let c ← expect "local setter through a real pointer click" (localClick cfg)
    let d ← expect "init task, focus, deadline and lifecycle at exit" (departures cfg)
    let e ← expect "hover, focus, keyboard press, release and blur" (interactions cfg)
    return a+b+c+d+e

end Tests.App.Runtime

import LeanGtk.Widgets.SecureField
import LeanGtk.View.Builder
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

private def scrollWindow (cfg : Cfg) : Bool := Id.run do
  let app := {counter with scene := fun _ => Window "Scroll" (ScrollView do
    Button "A" 1
    Button "B" 2
    Button "C" 3
    Button "D" 4)}
  let get := fun (s : State Nat Nat lim) => (s.host.route.root.map (·.box.scrollState.offset)).getD 0
  let (a,_) := start app cfg
  let (b,_) := step app a (pointer .enter)
  let (c,wheel) := step app b (.native (.scroll {position := ⟨3,3⟩,delta := ⟨0,18⟩}))
  let (momentum,wake) := step app c (.clock 30000000)
  let (d,_) := step app c (.native (.key {physical := 1,logical := .tab,down := true}))
  let (e,keyboard) := step app d (.native (.key {physical := 2,logical := .end,down := true}))
  let sample := fun action y => HostInput.native (μ := Nat) (ρ := Nat)
    (.pointer {action,position := ⟨78,y⟩})
  let (f,_) := step app e (sample (.down 1) 2)
  let (g,_) := step app f (sample .move 95)
  let (h,_) := step app g (sample (.up 1) 95)
  let (i,_) := step app h (.native (.window (.resized ⟨80,220⟩)))
  return wake.published && decide (get momentum > 18) && e.animation.scroll.tracks.isEmpty &&
    wheel.published && keyboard.published && get c == 18 && decide (18 < get e) &&
    get f == 0 && get g == get e && get h == get e && get i == 0 &&
    h.host.route.grab.isNone && h.host.route.barDrag.isNone && i.model == 0

private def animatedScroll (cfg : Cfg) : Bool := Id.run do
  let app := {counter with scene := fun n => Window "Scroll" (if n % 2 != 0 then Button "Done" 1 else
    ScrollView do
      Button "A" 1
      Button "B" 2
      Button "C" 3
      Button "D" 4
      Button "E" 5
      Button "F" 6)}
  let get := fun (s : State Nat Nat lim) => (s.host.route.root.map (·.box.scrollState.offset)).getD 0
  let (a,_) := start app {cfg with host.interval := 10000000}
  let some tree := a.tree | return false
  let seek := Cmd.scrollTo (μ := Nat) (ε := Nat) tree.id 90 (some (.linear 100000000))
  let (b,startOut) := step app a .pump [.scrollTo tree.id 10,seek]
  let (mid,wake) := step app b (.clock 50000000)
  let some root := mid.host.route.root | return false
  let some hit := hitTest root ⟨3,3⟩ | return false
  let some first := b.host.route.root.bind (fun r => hitTest r ⟨3,3⟩) | return false
  let (last,terminal) := step app mid (.clock 100000000)
  let (_,idle) := step app last .pump
  let (snap,stop) := step app mid (.appearance {reduceMotion := true})
  let (gone,drop) := step app mid (.retry [{message := 1}])
  let (_,invalid) := step app gone .pump [seek]
  let (replaced,_) := step app gone (.retry [{message := 1}])
  let (later,_) := step app replaced (.clock 100000000)
  let (_,early) := start {app with init := (0,[seek])} cfg
  let (held,partialOut) := step app a (.retry [{message := 0},{message := 0}]) [seek]
  let (ready,done) := step app held .pump
  let (full,blocked) := step app a .pump [.app 1,.app 2,.app 3,seek]
  let (released,resumed) := step app full (.acknowledge 0) blocked.retryCommands
  return startOut.errors.isEmpty && startOut.frame && get b == 10 && get mid == 50 &&
    first.id != hit.id && wake.frame && !wake.present.isEmpty && terminal.published &&
    get last == 90 && !terminal.frame && !idle.published && idle.wakeAt.isNone &&
    get snap == 90 && !stop.frame && gone.animation.scroll.tracks.isEmpty && !drop.frame &&
    !early.errors.isEmpty && get replaced == 0 && get later == 0 &&
    (replaced.tree.map (·.id)) == some tree.id && replaced.animation.scroll.tracks.isEmpty &&
    !invalid.errors.isEmpty && !partialOut.published && get held == 0 &&
    done.published && ready.animation.scroll.tracks.length == 1 &&
    blocked.retryCommands.length == 2 && full.animation.scroll.tracks.isEmpty &&
    resumed.retryCommands.isEmpty && released.animation.scroll.tracks.length == 1

private def fieldWindow (cfg : Cfg) : Bool := Id.run do
  let app : Program String Nat Nat Nat := {
    init := ("",[]), scene := fun _ => Window "Field" (TextField "Name" ⟨"",String.length⟩)
    update := fun n _ => (toString n,[]) }
  let (a,_) := start app cfg
  let (b,_) := step app a (.native (.key {physical := 1,logical := .tab,down := true}))
  let (c,out) := step app b (.native (.text (.commit "A\r\nB")))
  return c.model == "3" && out.processed == [3] &&
    b.cfg.context.controls.selection == some (0,0)

-- Changing the protection policy at a stable focus identity must not carry
-- the old editor's undo history or clipboard permission across the boundary.
private def secretWindow (cfg : Cfg) : Bool := Id.run do
  let app : Program (Bool × String) (Option String) Empty Unit := {
    init := ((true,""),[.task ⟨fun _ => none⟩])
    update := fun msg s => (match msg with
      | some value => ((s.1,value),[])
      | none => ((!s.1,s.2),[.task ⟨fun _ => none⟩]))
    scene := (fun s =>
      let b : Binding String (Option String) := ⟨s.2,some⟩
      Window "Field" (if s.1 then SecureField "Key" b else TextField "Key" b)) }
  let key := fun logical ctrl => HostInput.native (μ := Option String) (ρ := Unit)
    (.key {physical := 1,logical,down := true,modifiers := {control := ctrl}})
  let (a,_) := start app {context := cfg.context,target := cfg.target}
  let (b,_) := step app a (key .tab false)
  let (c,_) := step app b (.native (.text (.commit "áb")))
  let (d,_) := step app c (key (.character 'z') true)
  let (e,_) := step app d (key (.character 'y') true)
  let (f,_) := step app e (key (.character 'a') true)
  let some ed := f.host.route.editor | return false
  let some tree := f.tree | return false
  let .ok none := TextField.cut ed.input id | return false
  let (g,_) := step app f (.taskDone 0 none)
  let some plain := g.host.route.editor | return false
  let (h,_) := step app g (key (.character 'a') true)
  let some selected := h.host.route.editor | return false
  let (i,_) := step app h (.taskDone 1 none)
  let some again := i.host.route.editor | return false
  return c.model.2 == "áb" && d.model.2.isEmpty && e.model.2 == "áb" &&
    tree.props.text == "••" && ed.input.secret && ed.input.buffer.selected == "áb" &&
    (TextField.copy ed.input id).isNone && !plain.input.secret && plain.input.history.length == 0 &&
    TextField.copy selected.input id == some "áb" && again.input.secret &&
    again.input.history.length == 0 && again.owner == ed.owner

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
    let f ← expect "wheel, keyboard, scrollbar capture, resize" (scrollWindow cfg)
    let g ← expect "focused field and single-line commit" (fieldWindow cfg)
    let h ← expect "protected clipboard, undo, redo and field policy changes" (secretWindow cfg)
    let i ← expect "animated scroll geometry, lifecycle, retries and reduction" (animatedScroll cfg)
    return a+b+c+d+e+f+g+h+i

end Tests.App.Runtime

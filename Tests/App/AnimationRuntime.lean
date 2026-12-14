import LeanGtk.App.Runtime
import LeanGtk.View.Builder
import LeanGtk.Widgets.Toggle
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.View.Transition
import Tests.Kit.Suite

/-! # Animation through the real runtime (Plan.md §3.3, §4.8 A-5…A-7 and §4.9 X-7) -/

namespace Tests.App.AnimationRuntime
open LeanGtk LeanGtk.Runtime

private def lim := { Limits.default with eventQueue := 2, msgsPerFrame := 1 }
private abbrev Cfg := Config Nat lim
private abbrev App := Program Nat Nat Nat Unit
private abbrev WindowState := State Nat Nat lim
private def duration : Nat := 100000000

private def moving (n : Nat) : View Nat :=
  let left := if n % 2 == 0 then 0 else 64
  (Button "X" (withAnimation (.linear duration) 1)).insets
    { leading := left, trailing := 64 - left }

private def program : App where
  init := (0,[])
  update msg n := (n+msg,[])
  scene n := Window (toString n) (moving n)

private def pointer (action : PointerAction) (x : Len) : HostInput Nat Unit :=
  .native (.pointer { action, position := ⟨x,16⟩ })

private def button (s : WindowState) : Option (LaidOut Nat lim) :=
  s.host.route.root.bind fun root => root.locate [0]

private def pos (s : WindowState) : Option Len := (button s).map (·.origin.x)

private def clicked (cfg : Cfg) : WindowState × HostOutput Nat Nat :=
  let (s,_) := start program cfg
  let (s,_) := step program s (pointer (.down 1) 16)
  step program s (pointer (.up 1) 16)

private def sampled (cfg : Cfg) : Bool := Id.run do
  let (s,out) := clicked cfg
  let (early,_) := step program s (.clock 1000)
  let (mid,wake) := step program early (.clock (duration / 2))
  let some b := button mid | return false
  let some root := mid.host.route.root | return false
  let some front := mid.front | return false
  let some tree := mid.accessibility | return false
  let some entry := tree.lookup b.id | return false
  let some hit := hitTest root ⟨48,16⟩ | return false
  let (last,terminal) := step program mid (.clock duration)
  let (idle,rest) := step program last .pump
  return s.model == 1 && out.processed == [1] && out.errors.isEmpty && out.frame &&
    pos s == some 0 && pos early == some 0 && b.origin.x == 32 &&
    wake.published && wake.frame && !wake.present.isEmpty &&
    front.surface.get 40 16 != .transparent && front.surface.get 16 16 == .transparent &&
    hit.id == b.id && (hitTest root ⟨80,16⟩).isNone && entry.bounds == b.frame &&
    entry.focused && mid.host.route.focus == some b.id &&
    pos last == some 64 && terminal.published && !terminal.frame &&
    terminal.wakeAt.isNone && idle.animation.tracks.isEmpty &&
    !rest.published && !rest.frame && rest.wakeAt.isNone

private def redirect (cfg : Cfg) : Bool := Id.run do
  let (s,_) := clicked cfg
  let (mid,_) := step program s (.clock (duration / 2))
  let (down,_) := step program mid (pointer (.down 1) 48)
  let (back,o) := step program down (pointer (.up 1) 48)
  let (half,_) := step program back (.clock duration)
  let (done,_) := step program half (.clock (duration + duration / 2))
  return o.processed == [1] && back.model == 2 && pos back == some 32 &&
    pos half == some 16 && pos done == some 0 && done.animation.tracks.isEmpty

private def retries (cfg : Cfg) : Bool := Id.run do
  let (s,_) := start program cfg
  let batch : List (Host.Pending Nat) :=
    [{message := 1, animation := some (.linear duration)},{message := 0},{message := 0}]
  let (one,o) := step program s (.retry batch)
  let (two,p) := step program one (.retry o.retry)
  let (three,q) := step program two .pump
  let (mid,_) := step program three (.clock (duration / 2))
  return !o.published && !p.published && o.retry.length == 1 &&
    one.animation.pending == some (.linear duration) && two.animation.pending == one.animation.pending &&
    q.published && q.frame && three.animation.pending.isNone &&
    pos three == some 0 && pos mid == some 32

private def reduced (cfg : Cfg) : Bool := Id.run do
  let (s,_) := clicked cfg
  let (stop,o) := step program s (.appearance {reduceMotion := true})
  let (down,_) := step program stop (pointer (.down 1) 80)
  let (again,_) := step program down (pointer (.up 1) 80)
  let (normal,_) := step program again (.appearance {})
  return o.published && pos stop == some 64 && stop.animation.tracks.isEmpty &&
    stop.animation.forceReduce && again.model == 2 && pos again == some 0 &&
    again.animation.tracks.isEmpty && normal.animation.tracks.isEmpty &&
    !normal.animation.forceReduce

private def implicitScope (cfg : Cfg) : Bool := Id.run do
  let app : App := { program with
    scene := fun n => Window "Implicit"
      (((moving n).animation (.linear (2*duration)) (value := n)).transition .opacity) }
  let (s,_) := start app cfg
  let (a,o) := step app s (.retry [{ message := 1 }])
  let (b,_) := step app a (.clock duration)
  return o.frame && pos b == some 32 && (b.front.bind (·.capture)).isSome &&
    ((start program cfg).1.front.bind (·.capture)).isNone

/-- A custom policy cannot accidentally advertise protected activation. -/
private def policies (cfg : Cfg) : Bool := Id.run do
  let (s,_) := start program {cfg with
    host.routing.secure := fun _ => true
    host.routing.focusable := fun _ => false}
  let some b := button s | return false
  let some tree := s.accessibility | return false
  let some item := tree.lookup b.id | return false
  return !item.actions.contains .activate && !item.actions.contains .focus

private def controls (s : WindowState) : Option ControlMotion.Values := do
  let [m] := s.animation.controls.live | none
  m.sample? m.target.owner s.animation.clock.animation

private def pixels (s : WindowState) := s.front.map (·.surface.bytes)

private def simple : App := {program with scene := fun _ => Window "Button" (Button "OK" 1)}

private def hover (cfg : Cfg) : Bool := Id.run do
  let (s,_) := start simple cfg
  let (first,o) := step simple s (pointer .enter 16)
  let (mid,tick) := step simple first (.clock 50000000)
  let some v := controls mid | return false
  let (back,_) := step simple mid (pointer .leave 16)
  let (part,_) := step simple back (.clock 100000000)
  let (done,last) := step simple part (.clock 160000000)
  let (_,idle) := step simple done .pump
  let (reduced,snap) := step simple mid (.appearance {reduceMotion := true})
  let (old,_) := start simple {cfg with controlMotion := false}
  let (instant,_) := step simple old (pointer .enter 16)
  let (quiet,_) := start simple {cfg with context.env := cfg.context.env.set .reduceMotion true}
  let (localSnap,_) := step simple quiet (pointer .enter 16)
  return o.frame && o.wakeAt == some 10000000 && pixels first == pixels s &&
    0 < v.hover && v.hover < 255 && tick.published && pixels mid != pixels s &&
    controls back == some v && pixels back == pixels mid &&
    pixels done == pixels s && last.published && !last.frame && !idle.published &&
    idle.wakeAt.isNone && done.animation.controls.live.isEmpty &&
    !snap.frame && reduced.animation.controls.live.isEmpty && pixels instant == pixels reduced &&
    localSnap.animation.controls.live.isEmpty && pixels localSnap == pixels reduced

private def pressFocus (cfg : Cfg) : Bool := Id.run do
  let (s,_) := start simple cfg
  let (down,startOut) := step simple s (pointer (.down 1) 16)
  let (mid,_) := step simple down (.clock 30000000)
  let some v := controls mid | return false
  let (up,o) := step simple mid (pointer (.up 1) 16)
  let (after,more) := step simple up (.clock 100000000)
  let some w := controls after | return false
  let (done,stop) := step simple after (.clock 120000000)
  let (plain,_) := start simple {cfg with controlMotion := false}
  let (held,_) := step simple plain (pointer (.down 1) 16)
  let (instant,_) := step simple held (pointer (.up 1) 16)
  return startOut.frame && mid.host.route.focus.isSome && v.press > 0 && v.press < 255 &&
    v.focus > 0 && v.focus < 255 && pixels mid != pixels down &&
    o.processed == [1] && up.model == 1 && controls up == some v && pixels mid == pixels up &&
    w.press == 0 && w.focus < 255 && more.frame && stop.published && !stop.frame &&
    done.animation.controls.live.isEmpty && pixels done == pixels instant

private def switching (cfg : Cfg) : Bool := Id.run do
  let app : App := {program with
    scene := fun n => Window "Toggle" (Toggle "Sync" ⟨n != 0, fun _ => 1⟩)}
  let (s,_) := start app cfg
  let (first,begin) := step app s (.retry [{message := 1}])
  let some root := first.host.route.root | return false
  let some tree := first.accessibility | return false
  let some item := tree.lookup root.id | return false
  let (mid,_) := step app first (.clock 80000000)
  let some v := controls mid | return false
  let (done,stop) := step app mid (.clock 160000000)
  let (static,_) := start {app with init := (1,[])} cfg
  return item.checked == some true && begin.frame && first.model == 1 &&
    v.toggle > 0 && v.toggle < 255 && pixels first != pixels mid && pixels mid != pixels done &&
    stop.published && !stop.frame && pixels done == pixels static

-- The departing layer uses the actual partially hovered paint. Reinsertion
-- at the original path must not restart the previous lifetime's hover.
private def departure (cfg : Cfg) : Bool := Id.run do
  let app : App := {program with scene := fun n => Window "Removal" (ZStack do
    if n % 2 == 0 then (Button "OK" 1).transition .opacity)}
  let (s,_) := start app cfg
  let (first,_) := step app s (pointer .enter 48)
  let (mid,_) := step app first (.clock 50000000)
  let [motion] := mid.animation.controls.live | return false
  let (gone,fade) := step app mid (.retry [{message := 1,animation := some (.linear duration)}])
  let (empty,_) := step app gone (.clock 150000000)
  let (again,_) := step app empty (.retry [{message := 1}])
  let some owner := Lifecycle.owner? again.host.route.session motion.target.owner.id | return false
  return gone.transitions.ghosts.size == 1 && fade.frame && pixels gone == pixels mid &&
    gone.animation.controls.live.isEmpty && empty.transitions.ghosts.isEmpty &&
    again.animation.controls.live.isEmpty && owner != motion.target.owner

/-- Exercise actual dispatch, byte presentation, focus, scheduling and retries. -/
def suite : Suite where
  name := "app.animationRuntime"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "animation runtime font" false
    let cfg : Cfg := {context := {fonts := .single face, constraints := .tight ⟨96,32⟩}
                      target := {w := 96,h := 32}, host.interval := 10000000}
    let a ← expect "published pixels, hit test, focus, accessibility and final idle" (sampled cfg)
    let b ← expect "real midpoint click continuously retargets" (redirect cfg)
    let c ← expect "one transaction across budget and queue retries" (retries cfg)
    let d ← expect "appearance snaps moving and subsequent tracks" (reduced cfg)
    let e ← expect "implicit scope and opt-in transition cache" (implicitScope cfg)
    let f ← expect "accessibility honors host policy" (policies cfg)
    let animated := {cfg with controlMotion := true}
    let g ← expect "hover reversal and host/local reduction" (hover animated)
    let h ← expect "retarget press while focus keeps running" (pressFocus animated)
    let i ← expect "switch bytes and immediate checked semantics" (switching animated)
    let j ← expect "retire sampled pixels and discard old owner" (departure animated)
    return a+b+c+d+e+f+g+h+i+j

end Tests.App.AnimationRuntime

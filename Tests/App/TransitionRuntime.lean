import LeanGtk.App.Runtime
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.View.Transition
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Live and retiring subtrees through the window runtime (Plan.md §4.8 A-8) -/

namespace Tests.App.TransitionRuntime
open LeanGtk LeanGtk.Runtime

private abbrev Cfg := Config Nat .default
private abbrev App := Program Nat Nat Nat Unit
private abbrev WindowState := State Nat Nat .default
private def duration : Nat := 100000000

private def page (n : Nat) (persistent : Bool) : View Nat :=
  ZStack (alignment := {horizontal := .leading,vertical := .top}) do
    if n == 1 then
      let effect : Transition := .move .trailing |>.combined (.scale 0.5) |>.combined .opacity
      let card := (View.Spacer ⟨40,24⟩ 0).background (.fixed (.ofRgb 255 0 0)) |>.onTap 7
      (card.frame (width := some 40) (height := some 24)).transition effect |>.id "card"
    if persistent then
      (View.Spacer ⟨8,8⟩ 0).background (.fixed (.ofRgb 0 0 255))
        |>.opacity (if n == 1 then 1 else 0.5)
        |>.animation (.linear (2*duration)) (value := n) |>.id "timed"

private def program (initial : Nat := 0) (persistent : Bool := false) : App where
  init := (initial,[])
  update msg _ := (msg,[])
  scene n := Window "Transition" (page n persistent)

private def showCard (n : Nat) : HostInput Nat Unit :=
  .retry [{message := n, animation := some (.linear duration)}]

private def pixel (s : WindowState) (x : Int) : Option UInt8 :=
  s.front.map fun b => (b.surface.get x 10).a

private def entering (cfg : Cfg) : Bool := Id.run do
  let app := program 0
  let (s,_) := start app cfg
  let (first,begin) := step app s (showCard 1)
  let (mid,tick) := step app first (.clock (duration / 2))
  let some root := mid.host.route.root | return false
  let some child := root.locate [0,0] | return false
  let some hit := hitTest root ⟨32,10⟩ | return false
  let some tree := mid.accessibility | return false
  let some node := tree.lookup child.id | return false
  let (last,finish) := step app mid (.clock duration)
  return (s.front.bind (·.capture)).isNone && first.transitions.incoming.size == 1 &&
    begin.published && begin.frame && begin.wakeAt == some 10000000 && tick.published &&
    child.frame == ⟨25,3,55,21⟩ && node.bounds == child.frame && hit.id == child.id &&
    hit.handlers.onTap == some 7 && (hitTest root ⟨4,10⟩).isNone &&
    pixel mid 32 == some 128 && pixel mid 4 == some 0 && pixel last 4 == some 255 &&
    !last.transitions.active && finish.published && !finish.frame && finish.wakeAt.isNone

private def interrupt (cfg : Cfg) : Bool := Id.run do
  let app := program 0
  let (s,_) := start app cfg
  let (first,_) := step app s (showCard 1)
  let (mid,_) := step app first (.clock (duration / 2))
  let some before := mid.front | return false
  let some child := mid.host.route.root.bind (·.locate [0,0]) | return false
  let (gone,o) := step app mid (showCard 0)
  let some after := gone.front | return false
  let some root := gone.host.route.root | return false
  let some tree := gone.accessibility | return false
  let (half,m) := step app gone (.clock duration)
  let (last,f) := step app half (.clock (duration + duration / 2))
  let (_,idle) := step app last .pump
  return o.published && o.frame && gone.transitions.incoming.isEmpty &&
    gone.transitions.ghosts.size == 1 && after.capture.isNone &&
    before.surface.bytes == after.surface.bytes && pixel gone 32 == some 128 &&
    (hitTest root ⟨32,10⟩).isNone && !gone.host.route.scope.order.contains child.id &&
    (tree.lookup child.id).isNone && (Lifecycle.owner? gone.host.route.session child.id).isNone &&
    half.transitions.active && m.frame && m.published && pixel half 45 != some 0 &&
    !last.transitions.active && pixel last 45 == some 0 && !f.present.isEmpty &&
    f.published && !f.frame && f.wakeAt.isNone && !idle.published && !idle.frame

private def combined (cfg : Cfg) : Bool := Id.run do
  let app := program 1 true
  let (s,_) := start app cfg
  let (gone,o) := step app s (showCard 0)
  let (last,tick) := step app gone (.clock duration)
  let (done,finish) := step app last (.clock (2*duration))
  let (snap,stopped) := step app gone (.appearance { reduceMotion := true })
  let (back,_) := step app snap (showCard 1)
  let (closed,_) := step app gone .pump [.quit]
  return gone.transitions.ghosts.size == 1 && !gone.animation.tracks.isEmpty && o.frame &&
    !last.transitions.active && !last.animation.tracks.isEmpty && tick.frame &&
    tick.wakeAt == some (duration + 10000000) && done.animation.tracks.isEmpty &&
    finish.published && !finish.frame && finish.wakeAt.isNone &&
    !snap.transitions.active && snap.animation.tracks.isEmpty && !stopped.frame &&
    pixel snap 10 == some 0 && !back.transitions.active && pixel back 10 == some 255 &&
    !closed.transitions.active && closed.animation.tracks.isEmpty

/-- Run the window with real layout, frame scheduling, capture and byte presentation. -/
def suite : Suite where
  name := "app.transitionRuntime"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "transition runtime font" false
    let cfg : Cfg := {context := {fonts := .single face, constraints := .tight ⟨100,60⟩}
                      target := {w := 100,h := 60}, host.interval := 10000000}
    let a ← expect "projected entry geometry, bytes and hit routing" (entering cfg)
    let b ← expect "interrupted entry continuity, isolation and exact final repaint" (interrupt cfg)
    let c ← expect "joint deadlines, reduction and shutdown" (combined cfg)
    return a+b+c

end Tests.App.TransitionRuntime

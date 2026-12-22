import LeanGtk.App.Runtime
import LeanGtk.View.Gesture
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Declarative drags through the presented route (Plan.md §4.6, §4.7 V-8, §5.6) -/

namespace Tests.View.Gesture
open LeanGtk

private inductive Msg where
  | dragged (p : Point)
  | dropped (p : Point)
  | revised (p : Point)
  | released (p : Point)
  | tapped
  | custom (slot : Nat)
  deriving BEq, Repr

private abbrev Tree := LaidOut Msg .default
private abbrev Cfg := Route.Config Msg .default
private abbrev Context := Runtime.Config Msg .default

private def card : View Msg := View.Spacer ⟨30,20⟩ 0

private def drag (v : View Msg) : View Msg :=
  v |>.gesture (Drag.onChanged Msg.dragged |>.onEnded Msg.dropped)

private def revised : Msg → Msg
  | .dragged p => .revised p
  | .dropped p => .released p
  | x => x

private def p (action : PointerAction) (x : Len := 5) (y : Len := 6) : RawEvent :=
  .pointer {action,position := ⟨x,y⟩}

private def capture (cfg : Context) : Bool := Id.run do
  let app : Program (List Msg) Msg Unit Unit := {
    init := ([],[])
    update := fun msg xs => (msg :: xs,[])
    scene := fun xs =>
      let v := drag card
      let v := if xs.isEmpty then v else View.map revised v
      Window "Drag" (v.insets {leading := if xs.isEmpty then 0 else 8}) }
  let (s,_) := Runtime.start app cfg
  let (s,_) := Runtime.step app s (.native (p .enter))
  let (s,_) := Runtime.step app s (.native (p (.down 1)))
  let (s,_) := Runtime.step app s (.native (p .move 6))
  if !s.model.isEmpty then return false
  let (a,m) := Runtime.step app s (.native (p .move 12 4))
  let (b,_) := Runtime.step app a (.native (p .leave 32))
  let (c,n) := Runtime.step app b (.native (p .move 80 7))
  let (d,u) := Runtime.step app c (.native (p (.up 1) 90 10))
  return m.published && n.published && u.published && a.host.route.grab.isSome &&
    c.host.route.grab.isSome && d.host.route.grab.isNone && d.host.route.contest.isNone &&
    d.model.reverse == [.dragged ⟨7,-2⟩,.revised ⟨75,1⟩,.released ⟨85,4⟩]

private def scene (cfg : Context) (v : View Msg) : Option Tree :=
  let app : Program Unit Msg Unit Unit := {
    init := ((),[])
    update := fun _ _ => ((),[])
    scene := fun _ => Window "Drag" v }
  (Runtime.start app cfg).1.host.route.root

private def route (cfg : Cfg) (t : Tree) (xs : List RawEvent) : Route.Output Msg .default :=
  Route.batch cfg (Route.present cfg .empty 0 t).state 1 (p .enter :: xs)

private def arena (cfg : Context) : Bool := Id.run do
  let some t := scene cfg (drag ((card.onTap Msg.tapped).frame)) | return false
  let down := p (.down 1)
  let tap := route {} t [down,p (.up 1) 6]
  let release := route {} t [down,p (.up 1) 8]
  let secondary := route {} t [p (.down 2),p .move 12,p (.up 2) 13]
  let custom : Cfg := {recognizers := fun _ => [.hover,.drag 64]
                       onGesture := fun _ d => some (.custom d.slot)}
  let win := route custom t [down,p .move 11,p (.up 1) 14]
  let lose := route {custom with recognizers := fun _ => [.drag 1024]}
    t [down,p .move 11,p (.up 1) 14]
  let double := {custom with recognizers := fun _ => [.press {kind := .doubleTap}]}
  let twice := route double t [down,p (.up 1),down,p (.up 1)]
  let second := route double t [down,p (.up 1),p (.down 1) 7,p .move 18,p (.up 1) 21]
  return tap.messages == [.tapped] && release.messages == [.dropped ⟨3,0⟩] &&
    secondary.messages.isEmpty && win.messages == [.custom 0,.custom 0,.custom 1,.custom 1] &&
    lose.messages == [.dragged ⟨6,0⟩,.dropped ⟨9,0⟩] &&
    twice.messages == [.custom 0] && second.messages == [.dragged ⟨11,0⟩,.dropped ⟨14,0⟩]

private def cancellation (cfg : Context) : Bool := Id.run do
  let some t := scene cfg (drag (card.onTap Msg.tapped)) | return false
  let some removed := scene cfg (card.onTap Msg.tapped) | return false
  let some replacement := scene cfg ((drag card).id "another") | return false
  let down := p (.down 1)
  let up := p (.up 1) 10
  let a := route {} t [down,p .move 9]
  let blur := Route.batch {} a.state 2 [.window (.focus false),up]
  let lost := Route.present {} a.state 2 replacement
  let plain := Route.present {} a.state 2 removed
  let again := Route.present {} plain.state 3 t
  let deny : Cfg := {secure := fun _ => true}
  let denied := route deny t [down,p .move 9,up]
  let revoked := Route.present deny a.state 2 t
  return a.messages == [.dragged ⟨4,0⟩] && blur.messages.isEmpty &&
    blur.state.grab.isNone && blur.state.contest.isNone && lost.state.grab.isNone &&
    (Route.native {} lost.state 3 up).messages.isEmpty &&
    (Route.native {} again.state 4 up).messages.isEmpty &&
    denied.messages.isEmpty && revoked.state.grab.isNone && revoked.messages.isEmpty &&
    (Route.close {} a.state).messages.isEmpty

/-- Check both direct runtime capture and arena arbitration on actual layouts. -/
def suite : Suite where
  name := "view.gesture"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "gesture test font" false
    let cfg : Context := {context := {fonts := .single face, constraints := .tight ⟨30,20⟩}
                          target := {w := 30,h := 20}}
    let a ← expect "capture outside window and repaired callbacks" (capture cfg)
    let b ← expect "tap, release threshold and stable custom slots" (arena cfg)
    let c ← expect "blur, replacement, modifier removal, protection and close" (cancellation cfg)
    return a+b+c

end Tests.View.Gesture

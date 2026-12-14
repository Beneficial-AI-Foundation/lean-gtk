import LeanGtk.Tree.Transition
import LeanGtk.Tree.Keyed
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.View.Transition
import LeanGtk.Event.HitTest
import LeanGtk.Event.Focus
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Transition lifetimes on real keyed scenes (Plan.md §4.8 A-8) -/

namespace Tests.Tree.Transition
open LeanGtk LeanGtk.Transitions

private abbrev Fonts := LayoutFonts .default
private abbrev Scene := Source Nat .default
private def viewport : IRect := ⟨0,0,100,60⟩

private structure Window where
  session : Lifecycle.Session Nat
  scene : Scene

private def make (fonts : Fonts) (previous : Option Window) (keys : List Nat)
    (trigger : Nat := 0) (effect : Transition := .opacity) (reduce : Bool := false)
    (message : Nat := 0) : Result Window := do
  let page : View Nat := ZStack (alignment := {horizontal := .leading,vertical := .top}) do
    for key in keys do
      let color := if key == 1 then Rgba.ofRgb 255 0 0 else .ofRgb 0 0 255
      let content := (View.Spacer ⟨40,24⟩ 0).background (.fixed color)
        |>.onTap (message + key) |>.transition .opacity
      (content.frame (width := some 40) (height := some 24)).transition effect |>.id key
  let view := (page.animation (.linear 100) (value := trigger))
  let k ← Keyed.checked .default (previous.map (·.scene.root.source)) view.one
  let (session,_) := Lifecycle.step ((previous.map Window.session).getD Lifecycle.empty) (some k.tree)
  let t ← k.tree.toLayout fonts (Env.set {} .reduceMotion reduce)
  let layout ← t.place (.tight ⟨100,60⟩)
  return ⟨session,← source session layout.root⟩

private def pixel (tree : PaintedTree) (x : Int) (y : Int := 10) : Rgba :=
  DisplayList.denote tree.displayList (x,y) .transparent

private def leaving (fonts : Fonts) : Bool := Id.run do
  let .ok a := make fonts none [1] | return false
  let .ok b := make fonts (some a) [] 1 | return false
  let .ok s := update a.scene b.scene {} 20 (some (.linear 900)) | return false
  let some ghost := s.ghosts[0]? | return false
  if s.ghosts.size != 1 || ghost.motion.timeline.deadline != 120 then return false
  let some oldHit := hitTest a.scene.root ⟨10,10⟩ | return false
  let live := s.live b.scene 70
  let .ok first := s.paint b.scene 20 viewport | return false
  let .ok mid := s.paint b.scene 70 viewport | return false
  let .ok done := s.paint b.scene 120 viewport | return false
  let .ok reduced := s.paint b.scene 70 viewport true | return false
  return (pixel first 10).a == 255 && (pixel mid 10).a == 128 && (pixel done 10).a == 0 &&
    (pixel reduced 10).a == 0 && (s.advance 119).active && !(s.advance 120).active &&
    (hitTest live ⟨10,10⟩).isNone && (Focus.Scope.ofTree live).order.isEmpty &&
    ((A11y.derive live).lookup oldHit.id).isNone && (Lifecycle.owner? b.session oldHit.id).isNone

private def entering (fonts : Fonts) : Bool := Id.run do
  let effect : Transition := .move .trailing |>.combined (.scale 0.5) |>.combined .opacity
  let .ok a := make fonts none [] | return false
  let .ok b := make fonts (some a) [1] 0 effect | return false
  let .ok s := update a.scene b.scene {} 10 (some (.linear 100)) | return false
  if s.incoming.size != 1 || !s.ghosts.isEmpty then return false
  let live := s.live b.scene 60
  let some child := live.locate [0,0] | return false
  let some target := hitTest live ⟨32,10⟩ | return false
  let .ok mid := s.paint b.scene 60 viewport | return false
  let .ok c := make fonts (some b) [1] 0 effect | return false
  let .ok carry := update b.scene c.scene s 80 | return false
  let some next := carry.incoming[0]? | return false
  return next.motion.timeline.deadline == 110 && target.handlers.onTap == some 1 &&
    child.frame == ⟨25,3,55,21⟩ && (hitTest live ⟨4,10⟩).isNone &&
    (pixel mid 32).a == 128 && (pixel mid 4).a == 0 &&
    (hitTest (s.live b.scene 10) ⟨45,10⟩).isNone && !(s.advance 110).active

private def overlap (fonts : Fonts) : Bool := Id.run do
  let .ok a := make fonts none [1,2] | return false
  let .ok b := make fonts (some a) [2,1] | return false
  let .ok reorder := update a.scene b.scene {} 0 (some .spring) | return false
  if reorder.active then return false
  let .ok c := make fonts (some b) [2] 1 | return false
  let .ok first := update b.scene c.scene reorder 10 | return false
  let .ok d := make fonts (some c) [] 2 | return false
  let .ok both := update c.scene d.scene first 40 | return false
  if both.ghosts.size != 2 || (both.advance 110).ghosts.size != 1 ||
      (both.advance 140).active then return false
  let .ok e := make fonts (some d) [1] 3 (message := 100) | return false
  let .ok returned := update d.scene e.scene both 50 | return false
  let some old := a.scene.root.locate [0,0] | return false
  let some fresh := hitTest (returned.live e.scene 80) ⟨10,10⟩ | return false
  let .ok overlapPaint := both.paint d.scene 60 viewport | return false
  let color := pixel overlapPaint 10
  return returned.ghosts.size == 2 && returned.incoming.size == 1 &&
    old.id == fresh.id && fresh.handlers.onTap == some 101 && color.r > 0 && color.b > 0 &&
    Lifecycle.owner? a.session old.id != Lifecycle.owner? e.session fresh.id

private def reduced (fonts : Fonts) : Bool := Id.run do
  let .ok a := make fonts none [1] | return false
  let .ok b := make fonts (some a) [] | return false
  let .ok quiet := update a.scene b.scene {} 0 | return false
  let .ok x := update a.scene b.scene {} 0 (some .spring) | return false
  let .ok zero := update a.scene b.scene {} 0 (some .immediate) | return false
  let .ok forced := update b.scene a.scene x 1 (some .spring) true | return false
  let .ok c := make fonts (some a) [] 1 .opacity true | return false
  let .ok localPref := update a.scene c.scene {} 0 | return false
  let .error (.limitExceeded .nodes 1 0) := x.checked {Limits.default with nodes := 0} | return false
  let .error (.limitExceeded .children _ 0) := x.checked {Limits.default with children := 0}
    | return false
  return x.active && !quiet.active && !zero.active && !forced.active && !localPref.active &&
    !(x.advance 10 true).active

/-- Actual composed pixels, interactive geometry, rebirth, cancellation and limits. -/
def suite : Suite where
  name := "tree.transition"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "transition font" false
    let fonts := LayoutFonts.single face
    let a ← expect "detached paint, no hit or focus, exact expiry" (leaving fonts)
    let b ← expect "subtree affine entry and continuation" (entering fonts)
    let c ← expect "overlapping exits, keyed reorder and rebirth" (overlap fonts)
    let d ← expect "unrequested, immediate, reduced and bounded capture" (reduced fonts)
    return a+b+c+d

end Tests.Tree.Transition

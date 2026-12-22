import LeanGtk.Tree.Presentation
import LeanGtk.Tree.Paint
import LeanGtk.Event.Focus
import LeanGtk.Event.HitTest
import Tests.Kit.Suite

/-! # Animated frames drive raster, focus, hit geometry and scrolling (Plan.md §4.8 A-7) -/

namespace Tests.Tree.Presentation
open LeanGtk

private abbrev Tree := LaidOut Nat .default
private def blue := Rgba.ofRgb 30 80 180
private def red := Rgba.ofRgb 180 10 10

private def placed (r : Retained Nat) (frame : Rect) : Tree :=
  { source := r, env := {}, style := {}, origin := frame.origin, box := {size := frame.size}
    paragraph := none, textOrigin := frame.origin, clip := none, children := #[] }

private def value (frame : Rect) (opacity : UInt8 := 255) : Anim.Attributes :=
  ⟨frame,⟨frame.x0 + 1,frame.y0 + 2⟩,opacity,red,blue⟩

private def layout : Option Tree := do
  let root := build (Node.group #[{kind := .custom "tile",handlers.onTap := some 1}])
  let child := placed (← root.children[0]?) ⟨0,0,6,6⟩
  let base := placed root ⟨0,0,6,6⟩
  return {base with box.clip := true, clip := some base.frame, children := #[child]}

private def moving : Bool := Id.run do
  let some t := layout | return false
  let sample : LaidOut.Samples := fun id =>
    if id == t.id then some ((· == .frame),value ⟨8,2,19,10⟩ 0)
    else some (fun _ => true,value ⟨6,0,18,9⟩)
  let u := t.present sample (some ⟨0,0,15,20⟩)
  let some child := u.locate [0] | return false
  let some hit := hitTest u ⟨9,3⟩ | return false
  let .ok paint := u.paint | return false
  let .ok dst := Surface.new .default 24 16 | return false
  let pixels := paint.render (.ofRect ⟨10,0,20,16⟩) dst
  return u.matchesTree t.source && hit.id == child.id && child.clip == some ⟨8,2,15,10⟩ &&
    child.textOrigin == ⟨7,2⟩ && child.style.foreground == some red &&
    u.source.props.background.isNone && u.source.props.opacity == 255 &&
    (hitTest u ⟨2,3⟩).isNone && (hitTest u ⟨7,3⟩).isNone && (hitTest u ⟨15,3⟩).isNone &&
    pixels.get 10 3 == blue && pixels.get 9 3 == .transparent && pixels.get 15 3 == .transparent

private def fading : Bool := Id.run do
  let some t := layout | return false
  let fade := fun (alpha : UInt8) (id : NodeId) =>
    if id == t.id then some ((fun k => k == Anim.Attribute.opacity),value t.frame alpha) else none
  let off := t.present (fade 0)
  let some child := off.locate [0] | return false
  let .ok paint := off.paint | return false
  let on := off.present (fade 255)
  let some back := on.locate [0] | return false
  let explicit := {off with source.props.hidden := true}
  return child.style.hidden && (Focus.Scope.ofTree off).order.isEmpty &&
    (hitTest off ⟨2,3⟩).isNone && decide paint.visualBounds.IsEmpty &&
    !back.style.hidden && (hitTest on ⟨2,3⟩).isSome &&
    (hitTest (explicit.present (fade 255)) ⟨2,3⟩).isNone

private def scroll : Bool := Id.run do
  let leaf : Node Nat := {kind := .button,handlers.onTap := some 5}
  let root := build ({kind := .scrollView,children := #[.group #[leaf],leaf]} : Node Nat)
  let some group := root.children[0]? | return false
  let some other := root.children[1]? | return false
  let some item := group.children[0]? | return false
  let content := placed group ⟨0,0,10,30⟩
  let first := {content with children := #[placed item ⟨0,0,10,30⟩]}
  let t := {placed root ⟨0,0,40,40⟩ with box.clip := true, children := #[first,placed other ⟨0,30,10,40⟩]}
  let u := t.present fun id =>
    let r : Rect := if id == t.id then ⟨0,0,40,20⟩ else
      if id == other.id then ⟨0,0,10,10⟩ else ⟨0,-60,10,-30⟩
    some (fun k => k == .frame || k == .textOrigin,value r)
  let some a := u.locate [0,0] | return false
  let some b := u.locate [1] | return false
  let some hit := hitTest u ⟨4,6⟩ | return false
  return u.box.scrollState.axis == ⟨40,20⟩ && u.box.scrollState.offset == 20 &&
    a.origin == ⟨0,-20⟩ && a.textOrigin == ⟨1,-18⟩ && b.origin == ⟨0,10⟩ &&
    a.visibleFrame == ⟨0,0,10,10⟩ && hit.id == item.id && (hitTest u ⟨4,21⟩).isNone

/-- Sparse overrides, ancestor visibility, clip replacement and offset correction. -/
def suite : Suite where
  name := "tree.presentation"
  run := do
    let a ← expect "sampled frame, text origin, fill, clips and hit" moving
    let b ← expect "zero-opacity ancestor suppresses descendants" fading
    let c ← expect "resized viewport repacks and reclamps sampled children" scroll
    return a+b+c

end Tests.Tree.Presentation

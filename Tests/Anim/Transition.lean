import LeanGtk.View.Transition
import LeanGtk.Widgets.Text
import LeanGtk.Tree.Keyed
import Tests.Kit.Suite

/-! # Transition descriptors, poses and retained identity (Plan.md §4.8 A-8, §5.2, §5.6) -/

namespace Tests.Anim.Transition
open LeanGtk

private def resting : LeanGtk.Anim.Attributes :=
  ⟨⟨10,20,90,60⟩,⟨22,30⟩,180,.ofRgb 15 51 87,.ofRgb 93 44 0⟩

private def row := Button "Shuffle" (withAnimation (.spring (response := 0.35) (damping := 0.8)) 7)

private def combinedRow : View Nat :=
  row |>.transition (.move (edge := .trailing) |>.combined .opacity)

private def label : View Nat :=
  Label "That is a lot" (symbol := .exclamationmarkTriangle) |>.transition .opacity

private def movement : Bool := Id.run do
  let east : Transition := .move (edge := .trailing)
  let west : Transition := .move (edge := .leading)
  let slide : Transition := .slide
  let enter := fun (t : Transition) rtl => t.sample .insertion resting 0 rtl
  let leave := fun (t : Transition) rtl => t.sample .removal resting 65536 rtl
  let left := enter west false
  let right := enter east false
  if left.frame != ⟨-70,20,10,60⟩ || right.frame != ⟨90,20,170,60⟩ then return false
  if left.textOrigin != ⟨-58,30⟩ || right.textOrigin != ⟨102,30⟩ then return false
  return left == enter east true && right == enter west true &&
    left == leave west false && right == leave east false &&
    enter slide false == left && leave slide false == right &&
    enter slide true == right && leave slide true == left &&
    (enter (.move .top) false).frame == ⟨10,-20,90,20⟩ &&
    (leave (.move .bottom) true).frame == ⟨10,60,90,100⟩

private def scaleFade : Bool := Id.run do
  let t : Transition := .scale |>.combined .opacity
  let start := t.sample .insertion resting 0
  let half := t.pose .insertion resting 32768
  let mid := half.root resting
  let child := half.descendant {resting with frame := ⟨30,20,70,40⟩,opacity := 91}
  let device := half.deviceMap ⟨2,by decide⟩
  let compound := ((LeanGtk.Transition.move .trailing).combined (.scale 0.5)).combined .opacity
  let endPose := compound.sample .removal resting 65536
  return start.frame == ⟨50,40,50,40⟩ && start.opacity == 0 && start.textOrigin == ⟨50,40⟩ &&
    mid.frame == ⟨30,30,70,50⟩ && mid.textOrigin == ⟨36,35⟩ && mid.opacity == 90 &&
    mid.foreground == resting.foreground && mid.background == resting.background &&
    child.frame == ⟨40,30,60,40⟩ && child.opacity == 91 &&
    device.apply ⟨44,60⟩ == ⟨72,70⟩ && endPose.frame == ⟨110,30,150,50⟩ && endPose.opacity == 0

private def progress : Bool := Id.run do
  let effects : List Transition := [.identity,.scale,.scale (-1),.scale 1.5,.slide,.move .top,
    .move .bottom,.opacity,.scale 0.3 |>.combined .slide |>.combined .opacity]
  for t in effects do
    for rtl in [false,true] do
      let entering := t.transaction .insertion resting (some .linear) false rtl
      let leaving := t.transaction .removal resting (some .easeIn) true rtl
      if entering.after != resting || leaving.before != resting ||
          t.sample .insertion resting (-100) rtl != entering.before ||
          t.sample .removal resting 99999 rtl != leaving.after then return false
      for channel in leaving.channels do
        if leaving.animation channel != some .immediate then return false
      for tick in [0,1,16384,32768,49152,65535,65536] do
        let a := t.sample .insertion resting tick rtl
        if a.opacity > resting.opacity || a.frame.x0 > a.frame.x1 || a.frame.y0 > a.frame.y1 then
          return false
  return true

private def nodes : Bool := Id.run do
  let before : View Nat := Group do
    combinedRow.id "shuffle"
    label.id "warning"
  let after : View Nat := Group do
    label.id "warning"
    (combinedRow.transition .slide).id "shuffle"
  let a := (Keyed.run none (View.map toString before).one).tree
  let b := (Keyed.run (some a) (View.map toString after).one).tree
  let some first := a.children[0]? | return false
  let some second := b.children[1]? | return false
  let some warning := b.children[0]? | return false
  return first.id == second.id && first.props.tapAnimation == some .spring &&
    first.props.transition == some (.move .trailing |>.combined .opacity) &&
    second.props.transition == some .slide && warning.props.transition == some .opacity &&
    second.handlers.onTap == some "7" && a.props.transition.isNone

/-- Both directions, subgroup geometry, bounded progress, and updated metadata. -/
def suite : Suite where
  name := "anim.transition"
  run := do
    let a ← expect "move and slide in LTR and RTL" movement
    let b ← expect "subtree transform and group opacity" scaleFade
    let c ← expect "timing endpoints, saturation and reduced motion" progress
    let d ← expect "mapped transition metadata and keyed reorder" nodes
    return a+b+c+d

end Tests.Anim.Transition

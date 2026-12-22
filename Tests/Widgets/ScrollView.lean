import LeanGtk.Widgets.ScrollView
import Tests.Kit.Suite

/-! # Vertical viewport, scrolling controls and input (Plan.md §4.5 L-10, §5.5) -/

namespace Tests.Widgets.ScrollView

open LeanGtk

private def row (height : Len) : LayoutNode := .leaf { natural := ⟨100,height⟩ }

private def measured (offset : Len) (rtl := false) (height : Len := 80) : Box :=
  layout (.scroll [row 60,row 100,row 70] offset) {rtl} (.tight ⟨120,height⟩)

private def geometry : Bool := Id.run do
  let b := measured 500
  let some a := b.children[0]? | return false
  let some endRow := b.children[2]? | return false
  let some mirrored := (measured 500 true).children[0]? | return false
  let tall := measured 500 false 300
  let some normal := tall.children[0]? | return false
  let small := layout (.scroll [] 42) {} .unbounded
  return b.clip && b.scrollState.offset == 150 && b.scrollState.axis.content == 230 &&
    a.origin == ⟨0,-150⟩ && a.box.w == 96 && endRow.frame.y1 == 80 &&
    mirrored.origin == ⟨24,-150⟩ && tall.scrollState.offset == 0 && normal.box.w == 100 &&
    small.scrollState.axis.maxOffset == 0 && small.size == ⟨24,24⟩

private def track : Bool := Id.run do
  let o : Point := ⟨10,20⟩
  let b := measured 0
  let .clip (.rect region) _ := Scroll.barPaint b o .one .dark true | return false
  let .container [] := Scroll.barPaint (measured 0 false 300) o .one .light false | return false
  return region == ⟨10,20,34,100⟩ && Scroll.barHit b o ⟨12,20⟩ true == some 0 &&
    (Scroll.barHit b o ⟨12,20⟩ false).isNone && Scroll.barHit b o ⟨128,99⟩ false == some 150 &&
    Scroll.barDrag b o ⟨0,-40⟩ == 0 && Scroll.barDrag b o ⟨0,500⟩ == 150

private def key (logical : LogicalKey) : KeyEvent :=
  {physical := 42, logical, down := true}

private def keyboard : Bool := Id.run do
  let s := (measured 0).scrollState
  let some a := Scroll.key s (key .down) | return false
  let some b := Scroll.key a (key .pageDown) | return false
  let some c := Scroll.key b (key .end) | return false
  let some d := Scroll.key c {key .space with modifiers := {shift := true}} | return false
  let some e := Scroll.key d (key .home) | return false
  let f := Scroll.wheel e {position := ⟨0,0⟩, delta := ⟨32,⟨7⟩⟩,precise := true}
  return a.offset == 24 && b.offset == 104 && c.offset == 150 && d.offset == 70 &&
    e.offset == 0 && f.offset.units == 7 &&
    (Scroll.key a {key .down with down := false}).isNone &&
    (Scroll.key a {key .up with modifiers := {control := true}}).isNone &&
    (LeanGtk.ScrollView.reveal a 80 120).offset == 40

private def standalone : Bool := Id.run do
  let s := (measured 0).scrollState
  let node := (Scrollbar "" ⟨s,Scroll.State.offset⟩).one
  let some adjust := node.handlers.onAdjust | return false
  let view := LeanGtk.ScrollView.named "Panes" (Scrollbar "Scroll" ⟨s,Scroll.State.offset⟩)
  return node.props.accessibilityLabel == some "Scroll" && adjust .increment == none &&
    adjust .decrement == some 24 && adjust .pageDown == some 80 &&
    adjust (.wheel ⟨40,24⟩) == some 24 && adjust (.point ⟨5,80⟩ ⟨24,80⟩) == some 150 &&
    view.one.props.accessibilityLabel == some "Panes" && view.one.children.size == 1

/-- Exercise the real layout driver and both public controls. -/
def suite : Suite where
  name := "widgets.scrollview"
  run := do
    let a ← expect "clamped vertical placement, resize and RTL" geometry
    let b ← expect "track, paint, endpoints and captured drag" track
    let c ← expect "keyboard-only scrolling, wheel, reveal" keyboard
    let d ← expect "standalone scrollbar and named viewport" standalone
    return a+b+c+d

end Tests.Widgets.ScrollView

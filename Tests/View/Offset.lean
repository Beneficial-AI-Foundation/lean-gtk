import LeanGtk.App.Runtime
import LeanGtk.View.Builder
import LeanGtk.View.Gesture
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import LeanGtk.View.Primitives
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Allocation, displacement and captured drags (Plan.md §4.5, §4.8 A-7, §5.6) -/

namespace Tests.View.Offset
open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev Tree := LaidOut Nat .default

private def red := Rgba.ofRgb 216 36 42
private def tile : View Nat :=
  (View.Spacer ⟨20,12⟩ 0).background (.fixed red) |>.onTap 1

private def layout (fonts : Fonts) (v : View Nat) (size : Size)
    (clip : Option Rect := none) : Result Tree := do
  let t ← (build v.one).toLayout fonts
  return (← t.place (.tight size) ⟨0,0⟩ clip).root

private def row (p : Point) : View Nat :=
  HStack (spacing := 8) (alignment := .top) do
    ((tile.offset ⟨6,0⟩ |>.offset ⟨-2,1⟩).frame (width := some 20) (height := some 12)).clipped
      |>.offset p |>.id "tile"
    View.Spacer ⟨20,12⟩ 0

private def allocation (fonts : Fonts) : Bool := Id.run do
  let .ok base := layout fonts (row ⟨0,0⟩) ⟨64,40⟩ | return false
  let .ok moved := layout fonts ((row ⟨8,5⟩).offset ⟨3,2⟩) ⟨64,40⟩ (some ⟨0,0,29,32⟩)
    | return false
  let some first := moved.locate [0] | return false
  let some leaf := moved.locate [0,0] | return false
  let some sibling := moved.locate [1] | return false
  let some old := base.locate [1] | return false
  let some hit := hitTest moved ⟨28,10⟩ | return false
  let .ok paint := moved.paint | return false
  let .ok dst := Surface.new .default 64 40 | return false
  let image := paint.render (.ofRect dst.bounds) dst
  return moved.matchesTree base.source && moved.origin == ⟨3,2⟩ &&
    moved.box.children.map (·.origin) == base.box.children.map (·.origin) &&
    sibling.origin == old.origin + (⟨3,2⟩ : Point) && first.frame == ⟨11,7,31,19⟩ &&
    leaf.origin == ⟨15,8⟩ && leaf.visibleFrame == ⟨15,8,29,19⟩ &&
    hit.id == leaf.id && (hitTest moved ⟨29,10⟩).isNone && (hitTest moved ⟨17,19⟩).isNone &&
    image.get 28 10 == red && image.get 29 10 == .transparent && image.get 17 19 == .transparent

private def text (fonts : Fonts) : Bool := Id.run do
  let label : View Nat := (Button "Move" 3).padding 4
  let shift : Point := ⟨Len.mk (-81),Len.mk 95⟩
  let .ok a := layout fonts label ⟨80,40⟩ | return false
  let .ok b := layout fonts (label.offset shift) ⟨80,40⟩ | return false
  let some x := a.locate [0] | return false
  let some y := b.locate [0] | return false
  return y.id == x.id && y.box.size == x.box.size && y.origin == x.origin + shift &&
    y.textOrigin == x.textOrigin + shift && y.paragraph.isSome

private inductive Msg where
  | dragged (p : Point)
  | dropped (p : Point)
  deriving BEq

private structure Model where
  drag : Point := ⟨0,0⟩

private def program : Program Model Msg Unit Unit where
  init := ({},[])
  update m _ := match m with
    | .dragged p | .dropped p => (⟨p⟩,[])
  scene s :=
    let card : View Msg := (View.Spacer ⟨16,12⟩ 0).background (.fixed red)
    Window "Card" <| ZStack (alignment := {horizontal := .leading,vertical := .top}) do
      card |>.offset s.drag |>.gesture (Drag.onChanged Msg.dragged |>.onEnded Msg.dropped)

private def pointer (action : PointerAction) (x : Len) : HostInput Msg Unit :=
  .native (.pointer {action,position := ⟨x,5⟩})

private def captured (fonts : Fonts) : Bool := Id.run do
  let cfg : Runtime.Config Msg .default :=
    {context := {fonts,constraints := .tight ⟨80,40⟩},target := {w := 80,h := 40}}
  let (s,_) := Runtime.start program cfg
  let (s,_) := Runtime.step program s (pointer .enter 4)
  let (s,_) := Runtime.step program s (pointer (.down 1) 4)
  let (m,_) := Runtime.step program s (pointer .move 36)
  let (u,done) := Runtime.step program m (pointer (.up 1) 44)
  let (back,_) := Runtime.step program u
    (.retry [{message := .dropped ⟨0,0⟩,animation := some (.linear 100000000)}])
  let (half,tick) := Runtime.step program back (.clock 50000000)
  let some root := half.host.route.root | return false
  let some child := root.locate [0] | return false
  let some hit := hitTest root ⟨24,5⟩ | return false
  let some front := half.front | return false
  let (last,endTick) := Runtime.step program half (.clock 100000000)
  let some final := last.front | return false
  return m.model.drag == ⟨32,0⟩ && m.host.route.grab.isSome && u.host.route.grab.isNone &&
    done.processed == [.dropped ⟨40,0⟩] && tick.frame && child.origin == ⟨20,0⟩ &&
    child.id == hit.id && (hitTest root ⟨4,5⟩).isNone && front.surface.get 24 5 == red &&
    front.surface.get 4 5 == .transparent && !endTick.frame && final.surface.get 4 5 == red

private def viewport : Program Len Len Unit Unit where
  init := (0,[])
  update y _ := (y,[])
  scene y :=
    let page : View Len := ScrollView do
      (View.Spacer ⟨32,24⟩ 0).offset ⟨0,0 - y⟩ |>.onTap 1
      (View.Spacer ⟨32,24⟩ 0).offset ⟨0,y⟩ |>.onTap 2
      View.Spacer ⟨32,24⟩ 0
    Window "Viewport" (page.mapNodes fun n => {n with initialState := .int (8*64)})

private def scrollAt (s : Runtime.State Len Len .default) (y : Len) : Bool := Id.run do
  let some r := s.host.route.root | return false
  let some a := r.locate [0] | return false
  let some b := r.locate [1] | return false
  let some c := r.locate [2] | return false
  let some hit := hitTest r ⟨8,2⟩ | return false
  return r.box.scrollState.offset == 8 && r.box.scrollState.axis == ⟨72,50⟩ &&
    a.origin.y == -8 - y && b.origin.y == 16 + y && c.origin.y == 40 && a.id == hit.id

private def scrolling (fonts : Fonts) : Bool := Id.run do
  let cfg : Runtime.Config Len .default :=
    {context := {fonts,constraints := .tight ⟨64,50⟩},target := {w := 64,h := 50}}
  let move := fun y => HostInput.retry [{message := y,animation := some (.linear 100000000)}]
  let (s,_) := Runtime.start viewport cfg
  let (start,_) := Runtime.step viewport s (move 12)
  let (half,_) := Runtime.step viewport start (.clock 50000000)
  let (endPos,_) := Runtime.step viewport half (.clock 100000000)
  let (back,_) := Runtime.step viewport endPos (move 0)
  let (reverseHalf,_) := Runtime.step viewport back (.clock 150000000)
  let (done,_) := Runtime.step viewport reverseHalf (.clock 200000000)
  return scrollAt s 0 && scrollAt start 0 && scrollAt half 6 && scrollAt endPos 12 &&
    scrollAt back 12 && scrollAt reverseHalf 6 && scrollAt done 0

/-- Cover composed offsets in layout, pixels and the real input and animation loop. -/
def suite : Suite where
  name := "view.offset"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "offset test font" false
    let fonts := LayoutFonts.single face
    let a ← expect "sibling allocation, descendants, clips, hits and paint" (allocation fonts)
    let b ← expect "fractional and negative control text displacement" (text fonts)
    let c ← expect "drag capture and animated return to origin" (captured fonts)
    let d ← expect "scroll position and displaced direct children" (scrolling fonts)
    return a+b+c+d

end Tests.View.Offset

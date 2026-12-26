import LeanGtk.Test.Harness
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Sheet
import LeanGtk.Widgets.TextEditor
import Tests.Kit.Suite

/-! # The shape of the mouse pointer (Plan.md §4.6 H-1/H-4/H-5, §4.7 V-5/V-10; issue #31)

The checks name what `Spec/Correctness/PointerShape.lean` states and run it on both runtimes. The
window is 120 by 60 logical pixels, so the places in the checks can be read off the views. -/

namespace Tests.App.PointerShape
open LeanGtk

private def lim : Limits := .default
private def about := WindowKey.named "about"
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def other : WindowRoster.Owner := ⟨about,1⟩

private inductive Msg where
  | next
  | tap
  | edit (text : String)

/-- The number of keys pressed and the number of taps. -/
private abbrev Model := Nat × Nat
private abbrev Cfg := Runtime.Config Msg lim
private abbrev P := Program Model Msg Empty Unit

/-- Every key shows the next view. -/
private def pages (view : Nat → View Msg) : P where
  init := ((0,0),[])
  update msg m := (match msg with
    | .next => (m.1+1,m.2)
    | .tap => (m.1,m.2+1)
    | .edit _ => m,[])
  scene m := Window "Shapes" (view m.1)
  subscriptions := fun _ => [.rawKeys fun e => if e.down then .next else .edit ""]

private def page (view : View Msg) : P := pages fun _ => view

private def letter (physical : UInt32) : RawEvent :=
  .key {physical,logical := .character 'a',down := true}
private def mouse (action : PointerAction) (x y : Len) : RawEvent := .pointer {action,position := ⟨x,y⟩}
private def enter := mouse .enter
private def move := mouse .move
private def down := mouse (.down 1)
private def up := mouse (.up 1)

/-- The start and each input: the shape that is told, `none` if none is, and whether a frame came. -/
private def heard (p : P) (cfg : Cfg) (inputs : List RawEvent) :
    Option (List (Option PointerShape × Bool)) := do
  let steps (m : Headless.Machine Model Msg Empty lim) : Option (Option PointerShape × Bool) := do
    let told := m.steps.toList.filterMap (·.output.pointer)
    -- One input makes at most one report here, and the machine keeps it.
    guard (told.length ≤ 1 && told.all (· == m.pointer))
    return (told.head?,m.steps.any fun s => s.output.published || s.surface.isSome)
  let mut m ← (Headless.start p cfg).toOption
  let mut out := [← steps m]
  for e in inputs do
    m ← (Headless.send p m (.native e)).toOption
    out := (← steps m) :: out
  return out.reverse

private def told (p : P) (cfg : Cfg) (inputs : List RawEvent) : Option (List (Option PointerShape)) :=
  (heard p cfg inputs).map (·.map Prod.fst)

/-- The shape after the last input, whether or not it was told just then. -/
private def last (view : View Msg) (cfg : Cfg) (inputs : List RawEvent) : Option PointerShape := do
  let all ← told (page view) cfg inputs
  return (all.filterMap id).getLast?.getD .arrow

private def pane (w h : Len) : View Msg := View.Spacer ⟨w,h⟩ 0
private def row (content : ViewM Msg PUnit) : View Msg := HStack content (spacing := 0) (alignment := .top)
private def column (content : ViewM Msg PUnit) : View Msg :=
  VStack content (spacing := 0) (alignment := .leading)

/-- Two views side by side. Each change is told once, without a frame, and the arrow again outside. -/
private def moves (cfg : Cfg) : Bool :=
  let view := row do
    (pane 40 60).pointer .crosshair
    (pane 40 60).pointer .move
    pane 40 60
  heard (page view) cfg [enter 10 10,move 20 20,move 50 20,move 100 20,move 45 5,mouse .leave 0 0] ==
    some [(none,true),(some .crosshair,false),(none,false),(some .move,false),(some .arrow,false),
      (some .move,false),(some .arrow,false)]

/-- `pointerAt` gets the place in the view, and `none` leaves it to the views around it. -/
private def places (cfg : Cfg) : Bool :=
  let corner : Point → Option PointerShape := fun p =>
    if p.x < 5 && p.y < 5 then some .northWest
    else if p.x ≥ 35 then some .horizontal else none
  let view := (row do
    pane 40 60
    (pane 40 30).pointerAt corner
    pane 40 60).pointer .help
  let shape x y := last view cfg [enter x y]
  shape 41 1 == some .northWest && shape 44 4 == some .northWest && shape 46 4 == some .help &&
    shape 76 10 == some .horizontal && shape 76 40 == some .help && shape 10 10 == some .help

/-- All controls for text, for one line, secret, editable and read-only. Disabled they have the arrow. -/
private def fields (font : Face lim) (cfg : Cfg) : Bool := Id.run do
  let .ok buffer := TextBuffer.ofString lim "notes" | return false
  let .ok layout := EditorLayout.make {primary := font} buffer ⟨100,50⟩ 16 20 | return false
  let text : Binding String Msg := ⟨"text",.edit⟩
  let on (v : View Msg) := last (v.frame (width := some 120) (height := some 60)) cfg [enter 60 30]
  let off (v : View Msg) := on (v.disabled)
  let controls : List (View Msg) := [TextField "Name" text,SecureField "Secret" text,
    TextEditor.editable "Notes" layout .edit,TextEditor "Read" layout]
  return controls.all (fun v => on v == some .text && off v == some .arrow) &&
    on (Button "Go" Msg.tap) == some .arrow &&
    -- Another shape for a field is a modifier away.
    on ((TextField "Name" text).pointer .wait) == some .wait

/-- Hidden and disabled views never decide, also inside others, and a clip hides what it cuts off. -/
private def barriers (cfg : Cfg) : Bool :=
  let cross := (pane 120 60).pointer .crosshair
  let at_ (v : View Msg) := last v cfg [enter 60 30]
  let sheet := Sheet ⟨120,60⟩ cross "sheet" ⟨40,20⟩ ((pane 40 20).pointer .wait)
  at_ cross == some .crosshair && at_ cross.hidden == some .arrow && at_ cross.disabled == some .arrow &&
    at_ (column cross).disabled == some .arrow && at_ (column cross).hidden == some .arrow &&
    at_ (cross.opacity 0) == some .arrow &&
    -- Outside the sheet lies the view behind it, which is disabled.
    last sheet cfg [enter 5 5] == some .arrow && last sheet cfg [enter 60 30] == some .wait

/-- A view in front that takes input covers the shape behind it. One that takes none does not. -/
private def covers (cfg : Cfg) : Bool :=
  let back := (pane 120 60).pointer .crosshair
  let over (front : View Msg) := last (ZStack do back; front) cfg [enter 60 30]
  over (pane 40 40) == some .crosshair && over ((pane 40 40).onTap Msg.tap) == some .arrow &&
    over ((pane 40 40).onTap Msg.tap |>.disabled) == some .crosshair

/-- A view with a shape in front takes no click from the button behind it. -/
private def passive (cfg : Cfg) : Bool := Id.run do
  let taps (front : View Msg) : Option Nat := do
    let p := page (ZStack do (pane 120 60).onTap Msg.tap; front)
    let mut m ← (Headless.start p cfg).toOption
    for e in [enter 60 30,down 60 30,up 60 30] do m ← (Headless.send p m (.native e)).toOption
    return m.state.model.2
  return taps (pane 80 40) == some 1 && taps ((pane 80 40).pointer .crosshair) == some 1

/-- A held button keeps the shape of the pressed view, asked for places outside its frame and outside
the window too. On release the view under the pointer decides again. -/
private def grabs (cfg : Cfg) : Bool :=
  let side : Point → Option PointerShape := fun p => some (if p.x < 0 then .horizontal else .crosshair)
  let view := row do
    (pane 40 60).pointer .help
    ((pane 40 60).onTap Msg.tap).pointerAt side
    (pane 40 60).pointer .move
  told (page view) cfg [enter 50 20,down 50 20,move 100 20,move 10 20,move (-30) 90,up 10 20,move 100 20] ==
    some [none,some .crosshair,none,none,some .horizontal,none,some .help,some .move]

/-- The pressed view names nothing: the views around it decide, never the one under the pointer. -/
private def silentOwner (cfg : Cfg) : Bool :=
  let button := (pane 40 60).onTap Msg.tap
  let bare := row do button; (pane 80 60).pointer .move
  let inside := row do row button |>.pointer .help; (pane 80 60).pointer .move
  let drag := [enter 10 20,down 10 20,move 100 20,up 100 20]
  told (page bare) cfg drag == some [none,none,none,none,some .move] &&
    told (page inside) cfg drag == some [none,some .help,none,none,some .move]

/-- The pointer rests and the view changes under it: it moves away, names another shape, is disabled,
goes away and comes back. Only the function differs between the first pages. -/
private def rests (cfg : Cfg) : Bool :=
  let view : Nat → View Msg
    | 0 => (pane 120 60).pointerAt fun _ => some .crosshair
    | 1 => (pane 120 60).pointerAt fun _ => some .wait
    | 2 => (pane 120 60).pointerAt fun p => if p.x < 30 then some .wait else none
    | 3 => row do (pane 5 60); (pane 115 60).pointer .wait
    | 4 => row do (pane 60 60); (pane 60 60).pointer .wait
    | 5 => (pane 120 60).pointer .wait |>.disabled
    | 6 => (pane 120 60).pointer .wait
    | _ => pane 120 60
  told (pages view) cfg (enter 20 20 :: (List.range 7).map fun i => letter (.ofNat (i+1))) ==
    some [none,some .crosshair,some .wait,none,none,some .arrow,none,some .wait,some .arrow]

/-- While a button is held, the new function of the pressed view is asked, not the one it had. -/
private def held (cfg : Cfg) : Bool :=
  let view n := ((pane 120 60).onTap Msg.tap).pointerAt fun _ =>
    some (if n == 0 then .crosshair else .wait)
  told (pages view) cfg [enter 20 20,down 20 20,letter 1,move 30 20,up 30 20] ==
    some [none,some .crosshair,none,some .wait,none,none]

/-- Scrolling brings another view under a pointer that rests. -/
private def scrolls (cfg : Cfg) : Bool :=
  let below : Point → Option PointerShape := fun p => some (if p.y < 20 then .move else .vertical)
  let view := ScrollView (column do (pane 100 60).pointer .crosshair; (pane 100 60).pointerAt below)
  let bare := ScrollView (column do pane 100 60; pane 100 60)
  let wheel := RawEvent.scroll {position := ⟨20,50⟩,delta := ⟨0,18⟩}
  let inputs := [enter 20 50,wheel,wheel]
  told (page view) cfg inputs == some [none,some .crosshair,some .move,some .vertical] &&
    -- The frames are those of the scroll view and its bar, with and without shapes.
    (heard (page view) cfg inputs).map (·.map Prod.snd) ==
      (heard (page bare) cfg inputs).map (·.map Prod.snd)

/-- A program that names no shape is told nothing, whatever the pointer does. -/
private def plain (cfg : Cfg) : Bool :=
  let view := column do Button "One" Msg.tap; Button "Two" Msg.tap
  let inputs := [enter 10 10,move 60 10,down 60 10,move 60 50,up 60 50,letter 1,mouse .leave 0 0]
  told (page view) cfg inputs == some (List.replicate (inputs.length+1) none)

/-- A closed window tells nothing more and starts again with the arrow. -/
private def closes (cfg : Cfg) : Bool := Id.run do
  let p := page ((pane 120 60).pointer .crosshair)
  let .ok m := Headless.start p cfg | return false
  let .ok m := Headless.send p m (.native (enter 20 20)) | return false
  if m.pointer != .crosshair then return false
  let .ok m := Headless.send p m (.native (.window .closeRequested)) | return false
  return m.state.closed && m.pointer == .arrow && m.steps.all (·.output.pointer.isNone)

/-- The strip of a full-screen window covers the shapes below it. -/
private def strip (cfg : Cfg) : Bool := Id.run do
  let p : Program Model Msg Empty Unit := {page ((pane 120 60).pointer .crosshair) with
    scene := fun _ => {Window "Full" ((pane 120 60).pointer .crosshair) with options := {fullScreen := true}}}
  let shapes (y : Len) : Option PointerShape := do
    let r ← (Headless.Multi.replay p cfg [.native main (enter 60 y)]).toOption
    (r.pointer .main).toOption
  return shapes 5 == some .arrow && shapes 50 == some .crosshair

private def pair : P := {page (pane 1 1) with
  scene := fun _ => (Window "Board" ((pane 120 60).pointer .crosshair)).addWindow about "About"
    ((pane 120 60).pointer .help)}

/-- The output says which window, and a window that opens again starts with the arrow. -/
private def windows (cfg : Cfg) : Bool := Id.run do
  let again : WindowRoster.Owner := ⟨about,2⟩
  let reports (r : Headless.Multi.Round Model Msg Empty Unit lim) : List (WindowRoster.Owner × PointerShape) :=
    r.steps.toList.flatMap (·.output.pointers)
  let .ok r := Headless.Multi.start pair cfg | return false
  if !(reports r).isEmpty then return false
  let send := Headless.Multi.send pair
  let .ok a := send r (.native main (enter 20 20)) | return false
  let .ok b := send a (.native other (enter 20 20)) | return false
  let .ok c := send b (.native main (move 30 20)) | return false
  let .ok d := send c (.native main (mouse .leave 0 0)) | return false
  let .ok e := send d (.native other (.window .closeRequested)) | return false
  let .ok f := send e (.reopen about) | return false
  let some fresh := f.machine.state.roster.owner? about | return false
  let .ok g := send f (.native fresh (enter 20 20)) | return false
  return reports a == [(main,.crosshair)] && reports b == [(other,.help)] && reports c == [] &&
    reports d == [(main,.arrow)] && reports e == [] && reports f == [] && fresh != other &&
    (f.pointer about matches .ok .arrow) && reports g == [(fresh,.help)] &&
    a.steps.all (·.output.frames.isEmpty) && again != other

/-- The step for tests, and a replay that compares the shapes too. -/
private def scripted (fonts : LayoutFonts lim) : Bool :=
  let script : UITest (List PointerShape) := do
    let app ← launch (page (TextField "Name" ⟨"text",.edit⟩))
    let first ← app.pointer
    app.tap (.textField "Name")
    let over ← app.pointer
    app.event (mouse .leave 0 0)
    return [first,over,← app.pointer]
  match UITest.run {fonts,width := 120,height := 60} script with
  | .ok (shapes,report) => shapes == [.arrow,.text,.arrow] && (report.replay ()).isOk
  | .error _ => false

/-- Random views and inputs. After each input the told shape is that of the simple definition, asked
with the presented tree, and no report repeats the last one. Returns the number of reports. -/
private def random (cfg : Cfg) (seed : Nat) : Option Nat := do
  let all : Array PointerShape := #[.arrow,.pointer,.text,.crosshair,.move,.wait]
  let pick (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n-1)
  let mut g := mkStdGen seed
  let mut views : Array (View Msg) := #[]
  for _ in [:6] do
    let mut cells : Array (View Msg) := #[]
    for _ in [:4] do
      let (kind,g1) := pick g 5
      let (i,g2) := pick g1 all.size
      let (cut,g3) := pick g2 30
      g := g3
      let shape := all[i]?.getD .arrow
      let cell := pane 30 60
      cells := cells.push <| match kind with
        | 0 => cell
        | 1 => cell.pointer shape
        | 2 => cell.pointerAt fun p => if p.x < .ofPx cut then some shape else none
        | 3 => (cell.onTap Msg.tap).pointerAt fun p => if p.y < .ofPx cut then some shape else none
        | _ => (cell.pointer shape).disabled
    let (outer,g1) := pick g 2
    g := g1
    let content := row (cells.forM id)
    views := views.push (if outer == 0 then content else content.pointer .help)
  let p := pages fun n => views[n % views.size]?.getD (pane 120 60)
  let mut m ← (Headless.start p cfg).toOption
  let mut before := PointerShape.arrow
  let mut reports := 0
  let mut pressed := false
  m ← (Headless.send p m (.native (enter 1 1))).toOption
  for i in [:60] do
    for s in m.steps do
      if let some x := s.output.pointer then
        guard (x != before)
        before := x
        reports := reports + 1
    guard (m.pointer == before && Route.shape cfg.host.routing.accept m.state.host.route == before)
    let (x,g1) := pick g 120
    let (y,g2) := pick g1 60
    let (what,g3) := pick g2 6
    g := g3
    let e := if what == 0 then letter (.ofNat (i+1))
      else if what == 1 then (if pressed then up else down) (.ofPx x) (.ofPx y)
      else move (.ofPx x) (.ofPx y)
    if what == 1 then pressed := !pressed
    m ← (Headless.send p m (.native e)).toOption
  return reports

/-- Issue #31: the view under the mouse pointer chooses its shape. -/
def suite : Suite where
  name := "app.pointerShape"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "pointer shape font" false
    let cfg : Cfg := {
      context := {fonts := .single face,constraints := .tight ⟨Len.ofPx 120,Len.ofPx 60⟩}
      target := {w := 120,h := 60}}
    let mut bad := 0
    bad := bad + (← expect "each change is told once and draws no frame" (moves cfg))
    bad := bad + (← expect "a place is relative to the view, and none asks the view around it" (places cfg))
    bad := bad + (← expect "text controls have the text shape unless disabled" (fields face cfg))
    bad := bad + (← expect "hidden and disabled views and those under a sheet never decide" (barriers cfg))
    bad := bad + (← expect "a control in front covers the shape behind it" (covers cfg))
    bad := bad + (← expect "a view with a shape takes no click" (passive cfg))
    bad := bad + (← expect "the pressed view decides until the release" (grabs cfg))
    bad := bad + (← expect "a pressed view without a shape asks the views around it" (silentOwner cfg))
    bad := bad + (← expect "the shape follows a new view under a resting pointer" (rests cfg))
    bad := bad + (← expect "a held button asks the present function" (held cfg))
    bad := bad + (← expect "scrolling changes the shape" (scrolls cfg))
    bad := bad + (← expect "a program without shapes hears nothing" (plain cfg))
    bad := bad + (← expect "a closed window has the arrow" (closes cfg))
    bad := bad + (← expect "the full-screen bar has the arrow" (strip cfg))
    bad := bad + (← expect "each window has its own shape and a reopened one starts afresh" (windows cfg))
    bad := bad + (← expect "UITest reads the shape and replays it" (scripted (.single face)))
    for seed in [2331:2351] do
      let ok := match random cfg seed with
        | some reports => reports > 5
        | none => false
      bad := bad + (← expect s!"random views and inputs, seed {seed}" ok)
    return bad

end Tests.App.PointerShape

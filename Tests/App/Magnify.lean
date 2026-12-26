import LeanGtk.App.PdfShell
import LeanGtk.Event.Check
import LeanGtk.Test.Harness
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.Sheet
import Tests.Kit.Suite

/-! # The pinch gesture (Plan.md §4.6 H-1/H-3/H-4/H-5, §4.7 V-10; issue #45)

The checks name what `Spec/Correctness/Magnify.lean` states and run it through the whole runtime. The
window is 120 by 60 logical pixels, so the places in the checks can be read off the views. -/

namespace Tests.App.Magnify
open LeanGtk

private def lim : Limits := .default
private def about := WindowKey.named "about"
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def other : WindowRoster.Owner := ⟨about,1⟩

/-- Which view heard what: its tag, the phase, the place in the view and the change. -/
private abbrev Heard := Nat × MagnifyPhase × Point × Int

private inductive Msg where
  | next
  | tap
  | pinch (tag : Nat) (e : MagnifyEvent)
  | other

private structure Model where
  page : Nat := 0
  taps : Nat := 0
  heard : List Heard := []

private abbrev Cfg := Runtime.Config Msg lim
private abbrev P := Program Model Msg Empty Unit

/-- Every key shows the next view. -/
private def pages (view : Nat → View Msg) : P where
  init := ({},[])
  update msg m := (match msg with
    | .next => {m with page := m.page+1}
    | .tap => {m with taps := m.taps+1}
    | .pinch tag e => {m with heard := m.heard ++ [(tag,e.phase,e.position,e.change)]}
    | .other => m,[])
  scene m := Window "Pinch" (view m.page)
  subscriptions := fun _ => [.rawKeys fun e => if e.down then .next else .other]

private def page (view : View Msg) : P := pages fun _ => view

private def key : RawEvent := .key {physical := 1,logical := .character 'a',down := true}
private def keyUp : RawEvent := .key {physical := 1,logical := .character 'a',down := false}
private def mouse (action : PointerAction) (x y : Len) : RawEvent := .pointer {action,position := ⟨x,y⟩}
private def pinch (phase : MagnifyPhase) (x y : Len) (change : Int := 0) : RawEvent :=
  .magnify {phase,position := ⟨x,y⟩,change}
private def began (x y : Len) (change : Int := 0) := pinch .began x y change
private def changed (x y : Len) (change : Int := 0) := pinch .changed x y change
private def ended (x y : Len) (change : Int := 0) := pinch .ended x y change

private def final (p : P) (cfg : Cfg) (inputs : List RawEvent) : Option Model := do
  let mut m ← (Headless.start p cfg).toOption
  for e in inputs do m ← (Headless.send p m (.native e)).toOption
  return m.state.model

private def heard (p : P) (cfg : Cfg) (inputs : List RawEvent) : Option (List Heard) :=
  (final p cfg inputs).map (·.heard)

/-- Who heard which phase. -/
private def phases (p : P) (cfg : Cfg) (inputs : List RawEvent) : Option (List (Nat × MagnifyPhase)) :=
  (heard p cfg inputs).map (·.map fun (tag,phase,_,_) => (tag,phase))

private def pane (w h : Len) : View Msg := View.Spacer ⟨w,h⟩ 0
private def zoomable (tag : Nat) (w h : Len) : View Msg := (pane w h).onMagnify (.pinch tag)
private def row (content : ViewM Msg PUnit) : View Msg := HStack content (spacing := 0) (alignment := .top)

@[noinline] private def huge : Int := 2^80

/-- Numbers and places arrive as sent, relative to the view, also far outside it. A number beyond the
limits is cut to them. The view beside it hears nothing. -/
private def whole (cfg : Cfg) : Bool :=
  let view := row do zoomable 1 40 60; zoomable 2 80 60
  heard (page view) cfg [began 50 20 7,changed 60 30 (-100),changed (-20) 90 huge,changed 10 10 (-huge),
      ended 50 20 3,changed 50 20 5] ==
    some [(2,.began,⟨10,20⟩,7),(2,.changed,⟨20,30⟩,-100),(2,.changed,⟨-60,90⟩,65536),
      (2,.changed,⟨-30,10⟩,-32768),(2,.ended,⟨10,20⟩,3)]

/-- Missing, doubled and late phases, and everything that takes the input away. -/
private def repairs (cfg : Cfg) : Bool :=
  let told := phases (page (zoomable 1 120 60)) cfg
  let open' := [began 5 5,changed 6 6]
  let broken := some [(1,.began),(1,.changed),(1,MagnifyPhase.cancelled)]
  told [changed 5 5,ended 5 5,pinch .cancelled 5 5] == some [] &&
    told [began 5 5,began 6 6,ended 6 6,ended 6 6] ==
      some [(1,.began),(1,.cancelled),(1,.began),(1,.ended)] &&
    told (open' ++ [pinch .cancelled 5 5 9,changed 5 5]) == broken &&
    ([.focus false,.unmapped] : List WindowEvent).all fun e =>
      told (open' ++ [.window e,changed 7 7,ended 7 7]) == broken

/-- The view is told when its window closes, before the program ends. -/
private def closes (cfg : Cfg) : Bool :=
  ([.closed,.disconnected,.closeRequested] : List WindowEvent).all fun e =>
    phases (page (zoomable 1 120 60)) cfg [began 5 5,.window e] ==
      some [(1,.began),(1,.cancelled)]

/-- The innermost view with a handler gets it. A view that handles no pinch asks those around it, and
one in front that takes input covers those behind it. -/
private def targets (cfg : Cfg) : Bool :=
  let told (v : View Msg) (x : Len := 60) := phases (page v) cfg [began x 30,ended x 30]
  let by' (n : Nat) := some [(n,MagnifyPhase.began),(n,.ended)]
  let nested := (row do zoomable 1 40 60; (pane 40 60).onTap Msg.tap; pane 40 60).onMagnify (.pinch 2)
  let over (front : View Msg) := told (ZStack do zoomable 1 120 60; front)
  told nested 20 == by' 1 && told nested 60 == by' 2 && told nested 100 == by' 2 &&
    told (pane 120 60) == some [] &&
    over (pane 40 40) == by' 1 && over (zoomable 3 40 40) == by' 3 &&
    over ((pane 40 40).onTap Msg.tap) == some [] && over ((pane 40 40).onTap Msg.tap |>.disabled) == by' 1

/-- Hidden and disabled views and those behind a sheet or the bar of a full-screen window. -/
private def barriers (cfg : Cfg) : Bool := Id.run do
  let told (v : View Msg) (x y : Len) := phases (page v) cfg [began x y,ended x y]
  let z := zoomable 1 120 60
  let sheet := Sheet ⟨120,60⟩ z "sheet" ⟨40,20⟩ (zoomable 2 40 20)
  let full : P := {page z with scene := fun _ => {Window "Full" z with options := {fullScreen := true}}}
  let strip (y : Len) : Option Nat := do
    let r ← (Headless.Multi.replay full cfg [.native main (began 60 y),.native main (ended 60 y)]).toOption
    return r.machine.state.model.heard.length
  return told z 60 30 == some [(1,.began),(1,.ended)] &&
    [z.hidden,z.disabled,(row z).disabled,(row z).hidden,z.opacity 0].all (told · 60 30 == some []) &&
    told sheet 5 5 == some [] && told sheet 60 30 == some [(2,.began),(2,.ended)] &&
    strip 5 == some 0 && strip 50 == some 2

/-- A gesture that begins while a button is held goes to nobody, to its end. A press during a gesture
goes on as usual, and so does the gesture. -/
private def buttons (cfg : Cfg) : Bool := Id.run do
  let view := row do (pane 40 60).onTap Msg.tap; zoomable 1 80 60
  let some a := final (page view) cfg [mouse .enter 10 10,mouse (.down 1) 10 10,began 60 30,changed 60 30,
    mouse (.up 1) 10 10,changed 60 30,ended 60 30] | return false
  let some b := final (page view) cfg [mouse .enter 10 10,began 60 30,mouse (.down 1) 10 10,changed 60 30,
    mouse (.up 1) 10 10,ended 60 30] | return false
  return a.taps == 1 && a.heard.isEmpty && b.taps == 1 && b.heard.length == 3

/-- The view goes away, is disabled, hidden or loses its handler during the gesture: it is told once,
nobody gets the rest, and it does not start again when the view comes back. -/
private def lost (cfg : Cfg) : Bool :=
  let z := (zoomable 1 120 60).id 7
  let gone : List (View Msg) := [zoomable 2 120 60 |>.id 8,z.disabled,z.hidden,(pane 120 60).id 7,row z.disabled]
  gone.all fun v =>
    phases (pages fun n => if n == 1 then v else z) cfg
        [began 5 5,key,changed 6 6,keyUp,key,changed 7 7,ended 7 7,began 5 5,ended 5 5] ==
      some [(1,.began),(1,.cancelled),(1,.began),(1,.ended)]

/-- The view moves and gets another function but keeps its identity: the gesture stays with it, with
places relative to where it is now. -/
private def moved (cfg : Cfg) : Bool :=
  let view : Nat → View Msg
    | 0 => row do (zoomable 1 40 60).id 7; (zoomable 2 80 60).id 8
    | _ => row do (zoomable 2 80 60).id 8; (zoomable 3 40 60).id 7
  heard (pages view) cfg [began 10 10,key,changed 10 10,ended 90 10] ==
    some [(1,.began,⟨10,10⟩,0),(3,.changed,⟨-70,10⟩,0),(3,.ended,⟨10,10⟩,0)]

/-- Another scale breaks the gesture off. -/
private def rescaled (cfg : Cfg) : Bool := Id.run do
  let p := page (zoomable 1 120 60)
  let some two := Scale.ofRat? 2 | return false
  let run : Result (List Heard) := do
    let mut m ← Headless.start p cfg
    for e in ([.native (began 5 5),.scale two,.native (changed 5 5),.native (ended 5 5)] :
        List (HostInput Msg Unit)) do
      m ← Headless.send p m e
    return m.state.model.heard
  return (run.toOption.map fun hs => hs.map fun (_,phase,_,_) => phase) == some [.began,.cancelled]

/-- To handle a pinch takes no click from the view behind, and scrolling goes on around it. -/
private def passive (cfg : Cfg) : Bool := Id.run do
  let taps (front : View Msg) := (final (page (ZStack do (pane 120 60).onTap Msg.tap; front)) cfg
    [mouse .enter 60 30,mouse (.down 1) 60 30,mouse (.up 1) 60 30]).map (·.taps)
  let shown (v : View Msg) : Option (Array (Option ByteArray)) := do
    let p := page (ScrollView (VStack (spacing := 0) do v; (pane 100 60).background (.ofRgb 0 0 0)))
    let m ← (Headless.start p cfg).toOption
    let m ← (Headless.send p m (.native (.scroll {position := ⟨20,30⟩,delta := ⟨0,18⟩}))).toOption
    return m.steps.map (·.surface.map (·.bytes))
  return taps (pane 80 40) == some 1 && taps (zoomable 1 80 40) == some 1 &&
    (shown (pane 100 60)).isSome && shown (pane 100 60) == shown (zoomable 1 100 60)

/-- A program without a handler gets no message, no frame and no user action from a pinch. -/
private def plain (cfg : Cfg) : Bool := Id.run do
  let p := page (VStack (spacing := 0) do Button "One" Msg.tap; Button "Two" Msg.tap)
  let .ok start := Headless.start p cfg | return false
  let mut m := start
  for e in [began 20 20 500,changed 20 20 500,began 20 20,ended 20 20] do
    let .ok next := Headless.send p m (.native e) | return false
    if next.steps.any (fun s => s.output.published || s.surface.isSome || !s.output.processed.isEmpty ||
        !s.output.errors.isEmpty) then return false
    m := next
  return m.state.host.route.activation.issued == start.state.host.route.activation.issued &&
    m.state.model.taps == 0

private def pair : P := {page (pane 1 1) with
  scene := fun _ => (Window "Board" (zoomable 1 120 60)).addWindow about "About" (zoomable 2 120 60)}

/-- Each window has its own gesture. -/
private def windows (cfg : Cfg) : Bool := Id.run do
  let .ok r := Headless.Multi.replay pair cfg [.native main (began 5 5),.native other (changed 5 5),
    .native other (began 6 6),.native main (ended 5 5),.native other (.window (.focus false))] | return false
  return r.machine.state.model.heard.map (fun (tag,phase,_,_) => (tag,phase)) ==
    [(1,.began),(2,.began),(1,.ended),(2,.cancelled)]

/-- The steps for tests, and a replay of the recorded input. -/
private def scripted (fonts : LayoutFonts lim) : Bool := Id.run do
  let cfg : UITest.Config := {fonts,width := 120,height := 60}
  let view := (VStack (spacing := 0) do Button "Go" Msg.tap).onMagnify (.pinch 1)
  let script : UITest Nat := do
    let app ← launch (page view)
    app.magnify (.button "Go") [10,-20]
    app.beginMagnify (.button "Go") 5
    app.stepMagnify .changed 6
    app.stepMagnify .cancelled
    app.tap (.button "Go")
    return 0
  let .ok (_,report) := UITest.run cfg script | return false
  let fails (s : UITest Unit) := !(UITest.run cfg s).isOk
  return (report.replay ()).isOk &&
    fails (do let app ← launch (page (Button "Go" Msg.tap)); app.magnify (.button "Go") [1]) &&
    fails (do let app ← launch (page view); app.stepMagnify .changed 1)

/-- `Trace` keeps the events as values and compares every step. -/
private def traced (cfg : Cfg) : Bool := Id.run do
  let inputs : Array (HostInput Msg Unit) := #[.native (began 5 5 3),.native (changed 6 6 4),.native (ended 6 6)]
  let .ok (m,trace) := Headless.record (page (zoomable 1 120 60)) cfg inputs | return false
  let .ok again := trace.replay (page (zoomable 1 120 60)) cfg | return false
  return m.state.model.heard.length == 3 && again.state.model.heard == m.state.model.heard &&
    -- Another program for the same input is noticed.
    !(trace.replay (pages fun _ => row (zoomable 1 120 60) |>.background (.ofRgb 0 0 0)) cfg).isOk

-- The point of the page, at zoom 1, that is shown at `p` of the canvas.
private def under (l : TiledCanvas.Layout) (p : Point) : Rat × Rat :=
  ((l.offset.x + p.x).toRat / l.zoom,(l.offset.y + p.y).toRat / l.zoom)

/-- The document viewer keeps the point under the fingers within one step of the coordinates, stays
within its zoom limits and does nothing for no change. -/
private def viewer (fonts : LayoutFonts .default) : Bool := Id.run do
  let .ok p := PdfShell.program fonts | return false
  let send (m : PdfShell.Model) (phase : MagnifyPhase) (at' : Point) (change : Int) :=
    (PdfShell.update (.pinch {phase,position := at',change}) m).1
  let (m,_) := PdfShell.update (.zoom (.factor 4)) p.init.1
  let (start,_) := PdfShell.update (.pan ⟨600,700⟩) m
  let place : Point := ⟨200,150⟩
  let mut m := start
  for change in [3000,6553,-4000,20000,-9000,1,-1] do
    let before := m.canvas.layout
    m := send m .changed place change
    let after := m.canvas.layout
    if after.zoom == before.zoom then return false
    let (x,y) := under before place
    let (u,v) := under after place
    -- One unit is 1/64 pixel on the screen.
    if (u-x).abs * after.zoom > 1/64 || (v-y).abs * after.zoom > 1/64 then return false
  if m.error.isSome then return false
  let still := send m .ended place 0
  if still.canvas.layout.zoom != m.canvas.layout.zoom || still.canvas.layout.offset != m.canvas.layout.offset then
    return false
  let mut large := m
  let mut small := m
  for _ in [:12] do
    large := send large .changed place 65536
    small := send small .changed place (-32768)
  return large.canvas.layout.zoom == 32 && small.canvas.layout.zoom == 1/8 &&
    large.error.isNone && small.error.isNone

/-- The same through the window: only a pinch over the page zooms, not one over the thumbnails. -/
private def viewed (fonts : LayoutFonts .default) : Bool := Id.run do
  let size : Size := ⟨640,480⟩
  let .ok p := PdfShell.program fonts size | return false
  let zoom (x : Len) : Result (Rat × Rat) := do
    let mut m ← Headless.start p {context := {fonts,constraints := .tight size},target := {w := 640,h := 480}}
    let before := m.state.model.canvas.layout.zoom
    for e in [began x 200,changed x 200 32768,ended x 200] do m ← Headless.send p m (.native e)
    return (before,m.state.model.canvas.layout.zoom)
  let .ok (a,b) := zoom 400 | return false
  let .ok (c,d) := zoom 40 | return false
  -- The rounding that `Spec.magnify_bounded` allows.
  return (b - a * (3/2)).abs ≤ 1/2097152 && c == d

/-- Random views and inputs. The validator agrees with its checker after each input, and what the views
heard is a row of whole gestures, each for one view. Returns the number of gestures. -/
private def random (cfg : Cfg) (seed : Nat) : Option Nat := do
  let pick (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n-1)
  let mut g := mkStdGen seed
  let mut views : Array (View Msg) := #[]
  for _ in [:5] do
    let mut cells : Array (View Msg) := #[]
    for i in [:4] do
      let (kind,g1) := pick g 6
      g := g1
      let z := zoomable (i+1) 30 60
      cells := cells.push <| (match kind with
        | 0 => pane 30 60
        | 1 => (pane 30 60).onTap Msg.tap
        | 2 => z.disabled
        | _ => z).id i
    let (outer,g1) := pick g 2
    g := g1
    let content := row (cells.forM id)
    views := views.push (if outer == 0 then content else content.onMagnify (.pinch 9))
  let p := pages fun n => views[n % views.size]?.getD (pane 120 60)
  let mut m ← (Headless.start p cfg).toOption
  for _ in [:120] do
    let (x,g1) := pick g 140
    let (y,g2) := pick g1 70
    let (what,g3) := pick g2 20
    let (n,g4) := pick g3 200000
    g := g4
    let x := Len.ofPx x
    let y := Len.ofPx y
    let change := Int.ofNat n - 100000
    let e := match what with
      | 0 | 1 => key
      | 2 => keyUp
      | 3 => .window (.focus (n % 2 == 0))
      | 4 => mouse .enter x y
      | 5 => mouse (.down 1) x y
      | 6 | 7 => mouse (.up 1) x y
      | 8 | 9 | 10 | 11 => began x y change
      | 12 | 13 => ended x y change
      | 14 => pinch .cancelled x y change
      | _ => changed x y change
    let before := m.state.host.route.stream
    m ← (Headless.send p m (.native e)).toOption
    let events := m.steps.toList.flatMap (·.output.events)
    guard (Event.Check.validation lim before e events m.state.host.route.stream)
    guard (m.state.host.route.pinch.isNone || m.state.host.route.stream.pinch.isSome)
  m ← (Headless.send p m (.native (.window .unmapped))).toOption
  let mut current : Option Nat := none
  let mut gestures := 0
  for (tag,phase,_,change) in m.state.model.heard do
    guard (-32768 ≤ change && change ≤ 65536)
    match phase with
    | .began =>
      guard current.isNone
      current := some tag
      gestures := gestures + 1
    | .changed => guard (current == some tag)
    | .ended | .cancelled =>
      guard (current == some tag)
      current := none
  guard current.isNone
  return gestures

/-- Issue #45: a pinch reaches the view under it, whole. -/
def suite : Suite where
  name := "app.magnify"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "pinch font" false
    let fonts : LayoutFonts lim := .single face
    let cfg : Cfg := {
      context := {fonts,constraints := .tight ⟨Len.ofPx 120,Len.ofPx 60⟩}
      target := {w := 120,h := 60}}
    let mut bad := 0
    bad := bad + (← expect "a gesture arrives whole, relative to the view and within the limits" (whole cfg))
    bad := bad + (← expect "missing and doubled phases and lost input are repaired" (repairs cfg))
    bad := bad + (← expect "a closing window tells the view" (closes cfg))
    bad := bad + (← expect "the innermost view with a handler, unless covered" (targets cfg))
    bad := bad + (← expect "hidden, disabled and modal barriers and the full-screen bar" (barriers cfg))
    bad := bad + (← expect "a pinch and a held button" (buttons cfg))
    bad := bad + (← expect "a lost view is told once and nobody gets the rest" (lost cfg))
    bad := bad + (← expect "a moved view keeps the gesture" (moved cfg))
    bad := bad + (← expect "another scale breaks the gesture off" (rescaled cfg))
    bad := bad + (← expect "a handler takes no click and no scroll" (passive cfg))
    bad := bad + (← expect "a program without a handler hears and draws nothing" (plain cfg))
    bad := bad + (← expect "each window has its own gesture" (windows cfg))
    bad := bad + (← expect "UITest steps and their replay" (scripted fonts))
    bad := bad + (← expect "a trace records the gesture" (traced cfg))
    bad := bad + (← expect "the document viewer zooms about the pointer within its limits" (viewer fonts))
    bad := bad + (← expect "the document viewer zooms only over the page" (viewed fonts))
    for seed in [4501:4521] do
      let ok := match random cfg seed with
        | some gestures => gestures > 5
        | none => false
      bad := bad + (← expect s!"random views and inputs, seed {seed}" ok)
    return bad

end Tests.App.Magnify

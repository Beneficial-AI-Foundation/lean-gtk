import LeanGtk
import Tests.Kit.Suite
import Tests.Kit.Golden

/-!
# Public API examples (Plan.md §5.2–§5.9, §9)

These examples compile against the umbrella import. They exercise the pure window
description, typed message handlers, animations and static rendering. The
counter, drag and §5.9 scripts run on the display-free backend.
-/

namespace Tests.Api.PlanExamples

open LeanGtk

private def navy := Rgba.ofRgb 27 44 78
private def mint := Rgba.ofRgb 208 245 233
private def paper := Rgba.ofRgb 247 249 254

-- §5.2. Keep the snapshot colors and omit empty name tags.
private structure Counter where
  count : Nat := 0
  name : String := ""

private def counterView (s : Counter) : View (Update Counter) :=
  (VStack (spacing := 12) do
    Text s!"Hello, {s.name}" |>.font .title |>.foreground navy
    TextField "Your name" (bind% s.name)
    HStack do
      Button "−" (fun s => { s with count := s.count - 1 }) |>.disabled (s.count == 0)
      Text (toString s.count) |>.monospacedDigits
      Button "+" (fun s => { s with count := s.count + 1 })
    if s.count > 10 then
      Label "That is a lot" (symbol := .exclamationmarkTriangle) |>.transition .opacity
        |>.foreground .destructive
    for tag in s.name.splitOn " " do
      if !tag.isEmpty then Chip tag)
  |>.padding 20
  |>.animation .spring (value := s.count)

/-- The §5.9 script uses real pointer routing and text editing. -/
def counterTest : UITest Unit := do
  let app ← launch (App.simple (init := ({} : Counter)) counterView)
  app.tap (.button "+")
  app.type (.textField "Your name") "Ada"
  app.expect (.text "Hello, Ada")
  app.expectSnapshot "counter-ada"

#preview counterView { count := 3, name := "Ada" }

private def counterApp :=
  App.simple (title := "Counter") (init := ({} : Counter)) counterView

-- Compile the native §5.2 entry point without opening a window in the test suite.
private def main : IO UInt32 :=
  App.run (App.simple (title := "Counter") (init := ({} : Counter)) counterView)

-- §5.3. An edit is dispatched before rebuilding the view, as in a live window.
private def details : View (LocalMsg Empty) :=
  stateful% (false) fun expanded setState =>
    (VStack (spacing := 9) (alignment := .leading) do
      Text "Reading list" |>.font .headline
      Button (if expanded then "Hide notes" else "Show notes") (setState (!expanded))
      if expanded then
        Text "Two pages left" |>.foreground mint)
    |>.padding 15 |>.environment .colorScheme .dark

private def toggle : Result (Retained (LocalMsg Empty)) := do
  let closed ← LocalState.render .default none details Keyed.resolve
  let some button := closed.locate [0,0,1] | throw (.notFound "disclosure button")
  let some tap := button.handlers.onTap | throw (.notFound "toggle action")
  let (next, _) ← LocalState.dispatch closed tap
  let shown ← LocalState.render .default (some next) details Keyed.resolve
  if LocalState.read Bool shown != some true then throw (.invalidArgument "lost local state")
  return shown

-- §5.4. Measure each child once with loose constraints, then wrap complete boxes.
private structure Flow where
  spacing : Len := 8

private def flowFinish (self : Flow) (c : Constraints) (bs : Array Box) : Box := Id.run do
  let gap := max 0 self.spacing
  let mut x : Len := 0
  let mut y : Len := 0
  let mut w : Len := 0
  let mut row : Len := 0
  let mut out := #[]
  for b in bs do
    if x > 0 && !decide (c.maxW.admits (x + b.w)) then
      x := 0
      y := y + row + gap
      row := 0
    out := out.push (Placed.mk ⟨x,y⟩ b)
    row := max row b.h
    w := max w (x + b.w)
    x := x + b.w + gap
  return { size := ⟨w,y + row⟩, children := out }

private instance : Layout Flow where
  layout self children c := LayoutPlan.checked children c
    { proposals := children.map fun _ => c.loosen
      finish := flowFinish self c }

private instance : LawfulLayout Flow where
  size_within := fun _ xs c => (LayoutPlan.checked_sound xs c _).size_within
  children_inside := fun _ xs c => (LayoutPlan.checked_sound xs c _).children_inside
  each_child_once := fun _ xs c => (LayoutPlan.checked_sound xs c _).each_child_once

private structure Topic where
  id : Nat
  name : String
  color : Rgba

private def topics : View Empty :=
  let items : List Topic := [⟨0,"Typography",mint⟩,⟨1,"Grid",.ofRgb 221 229 255⟩,
    ⟨2,"Motion",.ofRgb 255 228 206⟩,⟨3,"Focus",.ofRgb 249 221 233⟩,⟨4,"Text",mint⟩]
  ForEach items (key := (·.id)) fun item =>
    Text item.name |>.font .caption |>.foreground (.ofRgb 10 109 106)
      |>.insets { top := 4, bottom := 4, leading := 9, trailing := 9 } |>.background item.color

-- §5.5. The child inherits color scheme and contrast overrides from its parent.
private def toolbar : View Nat :=
  (HStack (spacing := 10) do
    Text "Zoom" |>.font .headline
    Spacer (minimum := ⟨6,0⟩)
    Button "Fit" 0
    Button "100%" 1)
  |>.frame (minWidth := 180) (maxWidth := .infinity)
  |>.environment .colorScheme .dark
  |>.environment .contrast .increased

-- §5.6. A drag reports displacement from the press. Keep the last drop
-- as the starting point for the next gesture, even after rebuilding the view.
namespace Motion

private inductive Msg where
  | shuffle
  | dragged (delta : Point)
  | dropped (delta : Point)
  deriving BEq

private structure Model where
  anchor : Point := ⟨0,0⟩
  drag : Point := ⟨0,0⟩
  shuffled : Bool := false

private def view (s : Model) : View Msg :=
  let card : View Msg := (View.Spacer ⟨28,20⟩ 0).background navy
  let row : View Msg := Text "Shuffled"
  VStack (alignment := .leading) do
    Button "Shuffle" (withAnimation (.spring (response := 0.35) (damping := 0.8)) Msg.shuffle)
    card |>.offset s.drag |>.gesture (Drag.onChanged Msg.dragged |>.onEnded Msg.dropped)
    if s.shuffled then
      row |>.transition (.move (edge := .trailing) |>.combined .opacity)

private def program : Program Model Msg Empty Unit where
  init := ({},[])
  scene s := Window "Motion" (view s)
  update msg s := match msg with
    | .shuffle => ({shuffled := !s.shuffled},[])
    | .dragged delta => ({s with drag := s.anchor + delta},[])
    | .dropped delta =>
      let drag := s.anchor + delta
      ({s with anchor := drag,drag},[])

private abbrev Machine := Headless.Machine Model Msg Empty .default

private def pointer (m : Machine) (action : PointerAction) (position : Point) : Result Machine :=
  Headless.send program m (.native (.pointer {action,position}))

private def moved (m : Machine) (id : NodeId) (p : Point) : Bool := Id.run do
  let some root := m.state.host.route.root | return false
  let some hit := hitTest root p | return false
  let .ok front := m.surface | return false
  return hit.id == id && front.get p.x.toRat.floor p.y.toRat.floor == navy

private def script (fonts : LayoutFonts .default) : Result Bool := do
  let cfg : Runtime.Config Msg .default :=
    {context := {fonts,constraints := .tight ⟨160,100⟩},target := {w := 160,h := 100}}
  let initial ← Headless.start program cfg
  let some root := initial.state.host.route.root | return false
  let some button := root.locate [0] | return false
  let some card := root.locate [1] | return false
  let start := card.origin + (⟨5,5⟩ : Point)
  let mid := start + (⟨44,0⟩ : Point)
  let finish := start + (⟨56,2⟩ : Point)
  let enter ← pointer initial .enter start
  let down ← pointer enter (.down 1) start
  let drag ← pointer down .move mid
  let drop ← pointer drag (.up 1) finish
  let tap := button.origin + (⟨5,5⟩ : Point)
  let press ← pointer drop (.down 1) tap
  let shuffle ← pointer press (.up 1) tap
  let some entry := shuffle.state.transitions.incoming[0]? | return false
  let frame ← Headless.send program shuffle (.clock 50000000)
  let some animated := frame.state.host.route.root.bind (·.locate [1]) | return false
  return moved initial card.id start && drag.state.host.route.grab.isSome &&
    drag.state.model.drag == ⟨44,0⟩ && drag.state.model.anchor == ⟨0,0⟩ &&
    moved drag card.id mid && !moved drag card.id start &&
    drop.state.host.route.grab.isNone && drop.state.model.anchor == ⟨56,2⟩ &&
    moved drop card.id finish && shuffle.state.model.shuffled &&
    entry.motion.effect == Transition.combined (.move .trailing) .opacity &&
    card.origin.x < animated.origin.x && animated.origin.x < card.origin.x + 56

end Motion

-- §5.7–§5.8. Keep the host's requests outside the model.
namespace Viewer

private inductive Fx where
  | pickAndRead
  | render (page : Nat) (zoom : Rat)

private inductive Msg where
  | openClicked (act : UserActivation)
  | copyClicked (act : UserActivation)
  | tileReady (key : Nat) (image : Image)
  | zoomed (z : Rat)

private structure Model where
  selectionText : String := ""
  zoom : Rat := 1
  tiles : Array (Nat × Image) := #[]
  missing : List Nat := [1,2]

private def update : Msg → Model → Model × List (Cmd Msg Fx)
  | .openClicked _, m => (m, [.app .pickAndRead])
  | .copyClicked act, m => (m, [.clipboardWrite act m.selectionText])
  | .tileReady k img, m => ({m with tiles := m.tiles.push (k,img), missing := m.missing.erase k}, [])
  | .zoomed z, m => ({m with zoom := z}, m.missing.map fun page => .app (.render page z))

private def commands : Bool :=
  match update (.zoomed (3/2)) {} with
  | (model, [.app (.render 1 a), .app (.render 2 b)]) =>
    model.zoom == 3/2 && a == model.zoom && b == model.zoom
  | _ => false

end Viewer

namespace Emulator

private structure Session where
  time : Instant := 0
  pressed : Bool := false

private inductive Fx where
  | pcm (samples : ByteArray)

private inductive Msg where
  | frame (info : FrameInfo)
  | key (e : KeyEvent)

private def update : Msg → Session → Session × List (Cmd Msg Fx)
  | .frame info, s => ({ s with time := info.time }, [.app (.pcm ByteArray.empty)])
  | .key e, s => ({ s with pressed := e.down }, [])

private def view (s : Session) : View Msg :=
  Text s!"Frame time {s.time}" |>.monospacedDigits

private def program : Program Session Msg Fx Unit where
  init := ({}, [])
  update := update
  scene s := Window "NES" (view s)
  subscriptions _ := [.frames Msg.frame, .rawKeys Msg.key]

private def clock : Bool := Id.run do
  let [.frames frame, .rawKeys key] := program.subscriptions {} | return false
  let (s, [.app (.pcm _)]) := program.update (frame ⟨77,10⟩) program.init.1 | return false
  let (next, []) := program.update (key { physical := 1, logical := default, down := true }) s
    | return false
  return next.time == 77 && next.pressed && (program.scene next).title == "NES"

end Emulator

-- §5.9. Exercise the typed button and field handlers before taking the static snapshot.
private def counterAda : Result Counter := do
  let (s, _) := counterApp.init
  let root := build (counterApp.scene s).content.one
  let some plus := root.locate [0,2,2] | throw (.notFound "increment button")
  let some field := root.locate [0,1] | throw (.notFound "name field")
  let some click := plus.handlers.onTap | throw (.notFound "increment action")
  let some typeName := field.handlers.onChange | throw (.notFound "name edit")
  let (clicked, _) := counterApp.update click s
  let (typed, _) := counterApp.update (typeName "Ada") clicked
  if typed.count != 1 || typed.name != "Ada" then throw (.invalidArgument "counter update")
  return typed

private abbrev Fonts := LayoutFonts Limits.default

private def fonts : Result Fonts := do
  let regular ← Face.parse .default Driver.FontAsset.interRegular.bytes
  let bold ← Face.parse .default Driver.FontAsset.interSemiBold.bytes
  let mono ← Face.parse .default Driver.FontAsset.jetBrainsMono.bytes
  return { face := fun
             | .title | .headline => { primary := bold }
             | .monospaced => { primary := mono }
             | _ => { primary := regular }
           size := fun
             | .title => 23
             | .headline => 18
             | .caption => 13
             | _ => 14 }

-- The model crossing ten starts the same transition declared by the counter.
private def counterMotion (f : Fonts) : Result Bool := do
  let app := App.simple (init := ({count := 10} : Counter)) counterView
  let cfg : Runtime.Config (Update Counter) .default :=
    {context := {fonts := f,constraints := .tight ⟨320,240⟩},target := {w := 320,h := 240}}
  let initial ← Headless.start app cfg
  let some plus := initial.state.host.route.root.bind (·.locate [0,2,2]) | return false
  let position := plus.origin + (⟨5,5⟩ : Point)
  let mut m := initial
  for action in [PointerAction.enter,.down 1,.up 1] do
    m ← Headless.send app m (.native (.pointer {action,position}))
  let some warning := m.state.transitions.incoming[0]? | return false
  return m.state.model.count == 11 && warning.motion.effect == .opacity

private def snapshot {μ : Type} (f : Fonts) (tree : Retained μ) (bg : Rgba)
    (flow : Bool := false) : Result ByteArray := do
  let m ← tree.toLayout f
  let arranged := if flow then
      { m with node := .ofLayout ({} : Flow) (m.children.toList.map (·.node)) }
    else m
  let c := if flow then Constraints.loose ⟨170,140⟩ else Constraints.unbounded
  let placed ← arranged.place c ⟨8,8⟩
  if placed.root.box.overflow || !placed.pass.diagnostics.isEmpty then
    throw (.invalidArgument "example overflow")
  let painted ← placed.root.paint
  let w := (placed.root.box.w.toRat.ceil).toNat + 16
  let h := (placed.root.box.h.toRat.ceil).toNat + 16
  let dst ← Image.generate .default w h fun _ _ => bg
  Png.encode (painted.render (.ofRect dst.bounds) dst)

private def compare (name : String) (bytes : Result ByteArray) : IO Nat := do
  match bytes with
  | .ok png => Kit.golden ("api" / s!"{name}.png") png
  | .error e => expect s!"{name} render failed: {e}" false

/-- Executable Plan.md examples and static frames through the real layout and paint pipeline. -/
def suite : Suite where
  name := "api.planExamples"
  run := do
    let .ok f := fonts | return ← expect "parse embedded fonts" false
    let .ok ada := counterAda | return ← expect "dispatch counter edits" false
    let dark := Rgba.ofRgb 18 26 41
    let cfg : UITest.Config := {fonts := f,width := 320,height := 240,background := paper,record := true}
    let .ok (_,report) := UITest.run cfg counterTest | return ← expect "§5.9 counter script" false
    let mut n ← expect "§5.9 counter replay" ((report.replay ()).isOk &&
      report.snapshots.map Prod.fst == #["counter-ada"])
    n := n + (← expect "§5.2 counter warning enters on increment" ((counterMotion f).toOption == some true))
    n := n + (← expect "§5.6 drag, drop and spring shuffle" ((Motion.script f).toOption == some true))
    n := n + (← expect "document viewer effects" Viewer.commands)
    n := n + (← expect "frame and key subscriptions" Emulator.clock)
    n := n + (← compare "counter-ada" (snapshot f (build (counterView ada).one) paper))
    n := n + (← compare "counter-warning" (snapshot f
      (build (counterView { count := 11, name := "Ada" }).one) paper))
    n := n + (← compare "local-state" (do snapshot f (← toggle) dark))
    n := n + (← compare "flow" (snapshot f (build topics.one) paper true))
    n := n + (← compare "toolbar" (snapshot f (build toolbar.one) dark))
    return n

end Tests.Api.PlanExamples

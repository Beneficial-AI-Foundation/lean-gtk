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
  | render (job : TiledCanvas.Job)
  | save (grant : Grant)

private inductive Msg where
  | openClicked (act : UserActivation)
  | copyClicked (act : UserActivation)
  | saveAs (grant : Grant)
  | tileReady (job : TiledCanvas.Job) (image : Image)
  | zoomed (z : Rat)
  | pan (delta : Point)
  | menu

private abbrev Page := TiledCanvas.State .default (4 * 512 * 512 * 2)

private structure Model where
  page : Page
  selectionText : String := "Lean"
  selection : List Rect := [⟨4,4,44,20⟩]
  menuOpen : Bool := false
  error : Option Error := none

-- Keep request identity, generation and density together on the host round trip.
private def schedule (m : Model) (result : Result (Page × List TiledCanvas.Job)) :
    Model × List (Cmd Msg Fx) :=
  match result with
  | .error e => ({m with error := some e}, [])
  | .ok (page,jobs) => ({m with page, error := none}, jobs.map fun j => .app (.render j))

private def update : Msg → Model → Model × List (Cmd Msg Fx)
  | .openClicked _, m => (m, [.app .pickAndRead])
  | .copyClicked act, m => (m, [.clipboardWrite act m.selectionText])
  | .saveAs grant, m => (m, [.app (.save grant)])
  | .tileReady j img, m => schedule m (m.page.receive j img)
  | .zoomed z, m => schedule {m with menuOpen := false}
      (m.page.update (m.page.layout.zoomAt z ⟨0,0⟩))
  | .pan delta, m => schedule m (m.page.update (m.page.layout.pan delta))
  | .menu, m => ({m with menuOpen := !m.menuOpen}, [])

private def pages (m : Model) : View Msg :=
  let marks := ContentOverlay m.page [.bands m.selection mint]
  let canvas := (TiledCanvas m.page Msg.pan).overlay marks |>.onTap Msg.menu
  let menu := ContextMenu "page" "Page zoom" ⟨4,4,44,20⟩ ⟨140,72⟩
    [{key := "actual", title := "100%", message := Msg.zoomed 1},
     {key := "large", title := "150%", message := Msg.zoomed (3/2)}]
  Layer.stack m.page.layout.viewport canvas (if m.menuOpen then #[menu] else #[])

private def commands : Bool := Id.run do
  let .ok (page,[initial]) := TiledCanvas.start .default (4 * 512 * 512 * 2)
    {page := 1, content := ⟨400,64⟩, viewport := ⟨640,100⟩} | return false
  let (opened,[]) := update .menu {page} | return false
  if !opened.menuOpen || !(pages opened).checked.isOk then return false
  let (zoomed,[.app (.render a),.app (.render b)]) := update (.zoomed (3/2)) opened
    | return false
  let (stale,[]) := update (.tileReady initial (Image.ofFn 400 64 fun _ _ => navy)) zoomed
    | return false
  if !stale.page.cache.entries.isEmpty then return false
  let image := Image.ofFn b.request.width b.request.height fun _ _ => paper
  let (done,[]) := update (.tileReady b image) stale | return false
  let some tile := done.page.cache.lookup b.request.key | return false
  let grant : Grant := ⟨"out.pdf",{id := 7, mode := .saveFile, title := "Save"}⟩
  let (_,[.app (.save g)]) := update (.saveAs grant) done | return false
  return done.error.isNone && !done.menuOpen && a.density == 3/2 && b.density == a.density &&
    a.request.key == ⟨1,0,0⟩ && b.request.key == ⟨1,1,0⟩ && tile.w == 88 &&
    tile.get 0 0 == paper && g == grant && (pages done).checked.isOk

end Viewer

/-! ## The emulator of §5.8 with the sound of §5.10

`docs/migration/nes-lean.md` prints the part between the two marks. Keep them the same. -/

namespace Emulator

private structure Session where
  time : Instant := 0
  pressed : Bool := false
  frame : ByteArray
  sound : Audio.Status := {}

-- A tiny stand-in core changes its first palette index and emits one 16-bit sample.
private def Session.runUntil (s : Session) (time : Instant) : Session × ByteArray :=
  let value : UInt8 := if s.pressed then 1 else 0
  let pixels := s.frame
  let frame := if h : 0 < pixels.size then pixels.set 0 value h else pixels
  ({s with time,frame}, ByteArray.mk #[value,0])

private def Session.setPad (s : Session) (e : KeyEvent) : Session :=
  if e.physical == 1 then {s with pressed := e.down} else s

private def nesPalette := #[navy,mint]

-- migration example: begin
private inductive Fx where
  | audio (r : Audio.Request)

private inductive Msg where
  | frame (info : FrameInfo)
  | key (e : KeyEvent)
  | sound (status : Audio.Status)
  | window (e : WindowEvent)
  | activate

/-- The one stream of the emulator: signed 16-bit mono, 44 100 Hz. More than 250 ms in the
queue is dropped at once, as the SDL player did. -/
private def apu : Audio.Player Fx where
  effect := .audio
  spec := {rate := 44100, channels := .mono, format := .s16le}
  cfg := {maxQueue := 250000000, overflow := .flush}

private def update : Msg → Session → Session × List (Cmd Msg Fx)
  | .frame info, s =>
    let (s,pcm) := s.runUntil info.time
    (s, [apu.write pcm])
  | .key e, s => (s.setPad e, [])
  | .sound status, s => ({s with sound := status}, [])
  | .window .closeRequested, s => (s, [apu.stop (drain := false), .quit])
  | .window _, s | .activate, s => (s, [])

private def view (s : Session) : View Msg :=
  -- A tap action makes this custom view eligible for the default focus policy.
  PixelView (.indexed s.frame nesPalette 256 240) (scaling := .letterboxNearest)
    |>.onTap Msg.activate

private def program : Program Session Msg Fx Audio.Status where
  init := ({frame := Buf.build (256*240) fun _ => 0}, [apu.start])
  update := update
  scene s := Window "NES" (view s)
  subscriptions _ := [.frames Msg.frame, .rawKeys Msg.key, .windowEvents Msg.window]
  onEffect := Audio.reply Msg.sound

private def main : IO UInt32 :=
  Driver.Audio.withSession {applicationName := "nes-lean", log := IO.eprintln} fun sound => do
    return (← Driver.run program {applicationName := "nes-lean"}
      (effect := fun | .audio r => sound.handle r)).code
-- migration example: end

/-- An app with effects of its own beside the sound: `Audio.route` splits them. -/
private inductive Mixed where
  | audio (r : Audio.Request)
  | save (slot : Nat)

private def split (sound : Audio.Request → Id (Option Audio.Status))
    (effect : Mixed) : Option (Audio.Status ⊕ Nat) :=
  Id.run <| Audio.route (fun | .audio r => some r | .save _ => none) .inl sound
    (fun | .save slot => some (.inr slot) | .audio _ => none) effect

private def clock : Bool := Id.run do
  let (initial,[.app (.audio (.start 0 spec cfg))]) := program.init | return false
  let [.frames frame, .rawKeys key, .windowEvents window] := program.subscriptions initial
    | return false
  let press : KeyEvent := {physical := 1, logical := default, down := true}
  let (held,[]) := program.update (key press) initial | return false
  let (s,[.app (.audio (.write 0 pcm))]) := program.update (frame ⟨77,10⟩) held | return false
  let scene := program.scene s
  let node := build scene.content.one
  let some image := node.props.image | return false
  let (released,[]) := program.update (key {press with down := false}) s | return false
  let (_,[.app (.audio (.stop 0 false)),.quit]) := program.update (window .closeRequested) s
    | return false
  return s.time == 77 && !released.pressed && scene.title == "NES" &&
    Focus.defaultFocusable node && pcm == ByteArray.mk #[1,0] &&
    image.w == 256 && image.h == 240 && image.get 0 0 == mint && image.get 1 0 == navy &&
    spec.rate == 44100 && spec.WholeFrames pcm.size && cfg == {}

/-- What the program asks for is heard, and the answers of the session reach the model. -/
private def heard : Bool := Id.run do
  let request : Fx → Option Audio.Request := fun | .audio r => some r
  let (s,first) := program.init
  let press : KeyEvent := {physical := 1, logical := default, down := true}
  let (s,_) := program.update (.key press) s
  let (s,next) := program.update (.frame ⟨1,1⟩) s
  let (s,last) := program.update (.frame ⟨2,1⟩) s
  let asks := (Audio.requests request (first ++ next ++ last)).map ((0,·))
  let .ok o := Test.Audio.run asks | return false
  let .ok p := o.pcm 0 | return false
  let some msg := program.onEffect 0 {state := .failed "no server"} | return false
  let (s,[]) := program.update msg s | return false
  let status : Audio.Status := {accepted := 1}
  return p.bytes.extract 0 4 == ByteArray.mk #[1,0,1,0] &&
    s.sound.failure? == some "no server" && (o.status 0).failure?.isNone &&
    split (fun _ => some status) (.audio (.query 0)) == some (.inl status) &&
    split Audio.silent (.audio (.query 0)) == none &&
    split Audio.silent (.save 3) == some (.inr 3)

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
    n := n + (← expect "§5.8 viewer tiles, overlay, page menu and grant" Viewer.commands)
    n := n + (← expect "§5.8 indexed frame, focus, keys and PCM effect" Emulator.clock)
    n := n + (← expect "§5.10 sound requests, answers and split effects" Emulator.heard)
    n := n + (← compare "counter-ada" (snapshot f (build (counterView ada).one) paper))
    n := n + (← compare "counter-warning" (snapshot f
      (build (counterView { count := 11, name := "Ada" }).one) paper))
    n := n + (← compare "local-state" (do snapshot f (← toggle) dark))
    n := n + (← compare "flow" (snapshot f (build topics.one) paper true))
    n := n + (← compare "toolbar" (snapshot f (build toolbar.one) dark))
    return n

end Tests.Api.PlanExamples

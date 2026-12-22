import LeanGtk
import Tests.Kit.Suite
import Tests.Kit.Golden

/-!
# Public API examples (Plan.md §5.2–§5.9, §9)

These examples compile against the umbrella import. They exercise the pure window
description, message handlers and static rendering. Animated transitions, system
symbols and tiled and indexed canvases have their own later
milestones. The §5.9 script runs on the display-free backend.
-/

namespace Tests.Api.PlanExamples

open LeanGtk

private def navy := Rgba.ofRgb 27 44 78
private def aqua := Rgba.ofRgb 10 109 106
private def mint := Rgba.ofRgb 208 245 233
private def paper := Rgba.ofRgb 247 249 254

-- §5.2. A chip is an ordinary view function. Until symbols and transitions arrive,
-- the conditional warning uses a static label.
private def Chip {μ : Type} (tag : String) : View μ :=
  Text tag |>.font .caption |>.foreground aqua
    |>.insets { top := 4, bottom := 4, leading := 9, trailing := 9 } |>.background mint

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
      Text "That is a lot" |>.foreground (.ofRgb 157 56 20)
    for tag in s.name.splitOn " " do
      if !tag.isEmpty then Chip tag)
  |>.padding 20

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
    Chip item.name |>.background item.color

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

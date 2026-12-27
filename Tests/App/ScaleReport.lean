import LeanGtk.Test.Harness
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # The program is told the scale of its windows (Plan.md §5.7, §4.6 H-2, §4.7 V-5/V-10; issue #44)

The checks name what `Spec/Correctness/ScaleReport.lean` states and run it on both runtimes. The
page of the PDF sample is measured in `Tests/Apps/PdfShell.lean`. -/

namespace Tests.App.ScaleReport
open LeanGtk

private def lim : Limits := .default
private def about := WindowKey.named "about"
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def other : WindowRoster.Owner := ⟨about,1⟩
private def two : Scale := ⟨2,by decide⟩
private def half : Scale := (Scale.ofRat? (3/2)).getD .one

private inductive Msg where
  | scale (window : String) (value : Rat)
  | full (window : String) (on : Bool)
  | size (value : Size)
  | shown
  | key
  | other
  deriving DecidableEq

private abbrev Subs := List (LeanGtk.Sub Msg)
private abbrev Cfg := Runtime.Config Msg lim
private abbrev P := Program (List Msg) Msg Empty Unit

private def told (name : String) : LeanGtk.Sub Msg := .scale fun s => .scale name s.factor
private def full (name : String) : LeanGtk.Sub Msg := .fullScreen (.full name)
private def sizes : LeanGtk.Sub Msg := .windowEvents fun | .resized s => .size s | _ => .other
private def keys : LeanGtk.Sub Msg := .rawKeys fun _ => .key

/-- A program that keeps every message. The list may depend on what it has heard. -/
private def log (subs : List Msg → Subs) : P where
  init := ([],[])
  update m ms := (ms ++ [m],[])
  scene ms := Window "Scale" (.emit {
    kind := .custom "log",props := {text := toString ms.length},handlers := {onAppear := some .shown}})
  subscriptions := subs

private def pair (subs : List Msg → Subs) : P := {log subs with
  scene := fun _ => (Window "Board" (Text "board")).addWindow about "About" (Text "about")}

private def letter : RawEvent := .key {physical := 38,logical := .character 'a',down := true}

private def heard (p : P) (cfg : Cfg) (inputs : List (HostInput Msg Unit)) : Option (List Msg) := do
  let mut m ← (Headless.start p cfg).toOption
  for e in inputs do m ← (Headless.send p m e).toOption
  return m.state.model

private def many (p : P) (cfg : Cfg) (inputs : List (Windows.Input Msg Unit)) : Option (List Msg) := do
  let r ← (Headless.Multi.replay p cfg inputs).toOption
  return r.machine.state.model

/-- Once at the start, before the other messages of that view, and once for each change. -/
private def changes (cfg : Cfg) : Bool :=
  let p := log fun _ => [told "w"]
  let at_ (s : Scale) : Cfg := {cfg with context.scale := s}
  heard p cfg [] == some [.scale "w" 1,.shown] &&
  heard p (at_ two) [] == some [.scale "w" 2,.shown] &&
  heard p (at_ half) [.native letter,.native (.window .expose),.clock 5,.pump] ==
    some [.scale "w" (3/2),.shown] &&
  heard p cfg [.scale two,.scale two,.native (.window .expose),.scale .one] ==
    some [.scale "w" 1,.shown,.scale "w" 2,.scale "w" 1] &&
  heard (log fun _ => []) cfg [.scale two] == some [.shown] &&
  heard (log fun _ => [told "a",keys,told "b"]) cfg [] == some [.scale "a" 1,.scale "b" 1,.shown]

/-- The answer to a scale is a new view with the same scale. Nothing more follows. -/
private def settles (cfg : Cfg) : Bool := Id.run do
  let p := log fun _ => [told "w"]
  let .ok m := Headless.start p cfg | return false
  let .ok m := Headless.send p m (.scale two) | return false
  let .ok still := Headless.send p m .pump | return false
  return (m.steps.map (·.output.published)) == #[true,true] &&
    m.steps[0]?.any (·.output.processed.isEmpty) &&
    m.steps[1]?.any (·.output.processed == [.scale "w" 2]) &&
    !still.steps.any (·.output.published)

/-- A view that could not be made tells nothing, and the old scale is still the known one. -/
private def failed (cfg : Cfg) : Bool := Id.run do
  let p := log fun _ => [told "w"]
  let .ok m := Headless.start p cfg | return false
  let broken := {m with state.cfg.target.w := lim.side+1}
  let .ok bad := Headless.send p broken (.scale two) | return false
  if bad.steps.any (·.output.published) || bad.steps.all (·.output.errors.isEmpty) then return false
  if bad.state.model != [.scale "w" 1,.shown] || bad.state.reported != some .one then return false
  let mended := {bad with state.cfg.target.w := m.state.cfg.target.w}
  let .ok same := Headless.send p mended (.native (.window .expose)) | return false
  let .ok next := Headless.send p same (.scale two) | return false
  return same.state.model == bad.state.model && next.state.model == [.scale "w" 1,.shown,.scale "w" 2]

/-- One input with a new size and a new scale, staged as the drivers of macOS, Windows and Wayland
do it. The size comes first, the view then has both, and the scale follows it. -/
private def together (cfg : Cfg) : Bool := Id.run do
  let p := log fun _ => [told "w",sizes]
  let .ok m := Headless.start p cfg | return false
  let size : Size := ⟨60,30⟩
  let context := {m.state.cfg.context with scale := two}
  let staged := {m with state := {m.state with cfg.context := context,beforeScale := some context}}
  let .ok next := Headless.send p staged (.native (.window (.resized size))) | return false
  let some view := next.steps[0]? | return false
  return view.output.processed == [.size size] && view.surface.map (fun b => (b.w,b.h)) == some (120,60) &&
    next.state.model == [.scale "w" 1,.shown,.size size,.scale "w" 2] &&
    -- At the start the scale is there before any size.
    heard p cfg [.native (.window (.resized size))] == some [.scale "w" 1,.shown,.size size]

/-- A program that starts to listen later is told the present scale, also if it listened before. -/
private def later (cfg : Cfg) : Bool :=
  let p := log fun ms => if ms.count .key % 2 == 1 then [told "w",keys] else [keys]
  heard p cfg [.scale two,.native letter,.native letter,.scale half,.native letter] ==
    some [.shown,.key,.scale "w" 2,.key,.key,.scale "w" (3/2)]

/-- Each window tells its own scale to its own subscription. -/
private def windows (cfg : Cfg) : Bool :=
  let both := pair fun _ => [.inWindow .main (told "board"),.inWindow about (told "about")]
  let one := pair fun _ => [.inWindow about (told "about")]
  let start : List Msg := [.scale "board" 1,.scale "about" 1]
  many both cfg [] == some start &&
  many both cfg [.scale other two] == some (start ++ [.scale "about" 2]) &&
  many both cfg [.scale main half,.scale other two] ==
    some (start ++ [.scale "board" (3/2),.scale "about" 2]) &&
  many one cfg [.scale main two,.scale other half] == some [.scale "about" 1,.scale "about" (3/2)] &&
  many (pair fun _ => [told "?"]) cfg [] == some [.scale "?" 1,.scale "?" 1] &&
  heard one cfg [.scale two] == some [] &&
  heard both cfg [.scale two] == some [.scale "board" 1,.scale "board" 2]

/-- A window that opens again starts afresh, and a wrapper that changes its key tells the scale of the
window that it names now. -/
private def moves (cfg : Cfg) : Bool := Id.run do
  let p := pair fun _ => [.inWindow about (told "about")]
  let closed := many p cfg [.native other (.window .closeRequested),.reopen about]
  let q := pair fun ms => [.inWindow (if ms.count .key % 2 == 0 then .main else about) (told "it"),keys]
  let moved := many q cfg [.scale other two,.native main letter,.native main letter]
  return closed == some [.scale "about" 1,.scale "about" 1] &&
    moved == some [.scale "it" 1,.key,.scale "it" 2,.key,.scale "it" 1]

/-- Every observer of the window is told, in order, and it is no action of the user. -/
private def fullScreen (cfg : Cfg) : Bool := Id.run do
  let p := log fun _ => [full "a",.inWindow about (full "about"),.inWindow .main (full "b")]
  let .ok m := Headless.start p cfg | return false
  let .ok on := Headless.fullScreen p m true | return false
  let .ok off := Headless.fullScreen p on false | return false
  let q := pair fun _ => [.inWindow about (full "about"),full "any"]
  let .ok r := Headless.Multi.start q cfg | return false
  let .ok r := Headless.Multi.fullScreen q r about true | return false
  let .ok r := Headless.Multi.fullScreen q r .main false | return false
  return on.state.model == [.shown,.full "a" true,.full "b" true] &&
    off.state.model == on.state.model ++ [.full "a" false,.full "b" false] &&
    on.state.host.route.activation.issued == m.state.host.route.activation.issued &&
    r.machine.state.model == [.full "about" true,.full "any" true,.full "any" false] &&
    (Headless.Multi.fullScreen q r (.named "gone") true matches .error _)

/-- The steps for tests, with the program's answer on the screen and a replay. -/
private def scripted (fonts : LayoutFonts lim) : Bool :=
  let p : Program String Msg Empty Unit := {
    init := ("",[])
    update := fun m s => (match m with
      | .scale _ v => s ++ s!"{v} "
      | .full _ on => s ++ s!"{on} "
      | _ => s,[])
    scene := fun s => Window "Steps" (Text s)
    subscriptions := fun _ => [told "w",full "w"] }
  let script : UITest Unit := do
    let app ← launch p
    app.expect (.text "1 ")
    app.scale two
    app.expect (.text "1 2 ")
    app.scale two
    app.fullScreen true
    app.scale half
    app.fullScreen false
    app.expect (.text "1 2 true 3/2 false ")
  match UITest.run {fonts,width := 600,height := 60} script with
  | .ok (_,report) => (report.replay ()).isOk
  | .error _ => false

/-- Issue #44: the scale of a window, and the subscription for full screen. -/
def suite : Suite where
  name := "app.scaleReport"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "scale report font" false
    let cfg : Cfg := {
      context := {fonts := .single face,constraints := .tight ⟨Len.ofPx 120,Len.ofPx 60⟩}
      target := {w := 120,h := 60}}
    let a ← expect "the first view tells the scale, and then every change" (changes cfg)
    let b ← expect "the answer to a scale does not tell it again" (settles cfg)
    let c ← expect "a view that was not shown tells nothing" (failed cfg)
    let d ← expect "a size of the same input comes before the scale" (together cfg)
    let e ← expect "a later subscription is told the present scale" (later cfg)
    let f ← expect "each window tells its own scale" (windows cfg)
    let g ← expect "a reopened window and a moved wrapper are told again" (moves cfg)
    let h ← expect "full screen reaches the subscriptions of its window" (fullScreen cfg)
    let i ← expect "UITest changes the scale and full screen, and replays both" (scripted (.single face))
    return a+b+c+d+e+f+g+h+i

end Tests.App.ScaleReport

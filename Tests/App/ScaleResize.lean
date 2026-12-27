import LeanGtk.Test.Harness
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # A change of the scale alone tells the new logical size (Plan.md §5.7, §4.6 H-2, §4.7 V-5/V-10; issue #44)

The checks run what `Spec/Correctness/ScaleResize.lean` states on both runtimes. The X11 path on wire
sequences is in `Tests/X11/Multi.lean`, and the page of the PDF sample in `Tests/Apps/PdfShell.lean`. -/

namespace Tests.App.ScaleResize
open LeanGtk

private def lim : Limits := .default
private def about := WindowKey.named "about"
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def other : WindowRoster.Owner := ⟨about,1⟩
private def two : Scale := ⟨2,by decide⟩
private def three : Scale := ⟨3,by decide⟩

private inductive Msg where
  | scale (window : String) (value : Rat)
  | size (window : String) (value : Size)
  | other
  deriving DecidableEq

private abbrev Subs := List (LeanGtk.Sub Msg)
private abbrev P := Program (List Msg) Msg Empty Unit

private def told (name : String) : LeanGtk.Sub Msg := .scale fun s => .scale name s.factor
private def sizes (name : String) : LeanGtk.Sub Msg :=
  .windowEvents fun | .resized s => .size name s | _ => .other

/-- A program that keeps every message. -/
private def log (subs : Subs) : P where
  init := ([],[])
  update m ms := (ms ++ [m],[])
  scene ms := Window "Resize" (Text (toString ms.length))
  subscriptions := fun _ => subs

private def pair (subs : Subs) : P := {log subs with
  scene := fun _ => (Window "Board" (Text "board")).addWindow about "About" (Text "about")}

private def heard {l : Limits} (p : P) (cfg : Runtime.Config Msg l) (inputs : List (HostInput Msg Unit)) :
    Option (List Msg) := do
  let mut m ← (Headless.start p cfg).toOption
  for e in inputs do m ← (Headless.send p m e).toOption
  return m.state.model

private def many (p : P) (cfg : Runtime.Config Msg lim) (inputs : List (Windows.Input Msg Unit)) :
    Option (List Msg) := do
  let r ← (Headless.Multi.replay p cfg inputs).toOption
  return r.machine.state.model

/-- Once for each new size, before the scale, and with the size of the view that follows. -/
private def alone (cfg : Runtime.Config Msg lim) : Bool := Id.run do
  let p := log [told "w",sizes "w"]
  let .ok m := Headless.start p cfg | return false
  let .ok next := Headless.send p m (.scale two) | return false
  let some view := next.steps[0]? | return false
  let some root := next.state.host.route.root | return false
  let all := heard p cfg [.scale two,.scale two,.scale .one,.native (.window .expose)]
  return view.output.published && view.output.processed == [.size "w" ⟨60,30⟩] &&
    view.output.events.isEmpty && root.box.size == ⟨60,30⟩ &&
    next.surface.toOption.map (fun b => (b.w,b.h)) == some (120,60) &&
    next.state.model == [.scale "w" 1,.size "w" ⟨60,30⟩,.scale "w" 2] &&
    all == some [.scale "w" 1,.size "w" ⟨60,30⟩,.scale "w" 2,.size "w" ⟨120,60⟩,.scale "w" 1,.other] &&
    -- Two observers in order, and a program that hears no window events.
    heard (log [sizes "a",sizes "b"]) cfg [.scale two] ==
      some [.size "a" ⟨60,30⟩,.size "b" ⟨60,30⟩] &&
    heard (log [told "w"]) cfg [.scale two] == some [.scale "w" 1,.scale "w" 2]

/-- An input that brings size and scale, as on macOS, Windows and Wayland, is told once. A scale that
does not fit the window changes nothing. -/
private def once (cfg : Runtime.Config Msg lim) : Bool := Id.run do
  let p := log [told "w",sizes "w"]
  let .ok m := Headless.start p cfg | return false
  let context := {m.state.cfg.context with scale := two}
  let staged := {m with state := {m.state with cfg.context := context,beforeScale := some context}}
  let .ok next := Headless.send p staged (.native (.window (.resized ⟨120,60⟩))) | return false
  let some tiny := Scale.ofRat? (1/1000) | return false
  let .ok refused := Headless.send p m (.scale tiny) | return false
  return next.state.model == [.scale "w" 1,.size "w" ⟨120,60⟩,.scale "w" 2] &&
    next.surface.toOption.map (fun b => (b.w,b.h)) == some (240,120) &&
    refused.state.model == m.state.model && refused.steps.any (!·.output.errors.isEmpty)

/-- One message in each budget: all sizes are still told before a view is made. -/
private def budgets (bytes : ByteArray) : Bool := Id.run do
  let small := {Limits.default with msgsPerFrame := 1}
  let .ok face := Face.parse small bytes | return false
  let cfg : Runtime.Config Msg small := {
    context := {fonts := .single face,constraints := .tight ⟨Len.ofPx 120,Len.ofPx 60⟩}
    target := {w := 120,h := 60}}
  let p := log [told "w",sizes "a",sizes "b"]
  let .ok m := Headless.start p cfg | return false
  let .ok next := Headless.send p m (.scale two) | return false
  return next.steps.map (·.output.published) == #[false,true,true] &&
    next.state.model == [.scale "w" 1,.size "a" ⟨60,30⟩,.size "b" ⟨60,30⟩,.scale "w" 2]

/-- A view that cannot be made leaves the old size, and the program hears it again. -/
private def failed (cfg : Runtime.Config Msg lim) : Bool := Id.run do
  let p := log [told "w",sizes "w"]
  let .ok m := Headless.start p cfg | return false
  -- This surface is wider than the limit, but its logical size at the new scale is not.
  let broken := {m with state.cfg.target.w := lim.side+2}
  let .ok bad := Headless.send p broken (.scale two) | return false
  let sent := bad.state.model.drop 1
  return bad.steps.any (!·.output.errors.isEmpty) && !bad.steps.any (·.output.published) &&
    bad.state.cfg.context.scale == .one && bad.state.cfg.context.constraints == cfg.context.constraints &&
    sent == [.size "w" ⟨Len.ofPx (lim.side/2+1),30⟩,.size "w" ⟨120,60⟩]

/-- Only the window with the new scale is told, also through `.inWindow`. -/
private def windows (cfg : Runtime.Config Msg lim) : Bool := Id.run do
  let both := pair [.inWindow .main (sizes "board"),.inWindow about (sizes "about")]
  let one := pair [.inWindow about (told "about"),.inWindow about (sizes "about")]
  let half : Size := ⟨60,30⟩
  let third : Size := ⟨40,20⟩
  return many both cfg [.scale other two] == some [.size "about" half] &&
    many both cfg [.scale main two,.scale other three,.scale other three] ==
      some [.size "board" half,.size "about" third] &&
    many one cfg [.scale main two] == some [.scale "about" 1] &&
    many one cfg [.scale other two] ==
      some [.scale "about" 1,.size "about" half,.scale "about" 2] &&
    many (pair [sizes "?"]) cfg [.scale other two] == some [.size "?" half]

/-- If the program's windows are refused after the new size, the window is told the old one. -/
private def refusedWindows (cfg : Runtime.Config Msg lim) : Bool := Id.run do
  let p : P := {log [sizes "w"] with
    scene := fun ms =>
      let main := (Window "Board" (Text "board")).addWindow about "About" (Text "about")
      if ms.length == 1 then main.addWindow about "Twice" (Text "twice") else main}
  let .ok boot := Headless.Multi.start p cfg | return false
  let .ok r := Headless.Multi.send p boot (.scale other two) | return false
  let some w := r.machine.state.lookup about | return false
  return r.steps.any (!·.output.errors.isEmpty) && w.cfg.context.scale == .one &&
    w.cfg.context.constraints == cfg.context.constraints &&
    r.machine.state.model == [.size "w" ⟨60,30⟩,.size "w" ⟨120,60⟩]

/-- Issue #44: the logical size after a change of the scale alone. -/
def suite : Suite where
  name := "app.scaleResize"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "scale resize font" false
    let cfg : Runtime.Config Msg lim := {
      context := {fonts := .single face,constraints := .tight ⟨Len.ofPx 120,Len.ofPx 60⟩}
      target := {w := 120,h := 60}}
    let a ← expect "a new scale tells the new logical size once, before the scale" (alone cfg)
    let b ← expect "a size that came with the scale is not told twice" (once cfg)
    let c ← expect "small budgets keep the size before the view" (budgets bytes)
    let d ← expect "a failed view tells the old size again" (failed cfg)
    let e ← expect "only the window concerned is told" (windows cfg)
    let f ← expect "refused windows tell the old size again" (refusedWindows cfg)
    return a+b+c+d+e+f

end Tests.App.ScaleResize

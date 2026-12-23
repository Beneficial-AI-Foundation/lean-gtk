import LeanGtk.App.Runtime
import LeanGtk.Driver.Assets
import LeanGtk.Driver.Posix
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import LeanGtk.Widgets.Fast.Editor
import Tests.Bench.Wire

/-! # Editor and animation benchmarks (Plan.md §8.1–§8.3)

S5 types alternating x and y at the end of 10,000 logical lines in a
160×64 editor. The timer covers native key down, text commit, editing,
reflow and the new presentation. Key release and focus setup are untimed.

S6 runs 50 keyed 6×6 layers in a 120×50 viewport. The animation clock
advances by 16,666,667 ns per frame. Every 20 frames the layers reverse
a four-pixel translation and a 1/4 to 1 opacity ramp. Timed work includes
retargeting after the initial ramp and ends when present operations exist.
Use total rendered frames divided by total elapsed time for throughput.

S6.bgrx runs the same animation for a depth-24 X11 window.

Both use the native runtime with a memory display. The host clock,
validation of completed frames and CSV output are outside the render path.
-/

namespace Tests.Bench.Motion
open LeanGtk

private abbrev Font := Face .default
private abbrev State (α : Type) := Runtime.State α α .default
private abbrev App (α : Type) := Program α α Empty Unit

private def config {α : Type} (font : Font) (w h : Nat)
    (format : PixelFormat := .rgba) : Runtime.Config α .default :=
  {context := {fonts := .single font, constraints := .tight ⟨.ofPx w,.ofPx h⟩}
   target := {w,h,format}}

private def check {σ α : Type} (s : Runtime.State σ α .default) (o : HostOutput α Empty) : IO Unit := do
  unless o.errors.isEmpty && o.retryCommands.isEmpty &&
      (Runtime.continuation (ρ := Unit) s o).isNone do
    throw (.userError s!"unexpected benchmark continuation or error: {o.errors}")

private def sample {σ α : Type} (scene : String) (i start stop : Nat)
    (old next : Runtime.State σ α .default) (out : HostOutput α Empty)
    (boundary : Option (Nat → IO Unit) := none) (format : PixelFormat := .rgba) : IO Unit := do
  check next out
  let some before := old.front | throw (.userError "missing initial surface")
  let some after := next.front | throw (.userError "missing rendered surface")
  unless stop > start && out.published && !out.present.isEmpty &&
      before.surface.bytes != after.surface.bytes &&
      Wire.sent format after.surface out.present do
    throw (.userError s!"{scene}: no changed presentation at frame {i+1}")
  if let some observe := boundary then observe (i+1)
  else IO.println s!"{scene},{i+1},{stop-start},0"

private def prepare {fonts : Fallback .default} (cache : IncrementalEditor.Cache fonts)
    (text : String) := IncrementalEditor.ofString cache text ⟨160,64⟩ 12 16

private def editor (fonts : Fallback .default) :
    Program (IncrementalEditor.Model fonts) String Empty Unit where
  init := (prepare ({} : IncrementalEditor.Cache fonts) "",[])
  update value prior := (prepare prior.cache value,[])
  scene model := Window "Typing" <| Id.run do
    let .ok e := model.result | return Text "Invalid layout"
    return TextEditor.editablePrepared "Document" e id

private def typing (font : Font) (frames : Nat) : IO Unit := do
  let fonts : Fallback .default := {primary := font}
  let app := editor fonts
  let text := String.intercalate "\n" (List.replicate 10000 "a")
  let (s,out) := Runtime.startOwned app (config font 160 64) (prepare ({} : IncrementalEditor.Cache fonts) text)
  check s out
  let tab : KeyEvent := {physical := 23, logical := .tab, down := true}
  let (s,out) := Runtime.step app s (.native (.key tab))
  check s out
  let (s,out) := Runtime.step app s (.native (.key {tab with down := false}))
  check s out
  unless (Route.activeEditor s.host.route).isSome do throw (.userError "editor did not focus")
  let mut state := s
  for i in [:frames] do
    let ch := if i % 2 == 0 then 'x' else 'y'
    let key : KeyEvent := {
      physical := if ch == 'x' then 53 else 29,
      logical := .character ch, down := true}
    let input := HostInput.native (μ := String) (ρ := Unit) (.text (.commit (String.singleton ch)))
    let start ← Driver.Posix.now
    let (down,pressed) := Runtime.step app state (.native (.key key))
    let (next,typed) := Runtime.step app down input
    let stop ← Driver.Posix.now
    check down pressed
    unless next.model.result.isOk && next.model.text == state.model.text.push ch && (Route.activeEditor next.host.route).isSome do
      throw (.userError "lost or misplaced editor input")
    sample "S5" i start stop state next typed
    let (up,out) := Runtime.step app next (.native (.key {key with down := false}))
    check up out
    state := up

private def layers (right : Bool) : View Bool :=
  ZStack (alignment := {horizontal := .leading, vertical := .top}) do
    for i in [:50] do
      let x := 12 * (i % 10) + (if right then 4 else 0)
      let y := 10 * (i / 10)
      (View.Spacer ⟨6,6⟩ 0).background (.ofRgb 16 120 216)
        |>.offset ⟨.ofPx x,.ofPx y⟩ |>.opacity (if right then 1 else 1/4) |>.id i

private def animation : App Bool where
  init := (false,[])
  update target _ := (target,[])
  scene right := Window "Layers" (layers right)

private def tick := 16666667
private def period := 20

private def arm (s : State Bool) : State Bool × HostOutput Bool Empty :=
  Runtime.step animation s (.retry [
    {message := !s.model, animation := some (.linear (period*tick))}])

private def checkArm (s : State Bool) (out : HostOutput Bool Empty) : IO Unit := do
  check s out
  let tracks := s.animation.tracks
  unless tracks.length == 50 && tracks.all (fun e => e.2.frame.isSome && e.2.opacity.isSome) do
    throw (.userError s!"expected 50 opacity and placement tracks, got {tracks.length} owners")

-- Column five of each cell remains covered throughout the four-pixel slide.
private def checkLayers (old next : State Bool) : IO Unit := do
  let some a := old.front | throw (.userError "missing old layer surface")
  let some b := next.front | throw (.userError "missing new layer surface")
  for i in [:50] do
    let x := 12 * (i % 10) + 5
    let y := 10 * (i / 10) + 3
    let alpha := (b.surface.get x y).a
    if alpha == 0 || alpha == (a.surface.get x y).a then
      throw (.userError s!"layer {i} did not animate")

private def animate (font : Font) (frames : Nat)
    (boundary : Option (Nat → IO Unit) := none) (scene := "S6")
    (format : PixelFormat := .rgba) : IO Unit := do
  let (s,out) := Runtime.start animation (config font 120 50 format)
  check s out
  let (first,beginRamp) := arm s
  checkArm first beginRamp
  let mut state := first
  for i in [:frames] do
    let start ← Driver.Posix.now
    let (current,ramp) := if i > 0 && i % period == 0 then
        let (target,issued) := arm state
        (target,some issued)
      else (state,none)
    let (next,out) := Runtime.step animation current (.clock ((i+1)*tick))
    let stop ← Driver.Posix.now
    if let some issued := ramp then checkArm current issued
    checkLayers current next
    sample scene i start stop current next out boundary format
    state := next

/-- Emit one CSV row per measured frame, with zero in the unused jitter column. -/
def run (scene : String) (frames : Nat) : IO Unit := do
  let font ← IO.ofExcept (Face.parse .default Driver.FontAsset.jetBrainsMono.bytes)
  let (workload,format) := Wire.parse scene
  match workload with
  | "S5" => typing font frames
  | "S6" => animate font frames none scene format
  | _ => throw (.userError s!"unknown motion scene {scene}")

/-- Observe each validated S6 presentation instead of emitting a timing row. -/
def memory (frames : Nat) (boundary : Nat → IO Unit) : IO Unit := do
  let font ← IO.ofExcept (Face.parse .default Driver.FontAsset.jetBrainsMono.bytes)
  animate font frames (some boundary)

end Tests.Bench.Motion

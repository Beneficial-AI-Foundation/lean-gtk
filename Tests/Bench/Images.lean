import LeanGtk.App.NesShell
import LeanGtk.App.Runtime
import LeanGtk.Driver.Assets
import LeanGtk.Widgets.Image
import Tests.Bench.Wire

/-! # Indexed and scrolling image benchmarks (Plan.md §8.1–§8.3)

Both scenes use the ordinary headless CPU runtime, one initial publication
and one discarded changed frame. Each sample times one Runtime.step through
presentation preparation. Setup, waits, checks and CSV output are outside
that interval. Any failed check invalidates the run.

S3 alternates two precomputed Lantern Bay source frames. Indexed conversion,
layout and nearest 3× scaling stay inside the measurement. Deadlines use
the exact 150247/2500 Hz cadence, rounded up to whole nanoseconds. Jitter is
the absolute difference between successive observed completion intervals
and the corresponding ideal intervals, starting from the warm-up completion.
This includes scheduling and checking between frames. It measures CPU
presentation readiness, with no transport, compositor or scanout.

S4 sends 24 px wheel inputs through the normal event route. Four distinct
600×800 RGBA pages form two columns, with 24 px gutters at 150% zoom on a
1920×1080 viewport. The scroll reverses every 16 steps to keep all four
images visible. Only the source pages are precomputed. Check the actual
screen pixels against page coordinates after every scroll.

S3.bgrx and S4.bgrx run the same frames for a depth-24 X11 window.
-/

namespace Tests.Bench.Images
open LeanGtk

private def config (fonts : LayoutFonts .default) (μ : Type) (w h : Nat)
    (format : PixelFormat := .rgba) : Runtime.Config μ .default :=
  {context := {fonts,constraints := .tight ⟨Len.ofPx w,Len.ofPx h⟩},target := {w,h,format}}

/-- Milliseconds before a deadline at which waitUntil stops sleeping. It must exceed the
oversleep of the system: macOS wakes a 14 ms sleep about 3.5 ms late (docs/perf/pacing.md).
With a smaller margin S3 measures that oversleep instead of the toolkit. -/
private def sleepMargin : Nat := 5

private def waitUntil (deadline : Nat) : IO Unit := do
  let now ← IO.monoNanosNow
  let ms := (deadline-now)/1000000
  if ms > sleepMargin then IO.sleep (ms-sleepMargin).toUInt32
  -- The margin is spent reading the clock.
  while (← IO.monoNanosNow) < deadline do pure ()

section Indexed
open LeanGtk.NesShell

private structure Source where
  program : Program Model Msg Fx Audio.Status
  expected : Image

private def prepare (tick : Nat) : IO Source := do
  let bytes := framebuffer {tick}
  let .ok image := (PixelBuffer.indexed bytes palette 256 240).decode
    | throw (IO.userError "S3 invalid indices")
  let .ok expected := Image.scaleNearest .default 3 image
    | throw (IO.userError "S3 invalid reference scale")
  let p := {program {} with update := fun msg m => match msg with
    | .frame _ => ({m with frame := bytes},[])
    | _ => (m,[])}
  return ⟨p,expected⟩

private def indexed (fonts : LayoutFonts .default) (frames : Nat)
    (boundary : Option (Nat → IO Unit) := none) (scene := "S3")
    (format : PixelFormat := .rgba) : IO Unit := do
  let a ← prepare 1
  let b ← prepare 2
  if a.expected.bytes == b.expected.bytes then throw (IO.userError "S3 duplicate inputs")
  let cfg := {config fonts Msg 768 720 format with host.interval := tickTime 1}
  -- Prime the real app's clock before swapping in the frame-only callback.
  -- A replay callback here would consume the first source before warm-up.
  let (initialState,startup) := Runtime.startOwned (program {}) cfg (initial {})
  let (ready,prime) := Runtime.step (program {}) initialState (.clock (tickTime 1))
  unless startup.published && startup.errors.isEmpty && prime.errors.isEmpty do
    throw (IO.userError "S3 startup failed")
  let mut state := ready
  let mut samples := #[]
  let epoch ← IO.monoNanosNow
  let mut previous := epoch
  for i in [:frames+1] do
    let source := if i%2 == 0 then a else b
    let event := HostInput.clock ((i+2)*tickTime 1)
    waitUntil (epoch + tickTime i)
    let start ← IO.monoNanosNow
    let (next,out) := Runtime.step source.program state event
    let stop ← IO.monoNanosNow
    let [.frame _] := out.processed | throw (IO.userError s!"S3 missing frame {i}")
    let some front := next.front | throw (IO.userError s!"S3 missing surface {i}")
    unless stop > start && out.published && !out.present.isEmpty && out.errors.isEmpty &&
        front.surface.w == 768 && front.surface.h == 720 &&
        front.surface.bytes == source.expected.bytes &&
        Wire.sent format front.surface out.present do
      throw (IO.userError s!"S3 frame {i} failed reference comparison")
    if i > 0 then
      if let some observe := boundary then
        observe i
      else
        let elapsed := stop - previous
        let target := tickTime i - tickTime (i-1)
        let jitter := max elapsed target - min elapsed target
        samples := samples.push (i,stop-start,jitter)
    state := next
    previous := stop
  for (i,time,jitter) in samples do IO.println s!"{scene},{i},{time},{jitter}"

end Indexed

private def pagePixel (page x y : Nat) : Rgba :=
  if x < 36 || x ≥ 564 || y < 36 || y ≥ 764 then .ofRgb 252 249 241
  else if x < 96 then .ofRgb (40+page*47).toUInt8 (y%251).toUInt8 113
  else if y%23 < 6 && x%220 < 188-(page+y/23)%53 then .ofRgb 42 53 65
  else .ofRgb 243 241 232

private def origin (page : Nat) (offset : Int) : Int × Int :=
  (48 + 924*(page%2 : Nat),1224*(page/2 : Nat)-offset)

private def paper (page : Nat) (image : Image) (offset : Int) : DisplayList :=
  let (x,y) := origin page offset
  let frame : IRect := ⟨x,y,x+900,y+1200⟩
  -- Clip before transforming so each pixel samples only its own page.
  .clip (.rect frame) (.transform ⟨3/2,0,0,3/2,x,y⟩ (.image image .nearest))

private def pages (images : Array Image) (offset : Int) : View Int :=
  .emit {kind := .custom "Four pages"
         props := {minimum := ⟨1920,1080⟩,clipped := true
                   draw := some fun _ _ _ =>
                     .container (images.mapIdx fun page img => paper page img offset).toList}
         handlers := {onAdjust := some fun
           | .wheel d => some (d.y.units / 64)
           | _ => none}}

private def matchesPages (surface : Surface) (offset : Int) : Bool :=
  surface.w == 1920 && surface.h == 1080 && (List.range 4).all fun page =>
    let (x,y) := origin page offset
    let row : Int := if page < 2 then 120 else 970
    -- At scale 3/2 the inverse maps pixel centres to (2*d + 1)/3.
    let sourceY := (2*(row-y)+1).toNat/3
    [132,204,445,821].all fun dx : Nat =>
      surface.get (x+dx) row == pagePixel page ((2*dx+1)/3) sourceY

private def scrolling (fonts : LayoutFonts .default) (frames : Nat) (scene : String)
    (format : PixelFormat) : IO Unit := do
  let images := (Array.range 4).map fun page => Image.ofFn 600 800 (pagePixel page)
  let p : Program Int Int Empty Unit := {
    init := (480,[])
    update := fun delta offset => (offset+delta,[])
    scene := fun offset => Window "Four pages" (pages images offset)}
  let (ready,startup) := Runtime.start p (config fonts Int 1920 1080 format)
  unless startup.published && startup.errors.isEmpty do throw (IO.userError "S4 startup failed")
  -- The validator accepts scroll samples only after the pointer enters.
  let (entered,arrival) := Runtime.step p ready
    (.native (.pointer {action := .enter,position := ⟨400,200⟩}))
  unless arrival.errors.isEmpty do throw (IO.userError "S4 pointer entry failed")
  let mut state := entered
  for i in [:frames+1] do
    let delta : Int := if i/16%2 == 0 then 24 else -24
    let expected := state.model + delta
    let input := HostInput.native (.scroll {position := ⟨400,200⟩,delta := ⟨0,.ofPx delta⟩})
    let start ← IO.monoNanosNow
    let (next,out) := Runtime.step p state input
    let stop ← IO.monoNanosNow
    let some front := next.front | throw (IO.userError s!"S4 missing surface {i}")
    unless stop > start && out.published && !out.present.isEmpty && out.errors.isEmpty &&
        out.processed == [delta] && next.model == expected && matchesPages front.surface expected &&
        Wire.sent format front.surface out.present do
      throw (IO.userError s!"S4 scroll or pixel mismatch on frame {i}")
    state := next
    if i > 0 then IO.println s!"{scene},{i},{stop-start},0"

/-- Emit headerless scene,index,elapsed_ns,jitter_ns rows, numbered from one. -/
def run (scene : String) (frames : Nat) : IO Unit := do
  let .ok font := Face.parse .default Driver.FontAsset.interRegular.bytes
    | throw (IO.userError "Missing benchmark font")
  let (workload,format) := Wire.parse scene
  match workload with
  | "S3" => indexed (.single font) frames none scene format
  | "S4" => scrolling (.single font) frames scene format
  | _ => throw (IO.userError s!"Unknown image scene {scene}")

/-- Run the checked S3 loop without retaining timing rows. The external
memory probe observes each numbered frame after the usual S3 warm-up. -/
def memory (frames : Nat) (boundary : Nat → IO Unit) : IO Unit := do
  let .ok font := Face.parse .default Driver.FontAsset.interRegular.bytes
    | throw (IO.userError "Missing benchmark font")
  indexed (.single font) frames (some boundary)

end Tests.Bench.Images

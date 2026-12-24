import LeanGtk.App.Runtime
import LeanGtk.Driver.Assets
import LeanGtk.View.Builder
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Lazy
import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.Toggle
import Tests.Bench.Wire

/-! # Cold settings, virtual scrolling and live resize (Plan.md §8.1–3)

All workloads use scale one, the bundled Inter face and a real headless
runtime. Font loading, output checks and CSV printing are outside the clock.
Each measured frame includes layout, painting, raster and upload preparation.

* S1 and S1.4k start a fresh settings window for every sample. No previous
  tree, layout, pixel buffer or damage information survives into the next run.
  S1.bgrx and S1.4k.bgrx do the same for a depth-24 X11 window.
* S2 starts once at row 50,000 of 100,000. A frame subscription scrolls a
  320×480 viewport by 19 pixels over 32-pixel rows. This exposes partial rows
  and exercises changes within rows as well as changes of identity.
* S7 installs an untimed 1280×800 settings frame. Each native resize alternates
  between 1920×1080 and 1280×800, reusing the preceding runtime state.

The initial S2 and S7 publication is setup. There is no additional warm-up.
No scene here measures vsync jitter.
-/

namespace Tests.Bench.Layout
open LeanGtk

private abbrev Session := Runtime.State Nat Nat .default
private abbrev ResultFrame := Session × HostOutput Nat Empty

private def paper := Rgba.ofRgb 220 231 237

private def settings : Program Nat Nat Empty Unit where
  init := (0,[])
  update msg _ := (msg,[])
  scene n := Window "Settings" <|
    (Form do
      Section "Appearance" do
        Toggle "Dark mode" ⟨n == 1,fun b => if b then 1 else 0⟩
        Checkbox "Reduce motion" ⟨n == 2,fun b => if b then 2 else 0⟩
        Slider "Text size" ⟨100,fun v => v.floor.toNat⟩ 75 200 5 240
      Section "Sync" do
        Toggle "Save drafts" ⟨true,fun _ => 3⟩
        Button.prominent "Apply" 4)
    |>.frame (some 384) (some 360) |>.clipped

private def stripe (i : Nat) := Rgba.ofRgb (i%251).toUInt8 86 156

private def box (x y w h : Int) (ink : Rgba) : DisplayList :=
  .roundedRect ⟨.ofPx x,.ofPx y,.ofPx (x+w),.ofPx (y+h)⟩ 0 (.solid ink)

-- A status stripe, alternating background and an index-dependent meter.
private def row (i : Nat) (r : IRect) : DisplayList :=
  .container [
    box r.x0 r.y0 320 32 (if i%2 == 0 then .ofRgb 238 244 250 else .ofRgb 250 251 252),
    box r.x0 r.y0 8 32 (stripe i),
    box (r.x0+20) (r.y0+12) (48 + (i*37)%240) 8 (.ofRgb 42 68 95)]

private def startOffset := 50000*32
private def scrollBy (n : Nat) := (n+19) % (100000*32-480+1)

private def scrolling : Program Nat Nat Empty Unit where
  init := (startOffset,[])
  update _ n := (scrollBy n,[])
  scene offset := Window "Status" (LazyVStack 100000 32 ⟨320,480⟩ row (.ofPx offset))
  subscriptions _ := [.frames fun _ => 1]

private def size (w h : Nat) : Size := ⟨.ofPx w,.ofPx h⟩

private def config (fonts : LayoutFonts .default) (w h : Nat)
    (format : PixelFormat := .rgba) : Runtime.Config Nat .default :=
  {context := {fonts,constraints := .tight (size w h)}
   target := {w,h,background := paper,format}}

-- Sample the panel interior independently of the window size. A blank
-- panel on a uniform margin must not count as a rendered settings form.
private def hasInk (s : Surface) : Bool := Id.run do
  for y in [0:360:4] do
    for x in [0:384:4] do
      let c := s.get (s.w/2-192+x : Nat) (s.h/2-180+y : Nat)
      if c.r < 128 && c.g < 128 && c.b < 128 && c.a == 255 then return true
  return false

private def check (w h : Nat) (offset : Option Nat) (result : ResultFrame)
    (format : PixelFormat := .rgba) : IO Session := do
  let (s,out) := result
  unless out.published && out.errors.isEmpty && out.retry.isEmpty do
    throw (.userError s!"layout publication failed: {repr out.errors}")
  let some front := s.front | throw (.userError "missing layout frame")
  let surface := front.surface
  let #[op] := out.present | throw (.userError "expected one upload")
  unless surface.w == w && surface.h == h && op.rect == surface.bounds &&
      op.bytes.size == 4*w*h && (format != .rgba || op.bytes == surface.bytes) &&
      Wire.sent format surface out.present do throw (.userError "incomplete layout upload")
  match offset with
  | some n =>
    unless s.model == n do throw (.userError "scroll did not advance")
    for y in [:h] do
      unless surface.get 3 y == stripe ((n+y)/32) do
        throw (.userError s!"wrong row at {y} for offset {n}")
  | none =>
    -- The settings panel is centred in the window.
    if surface.get (w/2 : Nat) (h/2 : Nat) == paper ||
        surface.get 0 0 != paper || !hasInk surface then throw (.userError "missing settings panel or margin")
  return s

private def emit (scene : String) (i start stop : Nat) : IO Unit := do
  unless start < stop do throw (.userError "invalid layout sample clock")
  IO.println s!"{scene},{i},{stop-start},0"

private def cold (scene : String) (frames w h : Nat) (fonts : LayoutFonts .default)
    (format : PixelFormat) : IO Unit := do
  let cfg := config fonts w h format
  for i in [:frames] do
    let start ← IO.monoNanosNow
    -- Depend on the fresh sample to prevent loop-invariant lifting of a
    -- pure repeated start. Every seed above 2 selects the same controls.
    let result := Runtime.startOwned settings cfg (start+3)
    let stop ← IO.monoNanosNow
    discard <| check w h none result format
    emit scene (i+1) start stop

private def scroll (frames : Nat) (fonts : LayoutFonts .default) : IO Unit := do
  let mut s ← check 320 480 (some startOffset) (Runtime.start scrolling (config fonts 320 480))
  let mut offset := startOffset
  for i in [:frames] do
    let e := HostInput.clock ((i+1)*16666667)
    let start ← IO.monoNanosNow
    let result := Runtime.step scrolling s e
    let stop ← IO.monoNanosNow
    offset := scrollBy offset
    s ← check 320 480 (some offset) result
    emit "S2" (i+1) start stop

private def resize (frames : Nat) (fonts : LayoutFonts .default) : IO Unit := do
  let mut s ← check 1280 800 none (Runtime.start settings (config fonts 1280 800))
  for i in [:frames] do
    let (w,h) := if i%2 == 0 then (1920,1080) else (1280,800)
    let e := HostInput.native (.window (.resized (size w h)))
    let start ← IO.monoNanosNow
    let result := Runtime.step settings s e
    let stop ← IO.monoNanosNow
    s ← check w h none result
    emit "S7" (i+1) start stop

/-- Run one scene, emitting scene, one-based frame, elapsed ns and zero jitter. -/
def run (scene : String) (frames : Nat) : IO Unit := do
  let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
    | throw (.userError "could not load Inter")
  let fonts := LayoutFonts.single face
  let (workload,format) := Wire.parse scene
  match workload with
  | "S1" => cold scene frames 1280 800 fonts format
  | "S1.4k" => cold scene frames 3840 2160 fonts format
  | "S2" => scroll frames fonts
  | "S7" => resize frames fonts
  | _ => throw (.userError s!"unknown layout scene {scene}")

end Tests.Bench.Layout

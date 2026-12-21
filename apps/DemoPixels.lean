import LeanGtk.Driver.App
import LeanGtk.Widgets.PixelView

/-! # Animated RGB24 lake at sunset (Plan.md §5.5, §7 phase 7)
Run `demo-pixels [--seconds N]` to measure complete native frame submissions.
The first upload starts the timing window, so N uploads span N - 1 intervals.
-/
open LeanGtk

-- Convert uploads per nanosecond to hundredths of a frame per second.
@[noinline] private def rateScale : Nat := 100 * 1000000000

/-- Animate a packed 256×240 RGB buffer at native resolution. -/
def main (args : List String) : IO UInt32 := do
  let seconds := match args with
    | [] => 5
    | ["--seconds",s] => s.toNat?.getD 0
    | _ => 0
  unless 1 ≤ seconds && seconds ≤ 3600 do
    IO.println "usage: demo-pixels [--seconds N] (1 to 3600, default 5)"
    return 2
  -- Draw one mirrored landscape. The doubled scanlines let each water
  -- row wrap horizontally using a single slice, without a scaling pass.
  let wave := fun (k p : Nat) => (k % (2*p) - p) + (p - k % (2*p))
  let color := fun (x y : Nat) =>
    let dx := wave (x + 98) 256
    let dy := wave (y + 185) 256
    let cliffs := wave (x + 64) 64 + wave (x + 16) 16 / 2
    let hills := wave x 128 / 4 + wave (x+40) 32 / 2
    if y + hills > 140 then (34,29,73)
    else if y + cliffs / 2 > 121 then (81,49,114)
    else if y + wave (x+39) 128 / 3 + wave x 16 / 2 > 117 then (154,77,133)
    else if dx*dx + dy*dy < 29*29 && (y < 79 || y % 5 != 0) then (255,236,160)
    else if y < 50 && (x*811 + y*173 + x*y) % 887 == 0 then (255,222,209)
    else (min 253 (39 + y*2),31 + y,108 + wave y 54)
  let mut scene := ByteArray.emptyWithCapacity (512*240*3)
  for y in [:240] do
    for x in [:512] do
      let (r,g,b) := color (x%256) (if y < 120 then y else 239-y)
      let (r,g,b) := if y < 120 then (r,g,b) else ((3*r+21)/4,(3*g+25)/4,(3*b+109)/4)
      scene := ((scene.push r.toUInt8).push g.toUInt8).push b.toUInt8
  let frame := fun (tick : Nat) => Id.run do
    let mut bytes := ByteArray.emptyWithCapacity (256*240*3)
    for y in [:240] do
      let shift := if y < 120 then 0 else
        wave (y*y + tick) 12 * (y-108) / 80 + wave (y*19 + tick/2) 7
      bytes := scene.copySlice (3*(512*y + shift)) bytes bytes.size (256*3) false
    return PixelBuffer.rgb24 bytes 256 240
  let program : Program Nat FrameInfo Empty Unit := {
    init := (0,[])
    subscriptions := fun _ => [.frames id]
    update := fun info _ => (info.time / 8000000,[])
    scene := fun tick => Window "Sunset" (PixelView (frame tick)) }
  let stats ← Driver.run program {
    size := ⟨256,240⟩, interval := 8000000, stopAfter := some (seconds * 1000000000) }
  let rate := (stats.frames - 1) * rateScale / stats.elapsed
  let fps := s!"{rate/100}.{rate/10%10}{rate%10}"
  IO.println s!"256x240 RGB24: uploads={stats.frames} elapsed_ns={stats.elapsed} fps={fps}"
  return stats.code

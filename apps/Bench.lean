import Tests.Bench.Audio
import Tests.Bench.Counter
import Tests.Bench.Images
import Tests.Bench.Layout
import Tests.Bench.Motion
import Tests.Bench.Page

/-! # Benchmark scene dispatcher (Plan.md §8.1–3) -/

/-- Emit headerless frame samples. A scene name ending in .bgrx presents in the format of a
depth-24 X11 window, and S10.bgra adds the conversion for macOS. For S9 the count is the
number of rounds, and a table follows the samples. S9-control counts one-second samples of the
eight-voice scene.
The S8 child supplies upload times to scripts/bench-counter.py, which owns the process
measurement. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["S8"] => Tests.Bench.Counter.run
  | [scene, count] =>
    let some frames := count.toNat? | throw (.userError "expected a frame count")
    if frames == 0 then throw (.userError "expected a positive frame count")
    match scene with
    | "S1" | "S1.4k" | "S2" | "S7" | "S1.bgrx" | "S1.4k.bgrx" => Tests.Bench.Layout.run scene frames
    | "S3" | "S4" | "S3.bgrx" | "S4.bgrx" => Tests.Bench.Images.run scene frames
    | "S5" | "S6" | "S6.bgrx" => Tests.Bench.Motion.run scene frames
    | "S10.move" | "S10.scroll" | "S10.scale2" | "S10.pinch" | "S10.bgra" =>
      Tests.Bench.Page.run scene frames
    | "S9-control" => Tests.Bench.Audio.run frames true
    | "S9" => Tests.Bench.Audio.run frames
    | _ => throw (.userError s!"unknown scene {scene}")
  | _ => throw (.userError "usage: bench SCENE FRAMES or bench S8")

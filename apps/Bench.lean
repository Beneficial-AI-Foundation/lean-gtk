import Tests.Bench.Audio
import Tests.Bench.Counter
import Tests.Bench.Images
import Tests.Bench.Layout
import Tests.Bench.Motion

/-! # Benchmark scene dispatcher (Plan.md §8.1–3) -/

/-- Emit headerless frame samples. For S9 the count is the number of rounds, and a table
follows the samples. S9-control counts one-second samples of the eight-voice scene.
The S8 child supplies upload times to scripts/bench-counter.py, which owns the process
measurement. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["S8"] => Tests.Bench.Counter.run
  | [scene, count] =>
    let some frames := count.toNat? | throw (.userError "expected a frame count")
    if frames == 0 then throw (.userError "expected a positive frame count")
    match scene with
    | "S1" | "S1.4k" | "S2" | "S7" => Tests.Bench.Layout.run scene frames
    | "S3" | "S4" => Tests.Bench.Images.run scene frames
    | "S5" | "S6" => Tests.Bench.Motion.run scene frames
    | "S9-control" => Tests.Bench.Audio.run frames true
    | "S9" => Tests.Bench.Audio.run frames
    | _ => throw (.userError s!"unknown scene {scene}")
  | _ => throw (.userError "usage: bench SCENE FRAMES or bench S8")

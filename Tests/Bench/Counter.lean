import LeanGtk.Driver.Run
import Tests.Apps.Counter

/-! # Counter launch and idle probe (Plan.md §8.1, S8)

Use the same program, driver, window and stop timer as DemoCounter --idle-test.
The parent measures from process launch, observes the sleeping main thread
and samples RSS externally so the probe adds no work to the event loop.
-/

namespace Tests.Bench.Counter
open LeanGtk Tests.Apps.Counter

-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def duration : Nat := 8000000000

/-- Report CLOCK_MONOTONIC nanoseconds of first and last complete uploads
and the scheduled shutdown time to scripts/bench-counter.py. -/
def run : IO Unit := do
  let stats ← Driver.run program {
    size := ⟨Len.ofPx width, Len.ofPx height⟩
    background := paper
    stopAfter := some duration }
  unless stats.code == 0 && stats.frames > 0 && stats.first > 0 && stats.last ≥ stats.first do
    throw (.userError s!"Counter did not finish normally: {repr stats}")
  IO.println s!"{stats.first},{stats.last},{stats.first + duration}"

end Tests.Bench.Counter

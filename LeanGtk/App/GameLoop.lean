import LeanGtk.App.Sub

/-! # Fixed-step simulation on the frame clock (Plan.md §1.4 R-NES-2, R-NES-3, §5.8)

Store a clock in the model. Feed it the monotone animation timestamps from
`Sub.frames`. Integer arithmetic keeps fractional ticks between frames, so a
60 Hz simulation needs no rounding to a whole nanosecond period. On suspension
the host already caps animation time. The simulation also limits work per update.
-/

namespace LeanGtk.GameLoop

/-- Observe animation frames, raw transitions and focus barriers together.
Use KeyState.update and KeyState.window on the respective messages. -/
def subscriptions {μ : Type} (frame : FrameInfo → μ) (key : KeyEvent → μ)
    (window : WindowEvent → μ) : List (LeanGtk.Sub μ) :=
  [.frames frame, .rawKeys key, .windowEvents window]

/-- Fixed frequency and maximum number of simulation ticks per callback.
A zero cap discards all whole ticks. -/
structure Rate where
  /-- Simulation ticks per second. -/
  hz : Nat
  positive : 0 < hz := by decide
  /-- Most ticks in one call. The others are dropped. -/
  cap : Nat

/-- Last accepted timestamp and fractional tick in billionths. Start with
`{}` and restart with `{}` when replacing the simulation. -/
structure Clock where
  /-- `FrameInfo.time` of the latest frame, in nanoseconds. `none` before the first frame, which
  only starts the clock. -/
  last : Option Instant := none
  /-- The part of the next tick that has already passed, in billionths of a tick. -/
  fraction : Nat := 0
  deriving DecidableEq, Repr

/-- A clock update reports overload explicitly. Dropped ticks do not become
a backlog on the next callback. -/
structure Batch where
  /-- The clock to keep for the next frame. -/
  clock : Clock
  /-- Ticks to simulate now, at most `Rate.cap`. -/
  steps : Nat
  /-- Ticks that were due but exceed the cap. -/
  dropped : Nat
  deriving DecidableEq, Repr

/-- The first frame sets an anchor. Late and duplicate readings add no time.
Use the absolute timestamp so skipped frame messages still contribute. -/
def Clock.advance (c : Clock) (rate : Rate) (frame : FrameInfo) : Batch :=
  let last := c.last.getD frame.time
  let units := c.fraction + (frame.time - last) * rate.hz
  let due := units / 1000000000
  ⟨⟨some (max last frame.time), units % 1000000000⟩, min rate.cap due, due - rate.cap⟩

/-- Every callback respects the chosen catch-up budget. -/
theorem Clock.bounded (c : Clock) (rate : Rate) (frame : FrameInfo) :
    (c.advance rate frame).steps ≤ rate.cap := Nat.min_le_left _ _

/-- Apply exactly the scheduled number of constant-size updates. Capture
the current polled controller state in the supplied function. -/
def Batch.run {σ : Type} (b : Batch) (step : σ → σ) (initial : σ) : σ :=
  b.steps.fold (fun _ _ state => step state) initial

end LeanGtk.GameLoop

import LeanGtk.App.Runtime

/-! # Pure display backend interface (Plan.md §3.3, §4.10, §4.11)

A driver supplies a bounded read fragment, host time, task result or effect
completion. It queues the returned display bytes in order and interprets
each runtime output once. The backend owns its retries and the runtime's
continuations. A driver must preserve its own unwritten byte suffix.
-/

namespace LeanGtk.Backend

/-- One bounded yield. Wire backends consume native blits, retaining the
remaining host records in order. Only this outer wake and exit drive polling.
When more is true, continue with pump before supplying a fresh input. -/
structure Output (μ ε : Type) where
  display : ByteArray := .empty
  /-- Complete, nonempty native frames whose final packet ends in this batch. -/
  uploaded : Nat := 0
  outputs : Array (HostOutput μ ε) := #[]
  more : Bool := false
  wakeAt : Option Instant := none
  readLimit : Nat := 0
  exit : Option UInt32 := none

/-- A pure backend for an already selected program. The state is private to the
implementation. No task, effect or transport operation executes in this layer. -/
structure Interface (S μ ε ρ : Type) where
  step : S → HostInput μ ρ → Result (S × Output μ ε)

end LeanGtk.Backend

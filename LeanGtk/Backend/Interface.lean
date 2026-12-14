import LeanGtk.App.Runtime

/-! # Pure display backend interface (Plan.md §3.3, §4.10, §4.11)

The single-window contract is frozen for B-9. Each backend selects a program
and creates its implementation state at startup. Transport setup, native
input encoding and pixel format are backend-specific. The transition below
is the shared boundary after startup. All adapters must preserve publication
order, including publications that reuse the previous image.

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
  /-- Append once to the transport write queue, preserving packet order. -/
  display : ByteArray := .empty
  /-- Complete, nonempty native frames whose final packet ends in this batch. -/
  uploaded : Nat := 0
  /-- Runtime budgets in execution order. Consume application effects and tasks
  once. Native uploads, retries, polling and shutdown belong to the backend. -/
  outputs : Array (HostOutput μ ε) := #[]
  /-- Immediate internal work takes priority over polling the host. -/
  more : Bool := false
  /-- Absolute monotone host time in nanoseconds for the next clock sample. -/
  wakeAt : Option Instant := none
  /-- Maximum size of the next display fragment. Zero disables reads. -/
  readLimit : Nat := 0
  /-- Terminal result after consuming the final ordered output. -/
  exit : Option UInt32 := none

/-- A pure backend for an already selected program. The state is private to the
implementation. No task, effect or transport operation executes in this layer. -/
structure Interface (S μ ε ρ : Type) where
  /-- Accept one input or pump one continuation. On error no successor
  state or output is returned. Native input admission follows the selected
  transport's validation policy (Plan.md §3.4, B-6). -/
  step : S → HostInput μ ρ → Result (S × Output μ ε)

end LeanGtk.Backend

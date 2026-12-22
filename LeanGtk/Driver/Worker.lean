import LeanGtk.Backend.Jobs
/-! # Shared scheduler worker (Plan.md §3.4, §4.11 C-2) -/
namespace LeanGtk.Driver
/-- Convert a checked boundary result to a driver exception. -/
def checked {α : Type} (r : Result α) : IO α := IO.ofExcept r
/-- Run tasks outside the worker and inspect only completed results. -/
def jobOps {μ ε ρ : Type} (effect : ε → IO (Option ρ)) : Backend.Jobs.Ops IO μ ε ρ (_root_.Task μ) where
  effect
  launch job := pure (_root_.Task.spawn job)
  cancel task := IO.cancel task
  check task := do if ← IO.hasFinished task then return some task.get else return none
/-- Retain each completed state for cleanup even if the next operation fails. -/
def drive {α β : Type} (initial : α) (step : α → IO (Sum β α))
    (cleanup : α → IO Unit := fun _ => pure ()) : IO β := do
  let current ← IO.mkRef initial
  try
    repeat
      match ← step (← current.get) with
      | .inl result => return result
      | .inr next => current.set next
  finally cleanup (← current.get)
end LeanGtk.Driver

import LeanGtk.Driver.Run
/-! # Native application entry (Plan.md §5.2) -/
namespace LeanGtk
/-- Launch an app in an X11 window, or on Windows in a Win32 window, with no application-defined effects.
Returns the exit code when the program has ended. A `Cmd.task` can still run then, so a program that uses one
gives the code to `IO.Process.exit`. -/
def App.run {σ μ ρ : Type} (p : Program σ μ Empty ρ) (cfg : Driver.Config := {}) : IO UInt32 :=
  return (← Driver.run p cfg).code
end LeanGtk

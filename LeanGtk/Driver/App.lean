import LeanGtk.Driver.Run
/-! # Native application entry (Plan.md §5.2) -/
namespace LeanGtk
/-- Launch an app in an X11 window, or on Windows in a Win32 window, with no application-defined effects. -/
def App.run {σ μ ρ : Type} (p : Program σ μ Empty ρ) (cfg : Driver.Config := {}) : IO UInt32 :=
  return (← Driver.run p cfg).code
end LeanGtk

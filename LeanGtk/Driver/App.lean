import LeanGtk.Driver.Run
/-! # Native application entry (Plan.md §5.2) -/
namespace LeanGtk
/-- Launch a local X11 app with no application-defined effects. -/
def App.run {σ μ ρ : Type} (p : Program σ μ Empty ρ) (cfg : Driver.Config := {}) : IO UInt32 :=
  return (← Driver.run p cfg).code
end LeanGtk

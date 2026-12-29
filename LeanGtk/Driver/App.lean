import LeanGtk.Driver.Run
/-! # Native application entry (Plan.md §5.2) -/
namespace LeanGtk
/-- Launch an app in an X11 window, or on Windows in a Win32 window, with no application-defined effects.
Returns the exit code when the program has ended. A `Cmd.task` can still run then, so a program that uses one
gives the code to `IO.Process.exit`. -/
def App.run {σ μ ρ : Type} (p : Program σ μ Empty ρ) (cfg : Driver.Config := {}) : IO UInt32 :=
  return (← Driver.run p cfg).code

/-- Launch with a fixed application profile on Linux X11. Use bundled fonts
and set `sharedMemory := false`. By default every clipboard transfer needs its own grant.
See `Driver.runRestricted` for host grants, for `access` and for `native`. -/
def App.runRestricted {σ μ ρ : Type} (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Driver.Config)
    (access : Windows.Restricted.Scoped.Access μ := .scoped (.standard profile))
    (native : X11.Native.Grant := .ordinary) : IO UInt32 :=
  return (← Driver.runRestricted profile p cfg access (native := native)).code

/-- Launch as `App.runRestricted` does, in the sandbox of docs/restricted-linux.md. `arguments` are those of the
program, which `c/lgtk_launch.c` wrote. See `Driver.runSealed`. -/
def App.runSealed {σ μ ρ : Type} (profile : Windows.Restricted.Profile) (p : Program σ μ Empty ρ)
    (cfg : Driver.Config) (arguments : List String)
    (access : Windows.Restricted.Scoped.Access μ := .scoped (.standard profile)) : IO UInt32 := do
  let (number,authority) ← Driver.checked (Driver.sealedArguments arguments)
  return (← Driver.runSealed profile p cfg number authority access).code

end LeanGtk

import LeanGtk.Driver.App
import LeanGtk.App.Hello

/-! # Greeting for the Linux sandbox (Plan.md §4.11 C-0, docs/restricted-linux.md, review/PLAN.md §9c) -/

open LeanGtk

/-- The program and the profile of `restricted-hello`. Only `c/lgtk_launch.c` can start it: in every other process
the display operation fails, and the greeting never runs. -/
def main (args : List String) : IO UInt32 :=
  App.runSealed Hello.profile Hello.program
    {size := ⟨300,196⟩, background := .ofRgb 247 249 254, sharedMemory := false} args

/-- C-0. `main` is the sealed launch with the profile of Hello, a grant for each transfer, and the display and the
authority file that the launcher wrote in the arguments. This file does not compile if `main` starts Hello in another
way. -/
theorem main_sealed (arguments : List String) : main arguments = (do
    let (number,authority) ← Driver.checked (Driver.sealedArguments arguments)
    let stats ← Driver.runSealed Hello.profile Hello.program
      {size := ⟨300,196⟩, background := .ofRgb 247 249 254, sharedMemory := false} number authority
      (.scoped (.standard Hello.profile))
    return stats.code) := rfl

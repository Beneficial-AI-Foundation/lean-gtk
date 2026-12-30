import LeanGtk.Driver.App
import LeanGtk.App.Hello

/-! # Attempts before the seal (Plan.md §4.11 C-0, docs/restricted-linux.md, review/PLAN.md §9c)

The greeting of `sealed-hello` with hostile code in the initializer of its module. Lean computes the constant
`early` before `main` runs. `Tests/Backend/Restricted/Early.c` has the attempts and makes them once more in a
constructor. `scripts/test-restricted.py` links and starts the program; Lake only compiles this module. -/

namespace Tests.Backend.Restricted.Early
open LeanGtk

@[extern "lgtk_restricted_early"]
private opaque attempts : UInt32 → UInt32

/-- A closed definition, so its value is computed by the initializer of the module. -/
@[noinline] def early : UInt32 := attempts 7

end Tests.Backend.Restricted.Early

open LeanGtk in
/-- As `apps/SealedHello.lean`. -/
def main (args : List String) : IO UInt32 := do
  if Tests.Backend.Restricted.Early.early != 7 then return 9
  App.runSealed Hello.profile Hello.program
    {size := ⟨300,196⟩, background := .ofRgb 247 249 254, sharedMemory := false} args

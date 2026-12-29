import LeanGtk.Driver.App
import LeanGtk.App.Hello

/-! # Greeting with restricted application requests (Plan.md §4.11, review/PLAN.md §1b) -/

open LeanGtk

/-- The same interactive greeting under the minimal window profile on Linux X11. The profile grants
no clipboard class, so both launches refuse every transfer. The class-only launch is chosen because
`hello_no_clipboard`, the evidence of the claim `hello.clipboard`, is about it. -/
def main : IO UInt32 :=
  App.runRestricted Hello.profile Hello.program
    {size := ⟨300,196⟩, background := .ofRgb 247 249 254, sharedMemory := false} (access := .classOnly)

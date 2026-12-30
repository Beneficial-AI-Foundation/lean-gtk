import LeanGtk.Driver.App
import LeanGtk.App.Hello

/-! # Greeting with restricted application requests (Plan.md §4.11, review/PLAN.md §1b) -/

open LeanGtk

/-- The same interactive greeting under the minimal window profile on Linux X11. It uses the default
launch. `hello_launch_no_clipboard`, the evidence of the claim `hello.clipboard`, covers it. -/
def main : IO UInt32 :=
  App.runRestricted Hello.profile Hello.program
    {size := ⟨300,196⟩, background := .ofRgb 247 249 254, sharedMemory := false}

/-! Hello never asks for the clipboard, so nobody can see from outside whether its launch is a restricted one. These two
theorems say it. This file does not compile if `main` starts Hello in another way. -/

/-- C-0. `main` is the restricted launch with the profile of Hello and a grant for each transfer. The access and the
limits for the display are written out, so that a new default of `App.runRestricted` is noticed too. -/
theorem main_restricted : main = App.runRestricted Hello.profile Hello.program
    {size := ⟨300,196⟩, background := .ofRgb 247 249 254, sharedMemory := false}
    (.scoped (.standard Hello.profile)) .ordinary := rfl

/-- On Linux this is the X11 host whose runs `hello_launch_no_clipboard` is about, with the same profile, program
and access. `ops` are the calls of the operating system, which `Driver.runRestricted_x11` names. -/
theorem main_x11 (linux : Driver.target = .linuxX11) : ∃ (β : Type) (first : IO β)
      (ops : β → Driver.XHost.Ops IO Driver.Posix.Socket (Update Bool) Empty Unit (_root_.Task (Update Bool)))
      (last : β → IO Unit),
    main = (do
      let stats ← (do
        let jobs ← first
        try
          Driver.XHost.connectRestricted (ops jobs) Hello.profile Hello.program
            {size := ⟨300,196⟩, background := .ofRgb 247 249 254, sharedMemory := false}
            (.scoped (.standard Hello.profile)) .ordinary
        finally last jobs)
      return stats.code) := by
  rw [main_restricted]
  unfold App.runRestricted
  rw [Driver.runRestricted_x11 _ _ _ _ _ linux]
  exact ⟨_,IO.mkRef ({} : Driver.XHost.Registry (Update Bool) Unit (_root_.Task (Update Bool))),_,_,rfl⟩

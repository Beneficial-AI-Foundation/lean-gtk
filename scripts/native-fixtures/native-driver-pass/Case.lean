import LeanGtk.Driver.Run

/-! The accepted twin of `native-driver`: the operations of a checked plan. -/

open LeanGtk LeanGtk.Driver

def planned (r : X11.Native.Request ⟨.only 7,.only "/run/auth"⟩) := Posix.openPlanned r.plan.connect
def reading (r : X11.Native.Request ⟨.only 7,.only "/run/auth"⟩) := r.plan.authority.map readAuthority
def within (r : X11.Native.Request ⟨.only 7,.only "/run/auth"⟩) :=
  Posix.withDisplay r.plan.connect fun _ => pure ()

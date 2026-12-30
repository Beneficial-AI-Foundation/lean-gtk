import LeanGtk.App.CapabilityPolicy
import LeanGtk.App.Commands

/-! # Restricted window profiles (Plan.md §4.11 C-0, C-5, review/PLAN.md §1b)

A windowed program needs display, scheduling and shutdown even if it never
issues a command. Refuse an incompatible profile before opening a window.
Application code receives neither the profile nor authority to change it.
-/

namespace LeanGtk.Windows.Restricted

/-- The minimum infrastructure used automatically by the shared window runtime. -/
structure Profile where
  policy : Capability.Policy
  display : Capability.display ∈ policy.grants
  scheduling : Capability.scheduling ∈ policy.grants
  shutdown : Capability.shutdown ∈ policy.grants

/-- Validate the host's policy. Missing infrastructure never turns into an unrestricted launch. -/
def profile (p : Capability.Policy) : Result Profile :=
  if h : Capability.display ∈ p.grants ∧ Capability.scheduling ∈ p.grants ∧
      Capability.shutdown ∈ p.grants then .ok ⟨p,h.1,h.2.1,h.2.2⟩
  else .error (.invalidArgument "window profile requires display, scheduling and shutdown")

/-- No payload, callback or task survives in a public denial. As in
`Receipt.paste`, the decision determines the meaning of this receipt.
The placeholder itself is never issued. -/
def denial {μ ε : Type} (reason : Error) : Commands.Receipt μ ε :=
  ⟨.announce "",.denied reason⟩

/-- A fixed diagnostic per class, independent of the requested value. -/
def reason (c : Capability) : Error :=
  .invalidArgument ("window profile denied " ++ match c with
    | .appEffect => "app effect"
    | .task => "task"
    | .scheduling => "scheduling"
    | .display => "display"
    | .clipboardRead => "clipboard read"
    | .clipboardWrite => "clipboard write"
    | .fieldPaste => "field paste"
    | .openURI => "URI"
    | .notification => "notification"
    | .dialog => "dialog"
    | .dragDrop => "drag and drop"
    | .announcement => "announcement"
    | .shutdown => "shutdown")

end LeanGtk.Windows.Restricted

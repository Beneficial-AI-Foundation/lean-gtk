import LeanGtk.Backend.DBus.Client

/-! # D-Bus reply attribution (Plan.md §4.10 B-3) -/

namespace LeanGtk.Spec
open DBus.Client

/-- PRIMARY SPEC
B-3. The bus client tracks fewer than 65536 calls within the configured
queue bound. Each delivered return or error is the decoded message with
the matching type, a pending reply serial and the expected sender, allowing
routing errors from the bus. Successful Hello registration also requires a
matched return. -/
def dbus_client_replies : Prop :=
  ∀ (lim : Limits) (s : State lim),
    (s.outstanding ≤ lim.eventQueue ∧ s.outstanding < 65536) ∧
    ∀ b start next ev pos, s.receive b start = .ok (.done next ev pos) →
      ∃ m, DBus.Wire.Message.scan lim b start = .ok (.done m pos) ∧ Correlated s m ev

end LeanGtk.Spec

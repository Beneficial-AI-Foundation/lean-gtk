import LeanGtk.Spec.Correctness.X11Ids

/-! # Client resource management (Plan.md §3.4, §4.10 B-4/B-5) -/

namespace LeanGtk.Proofs

open LeanGtk.X11.Ids

/-- Creation validates dependencies and excludes the entire occupied table. -/
theorem x11_ids_create : Spec.x11_ids_create := by
  intro lim s t serial kind refs parent h ok
  exact (s.create_ok t serial kind refs parent h ok).2

/-- A successful use reserves each live generation through the request. -/
theorem x11_ids_live : Spec.x11_ids_live := by
  intro lim s
  exact ⟨s.distinct,s.bounded,s.granted,fun t serial refs ok =>
    (s.use_ok t serial refs ok).2.2.2⟩

/-- Destroy retires a subtree in a single table transition. -/
theorem x11_ids_destroy : Spec.x11_ids_destroy := by
  intro lim s t serial h ok
  exact (s.destroy_ok t serial h ok).2

/-- Transitive reservation preservation excludes premature reuse. -/
theorem x11_ids_held : Spec.x11_ids_held := by
  intro lim
  exact State.held_fresh

/-- Generation revocation is permanent. -/
theorem x11_ids_revoked : Spec.x11_ids_revoked := by
  intro lim
  exact State.no_use

/-- Quarantine uses the highest confirmed serial and event lookup checks birth. -/
theorem x11_ids_ack : Spec.x11_ids_ack := by
  intro lim s serial
  exact ⟨rfl,(s.ack_ok serial).2,fun id h => s.window_ok id serial h⟩

end LeanGtk.Proofs

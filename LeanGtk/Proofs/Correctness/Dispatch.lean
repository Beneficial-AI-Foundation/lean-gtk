import LeanGtk.Spec.Correctness.Dispatch

/-! # Routing order, pairing and lifetime obligations (Plan.md §4.6 H-2, H-4) -/

namespace LeanGtk.Proofs

open EventDispatch

/-- Dispatch obeys the capture and bubble plan and its handler bound. -/
theorem dispatch_route : Spec.dispatch_route := by
  intro μ lim t s h calls slots
  exact ⟨fun hd => runs t s h (soundPath_of_distinct t hd),
    fun bad => by simp [calls, EventDispatch.run, bad], bounded t s h⟩

/-- The actual grab batch and its final cancellation obey the trace grammar. -/
theorem dispatch_grab : Spec.dispatch_grab := by
  intro μ lim ctx s now es b
  exact ⟨b.paired, Grab.close_paired b, Grab.close_state b,
    fun held => Grab.synthetic_release ctx held now⟩

/-- Split at the chosen press and read the mandatory next terminal from its suffix. -/
theorem dispatch_pairing : Spec.dispatch_pairing := by
  intro μ lim initial pre rest r b p h
  obtain ⟨settled,openPress⟩ := Grab.after_down pre rest r b p h
  exact ⟨settled,Grab.terminal openPress⟩

/-- A disappearing owner loses its grab through the old route. -/
theorem dispatch_repair : Spec.dispatch_repair := by
  intro μ lim ctx held r lost
  apply Grab.repair_lost
  exact lost.elim (Grab.lost_lifetime ctx r) (Grab.lost_target ctx r)

/-- Press, off-window motion and matching release use the actual target deliveries. -/
theorem dispatch_pointer : Spec.dispatch_pointer := by
  intro μ lim ctx now p mods stamp q
  refine ⟨fun b => Grab.starts ctx now b p mods stamp q, ?_⟩
  intro h live
  have m := Grab.motion ctx h now p mods stamp q live
  exact ⟨Grab.refresh_owner ctx _ _ live,m.1,m.2,Grab.releases ctx h now p mods stamp q live⟩

/-- The delivered tap bit is backed by the press recognizer's validity check. -/
theorem dispatch_tap_bounds : Spec.dispatch_tap_bounds := by
  intro μ lim
  exact Grab.tap_bounds

end LeanGtk.Proofs

import LeanGtk.Spec.Stability.X11Events

/-! # Core X11 event validation (Plan.md §4.10 B-6, §4.6 H-3, §4.4 T-1) -/

namespace LeanGtk.Proofs
open X11.Translate

/-- Compose the clamp and UTF-8 checks with scalar round-trip and stream repair. -/
theorem x11_events : Spec.x11_events := by
  intro lim s msg xs
  refine ⟨fun e mem => (step_safe _ _ _ e mem).1,?_,fun stream => Validator.run_valid _ _ _⟩
  intro text mem
  have ok := (step_safe lim s msg (.text (.commit text)) mem).2
  simp only [textOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2,Utf8.decode_encode text⟩

/-- Neither synthetic nor unknown packets can reach the core dispatch path. -/
theorem x11_events_reject : Spec.x11_events_reject := by
  intro lim s h n e
  exact ⟨fun sent => ⟨sent_window lim s h n e sent,sent_mapping lim s n e sent⟩,
    unknown lim s h n e,rfl⟩

end LeanGtk.Proofs

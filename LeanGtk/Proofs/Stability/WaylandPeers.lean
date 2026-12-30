import LeanGtk.Spec.Stability.WaylandPeers

/-! # Another program cannot stop the Wayland loop: proofs (Plan.md §4.10 B-7) -/

namespace LeanGtk.Proofs
open Wayland.Loop

/-- What a pipe does ends one transfer and never the loop. -/
theorem wayland_peer_harmless : Spec.wayland_peer_harmless := by
  intro σ μ ε ρ τ δ lim s
  refine ⟨fun _ _ => plan_calm,fun _ _ => plan_bears,expire_late,fun _ _ => paste_backend,?_,fun _ has => paste_refused has⟩
  intro bytes why bad
  have same : Wayland.Backend.pasted s.program (.ok bytes) = Wayland.Backend.pasted s.program (.error why) :=
    Wayland.Backend.pasted_unusable _ bad
  exact paste_same same

/-- Along every run the loop and the endpoint agree about the descriptors. -/
theorem wayland_descriptor_once : Spec.wayland_descriptor_once := by
  intro σ μ ε ρ τ δ lim p cfg mode s d h
  obtain ⟨allowed,once,all,rest⟩ := h.sound
  exact ⟨allowed,once,all,rfl,all,all.nodup_iff.mpr once,rest⟩

end LeanGtk.Proofs

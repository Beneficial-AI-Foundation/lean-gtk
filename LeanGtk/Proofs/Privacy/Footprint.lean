import LeanGtk.Spec.Privacy.Footprint

/-! # Toolkit host boundary (Plan.md §3.3, §4.11 C-0, C-1) -/

namespace LeanGtk.Proofs

open LeanGtk.Runtime

/-- The native output constructor supplies only the indicated projections. Refusals are errors too. -/
theorem host_footprint : Spec.host_footprint := by
  intro σ μ ε ρ lim mode p
  have step (s : State σ μ lim) input commands :
      Spec.NativeFootprint (stepWith mode p s input commands).2 :=
    have order := step_order mode p s input commands
    ⟨by
      show _ = HostOutput.mk ..
      rw [← order.2.2.1,← order.2.2.2.1]
      rfl,((receiveInput_refused p s input).append ((List.sublist_append_right _ _).trans
      (update_refused mode p s (receiveInput p s input) commands input .grid))).trans
        (List.sublist_append_left _ _)⟩
  exact ⟨fun cfg => step _ _ _,step⟩

/-- Trace a privileged receipt back through issue and the actual activation check. -/
theorem host_authority : Spec.host_authority := by
  intro σ μ ε ρ lim mode p s input commands
  let portion := Host.drain (receiveInput p s input).state
  intro h o r hr
  let batch := Snapshot.fold p s.model (mode.application portion.messages)
  have source : r ∈ (Commands.run h.route.activation h.route.session h.commands
      (commands ++ ((receiveInput p s input).writes ++ batch.commands))).records ∨
      ∃ ticket, openPaste s (receiveInput p s input) = some ticket ∧ r = .paste ticket :=
    step_records mode p s input commands r hr
  have issued := source.imp_left ((Commands.transcript h.route.activation h.route.session none h.commands
    (commands ++ ((receiveInput p s input).writes ++ batch.commands))).2.2.1 r)
  refine ⟨issued,?_⟩
  intro token op guarded
  rcases issued with ⟨u,v,actual⟩ | ⟨_,_,rfl⟩
  case inr => cases guarded
  rw [guarded] at actual
  exact Cmd.execute_checked _ _ _ _ _ (Commands.issued_guard _ _ _ u v _ token op actual)

/-- No inhabitant of the closed demo effect type can occupy either channel. -/
theorem display_footprint : Spec.display_footprint := by
  intro μ batch
  refine ⟨rfl,?_⟩
  intro o _
  constructor
  · exact Array.eq_empty_iff_forall_not_mem.mpr fun x _ => nomatch x.2
  · intro r _
    cases Commands.effect? r.request with
    | none => rfl
    | some x => exact nomatch x.2

end LeanGtk.Proofs

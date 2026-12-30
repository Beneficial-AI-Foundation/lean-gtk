import LeanGtk.Proofs.Stability.WindowBounds
import LeanGtk.Spec.Stability.ListBounds

/-! # Proofs for the lists of a program (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs

theorem focus_scope_size : Spec.focus_scope_size :=
  fun _ _ root accept => Focus.Scope.ofTree_size root accept

theorem subscription_total : Spec.subscription_total :=
  fun _ subs => ⟨Sub.length_total subs,fun _ => Sub.commands_total⟩

theorem blocked_slots_bounded : Spec.blocked_slots_bounded :=
  fun _ _ timers now subs => ⟨Host.reconcile_blocked timers now subs,(Host.reconcile timers now subs).1.bounded⟩

theorem window_lists_bounded : Spec.window_lists_bounded := by
  intro σ μ ε ρ lim s t reports opened run live m runtime
  have fits := (X11.Multi.Kept.run_within opened run).fits live runtime
  exact ⟨fits.messages,fits.subscriptions⟩

theorem native_lists_bounded : Spec.native_lists_bounded := by
  intro σ μ ε ρ lim p rt waiting left h
  have fits := native_fits h rfl
  exact ⟨fits.messages,fits.subscriptions⟩

theorem embed_lists_bounded : Spec.embed_lists_bounded := by
  intro σ μ ε ρ lim p cfg model commands s log calls live began
  have fits := calls.fits began live
  exact ⟨fits.messages,fits.subscriptions⟩

theorem headless_lists_bounded : Spec.headless_lists_bounded :=
  fun _ _ _ _ _ _ => ⟨fun _ _ m calls live => (calls.fits m rfl live).subscriptions,fun r calls live =>
    have fits := calls.fits r rfl live
    ⟨fits.messages,fits.subscriptions⟩⟩

theorem window_roster_bounded : Spec.window_roster_bounded := by
  intro σ μ ε ρ lim profile p mode m entries run
  have all : ∃ cfg serialize, Windows.History.Run profile p cfg mode serialize m entries := by
    rcases run with run | ⟨_,recorded⟩
    · exact run
    · cases recorded with
      | running run => exact ⟨_,_,run⟩
  obtain ⟨_,_,run⟩ := all
  have h := run.listed
  exact ⟨h.declared,h.roster,h.windows,h.todo,h.added,h.reopen,h.pointed,fun _ w _ => w.host.queue.bounded⟩

theorem menu_rows_bounded : Spec.menu_rows_bounded := by
  intro μ lim s
  obtain ⟨count,small,messages⟩ := s.small
  exact ⟨count,fun g mem => ⟨(small g mem).headings,(small g mem).rows,(small g mem).bytes⟩,messages⟩

end LeanGtk.Proofs

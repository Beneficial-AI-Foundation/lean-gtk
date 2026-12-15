import LeanGtk.Spec.Security.PortalDispatch

/-! # Provenance of portal decisions and write retries (Plan.md §4.11 C-1) -/

namespace LeanGtk.Proofs
open Portal.Dispatch

/-- Only the payload rebuilt under the current window's activation gate
can reach the pump as a portal method. -/
theorem portal_emit : Spec.portal_emit := by
  intro σ μ ε lim s windows now d ok
  obtain ⟨j,w,r,tag,hj,hw,hp,matchRule,methodCall,job,first⟩ := s.emitted windows now d ok
  obtain ⟨decision,checked,payload⟩ := Portal.Commands.prepare_ok _ _ _ _ _ hp
  obtain ⟨cmd,accepted⟩ := Cmd.execute_checked _ _ _ _ _ checked
  exact ⟨j,w,r,tag,hj,hw,cmd,decision,payload,matchRule,methodCall,job,first,accepted⟩

private theorem recorded {lim : Limits} {token : UserActivation} {t : Instant}
    (history : List Action) (h : (replay lim history).Recorded token t) :
    Mint lim history token t := by
  suffices aux : ∀ rev : List Action, (replay lim rev.reverse).Recorded token t →
      Mint lim rev.reverse token t by
    simpa using aux history.reverse (by simpa using h)
  intro rev
  induction rev with
  | nil => exact fun hh => absurd hh (Activation.State.initial_empty token t)
  | cons a rev ih =>
    rw [List.reverse_cons]
    intro hr
    have step : (advance lim (replay lim rev.reverse) a).Recorded token t := by
      simpa only [replay,List.foldl_append,List.foldl_cons,List.foldl_nil] using hr
    have prior (old : (replay lim rev.reverse).Recorded token t) :
        Mint lim (rev.reverse ++ [a]) token t := by
      obtain ⟨pre,e,post,eq,mint⟩ := ih old
      exact ⟨pre,e,post ++ [a],by rw [eq,List.append_assoc]; rfl,mint⟩
    cases a with
    | reserve n => exact prior step
    | clock n => exact prior (Activation.State.tick_recorded _ lim n step)
    | input e =>
      rcases Activation.State.observe_recorded _ e step with old | ⟨genuine,minted,time⟩
      · exact prior old
      · exact ⟨rev.reverse,e,[],rfl,genuine,minted,time.symm⟩

/-- A fresh retry check recovers a gesture in this exact window's trace,
even when the last transport attempt predates expiry. -/
theorem portal_first_byte : Spec.portal_first_byte := by
  intro σ μ ε lim s windows now ok
  obtain ⟨j,w,r,hj,hw,hp,rule⟩ := s.rechecked windows now ok
  refine ⟨j,w,r,hj,hw,hp,rule,?_⟩
  intro history trace
  have checked := (Portal.Commands.prepare_ok _ _ _ _ _ hp).2.1
  have accepted := (Cmd.execute_checked _ _ _ _ _ checked).2
  obtain ⟨t,record,start,deadline⟩ := (Activation.State.accepts_iff _ _ _).mp accepted
  have original := Activation.State.tick_recorded w.host.route.activation lim
    (max now windows.global.clock.now) record
  rw [trace] at original
  exact ⟨t,recorded history original,start,deadline,
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) deadline⟩

end LeanGtk.Proofs

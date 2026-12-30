import LeanGtk.Spec.Security.ScopedLedger

/-! # Proofs: the activation ledgers of the default restricted launch (Plan.md §4.11 C-1, C-5)

A history of such an application is one for which `History.Calls` holds (`Scoped.Trail.calls`), and the rest is
proved for `Calls`, once for every launch. -/

namespace LeanGtk.Proofs
open Windows Windows.Restricted WindowRoster

/-- Each accepted token has its event in the input and in the report of one call (C-1). -/
theorem scoped_ledger_replay : Spec.scoped_ledger_replay := by
  intro σ μ ε ρ lim profile p cfg config mode m entries trail calls
  have run := trail.calls
  refine ⟨run.fresh.replayed,?_⟩
  intro o w stored
  have hit : History.ledger? m o = some w.host.route.activation := by
    rw [History.ledger?,stored]
    rfl
  refine ⟨run.ledger_eq hit,run.fresh.stored o _ hit,?_⟩
  intro token
  rw [run.accepts_iff_validated hit]
  constructor
  · rintro ⟨t,valid,lo,hi⟩
    obtain ⟨pos,issue⟩ := History.mint_position_by valid.mint
    exact ⟨t,valid,lo,hi,pos,issue,run.issued_event issue⟩
  · rintro ⟨t,valid,lo,hi,_⟩
    exact ⟨t,valid,lo,hi⟩

/-- Two prefixes of one history can differ only in the calls after the event (C-1). -/
theorem scoped_serial_unique : Spec.scoped_serial_unique := by
  intro σ μ ε ρ lim profile p cfg config mode m entries trail calls
  have run := trail.calls
  constructor
  · intro o token t hit
    exact ⟨run.minted_below hit,History.mint_position_by hit⟩
  intro left right lp rp o q a b t u pos other first second eq
  obtain ⟨addr,tok,time,before,call,l,e,r⟩ := run.unique_prefix lp rp first second eq
  exact ⟨addr,tok,time,before,call,l,e,r,by unfold History.Position.eventIndex; rw [l]⟩

/-- The host has no step that touches a ledger (C-1). -/
theorem scoped_host_ledgers : Spec.scoped_host_ledgers := by
  intro σ μ ε ρ lim profile p cfg config mode m entries trail same
  have next {entries : List (History.Entry σ μ ε ρ lim)} {m : Machine σ μ ε ρ lim} {e : History.Entry σ μ ε ρ lim}
      (prior : e.prior = some m) (last : ∀ x, entries.getLast? = some x → same x.result m)
      (old : ∀ pre (a b : History.Entry σ μ ε ρ lim), pre ++ [a,b] <+: entries →
        ∃ prior, b.prior = some prior ∧ same a.result prior) :
      ∀ pre (a b : History.Entry σ μ ε ρ lim), pre ++ [a,b] <+: entries ++ [e] →
        ∃ prior, b.prior = some prior ∧ same a.result prior := by
    intro pre a b sub
    rw [show pre ++ [a,b] = (pre ++ [a]) ++ [b] by simp,List.prefix_concat_iff,List.append_singleton_inj] at sub
    rcases sub with ⟨rfl,rfl⟩ | sub
    · exact ⟨m,prior,last a (by simp)⟩
    · exact old pre a b (by simpa using sub)
  have self (m : Machine σ μ ε ρ lim) : same m m := ⟨rfl,rfl,rfl,fun _ => rfl⟩
  induction trail with
  | start _ =>
    refine ⟨fun last eq => by cases eq; exact self _,fun pre a b sub => ?_,by simp⟩
    have := sub.length_le
    simp at this
  | step _ _ ih | resume _ _ ih =>
    refine ⟨fun last eq => by simp at eq; subst eq; exact self _,next rfl ih.1 ih.2.1,fun e mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · exact ih.2.2 e old
    · cases List.mem_singleton.mp new; exact fun _ eq => nomatch eq
  | host _ keeps _ _ ih =>
    refine ⟨fun last eq => ?_,ih.2⟩
    obtain ⟨a,b,c,d⟩ := ih.1 last eq
    exact ⟨keeps.serial.trans a,keeps.clock.trans b,keeps.roster.trans c,fun o => (keeps.ledgers o).trans (d o)⟩
  | interrupt _ change ih =>
    refine ⟨fun last eq => by simp at eq; subst eq; exact self _,next rfl ih.1 ih.2.1,fun e mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · exact ih.2.2 e old
    · cases List.mem_singleton.mp new
      intro _ eq
      cases eq
      exact ⟨⟨_,rfl⟩,_,rfl,change.keeps⟩

/-- Cut the history at its last selected call (C-1). -/
theorem scoped_history_prefix : Spec.scoped_history_prefix := by
  intro σ μ ε ρ lim profile p cfg config mode m entries trail pre last sub
  suffices t : Scoped.Trail profile p cfg config mode last.result (pre ++ [last]) from ⟨t,t.calls.fresh⟩
  induction trail with
  | @start m out ok =>
    change pre ++ [last] <+: [] ++ [⟨none,.start out,m⟩] at sub
    rw [List.prefix_concat_iff,List.append_singleton_inj] at sub
    rcases sub with ⟨rfl,rfl⟩ | short
    · exact .start ok
    · simp at short
  | step prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at sub
    rcases sub with ⟨rfl,rfl⟩ | short
    · exact .step prior ok
    · exact ih short
  | resume prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at sub
    rcases sub with ⟨rfl,rfl⟩ | short
    · exact .resume prior ok
    · exact ih short
  | host _ _ _ _ ih => exact ih sub
  | interrupt prior change ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at sub
    rcases sub with ⟨rfl,rfl⟩ | short
    · exact .interrupt prior change
    · exact ih short

/-- The token keeps its window and its deadline (C-1). -/
theorem scoped_mint_scope : Spec.scoped_mint_scope := by
  intro σ μ ε ρ lim profile p cfg config mode m entries trail earlier sub o token t pos issue target w stored
  obtain ⟨tail,rfl⟩ := sub
  have hit : History.ledger? m target = some w.host.route.activation := by
    rw [History.ledger?,stored]
    rfl
  rw [trail.calls.ledger_eq hit]
  exact trail.calls.mint_scope (issue.append tail).mint target

/-- The commands of such an application have no read class, so an answer from outside is refused before anything else
(C-1, C-5). -/
theorem scoped_paste_input : Spec.scoped_paste_input := by
  intro σ μ ε ρ lim profile p mode m o ticket text
  unfold Scoped.stepMachine
  split
  · simp [Restricted.stepMachine,Restricted.step,pasteDenied,Scoped.commands_granted,throw,throwThe,
      MonadExceptOf.throw,bind,Except.bind]
  · rw [Scoped.direct_denied]
    rfl

end LeanGtk.Proofs

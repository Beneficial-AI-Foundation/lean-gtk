import LeanGtk.Spec.Security.ActivationHistory

/-! # Projection and the host history gap (Plan.md §4.11 C-1, §4.7 V-10) -/

namespace LeanGtk.Proofs
open Windows WindowRoster

private theorem hostFields {σ μ ε ρ : Type} {lim : Limits}
    {m next : Machine σ μ ε ρ lim} {change : History.Change μ lim}
    (h : History.Between m change next) :
    next.state.model = m.state.model ∧ next.state.declared = m.state.declared ∧
    next.state.cfg.context.scale = m.state.cfg.context.scale ∧ next.waiting = m.waiting ∧
    (next.clipboard = m.clipboard ∨ next.clipboard = none) := by
  cases h with
  | clipboard ok =>
    obtain ⟨_,eq,wait,slot⟩ := completeClipboard_ok ok
    rw [eq]
    exact ⟨rfl,rfl,rfl,wait,.inr slot⟩
  | paste ok =>
    obtain ⟨_,eq,wait,_,slot,_⟩ := completePaste_ok ok
    rw [eq]
    exact ⟨rfl,rfl,rfl,wait,.inr slot⟩
  | drop ok =>
    obtain ⟨_,targets,msg,found,delivered,_⟩ := Machine.fileDrop_queued _ _ _ _ ok
    simp [Machine.fileDrop,found,delivered] at ok
    subst next
    exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  | drive | interrupt => exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  | discard => exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩

private theorem noSlot {α : Type} {a b : Option α} (h : b = a ∨ b = none) :
    (if a = none then b.toList else []) = [] := by
  rcases h with h | h <;> rw [h] <;> cases a <;> simp

/-- Ordinary histories preserve all three transcripts of the older run (V-10, C-1). -/
theorem window_history_projection : Spec.window_history_projection := by
  intro σ μ ε ρ lim p cfg mode serialize m entries run
  induction run with
  | start ok =>
    simp [History.Entry.report?,History.Entry.slots]
    exact .start (cfg := cfg) (serialize := serialize) ok
  | @step m entries i next out _ ok ih =>
    simp [History.Entry.report?,History.Entry.slots]
    simpa using Windows.Run.step (input := i) ih ok
  | @resume m entries next out _ ok ih =>
    have turn := Windows.Run.resume ih
    change Windows.resume p m mode = (next,out) at ok
    rw [ok] at turn
    simpa [History.Entry.report?,History.Entry.slots] using turn
  | host _ ok ih =>
    obtain ⟨model,declared,scale,wait,slot⟩ := hostFields ok
    simpa [History.Entry.report?,History.Entry.slots,List.filterMap_cons,noSlot slot] using
      Windows.Run.host ih model declared scale wait slot
  | @rejected m entries failure _ _ ih =>
    have slots := noSlot (a := m.clipboard) (b := m.clipboard) (.inl rfl)
    simpa [History.Entry.report?,History.Entry.slots,List.filterMap_cons,slots] using ih

/-- Host-only changes cannot mint, advance time or change a lifetime (C-1). -/
theorem window_host_ledgers : Spec.window_host_ledgers := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run
  induction run with
  | start ok => simp
  | step _ _ ih | resume _ _ ih | rejected _ _ ih =>
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ih e earlier
    · obtain rfl := List.mem_singleton.mp last
      simp
  | host _ ok ih =>
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ih e earlier
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨fun _ _ => ⟨_,rfl,ok.keeps⟩,fun _ eq => nomatch eq⟩

/-- The old host rule permits a fresh accepted token without an input (C-1). -/
theorem window_host_counterexample : Spec.window_host_counterexample := by
  intro σ μ ε ρ lim p cfg mode serialize m entries run o w found chosen edited next
  have old := window_history_projection p cfg mode serialize m entries run
  obtain ⟨issued,tok,mint,_,_,accepted⟩ := w.host.route.activation.choose_minted lim .mouse rfl
  have stored : History.ledger? next o = some chosen.1 := by
    simp only [History.ledger?,next,Std.HashMap.getElem?_insert_self,Option.map_some]
    rfl
  have changed : History.ledger? next o ≠ History.ledger? m o := by
    rw [stored,History.ledger?,found,Option.map_some]
    intro eq
    have same := congrArg Activation.State.issued (Option.some.inj eq)
    change (w.host.route.activation.choose .mouse).1.issued = w.host.route.activation.issued at same
    rw [issued] at same
    exact Nat.succ_ne_self _ same
  exact ⟨⟨tok,mint,accepted⟩,stored,changed,.host old rfl rfl rfl rfl (.inl rfl),
    fun _ h => changed (h.keeps.2.2.2 o)⟩

/-- Cut the actual run at the last selected call, then apply freshness there. -/
theorem window_history_prefix : Spec.window_history_prefix := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run pre last h
  suffices r : History.Run profile p cfg mode serialize last.result (pre ++ [last]) from
    ⟨r,r.fresh⟩
  induction run with
  | @start m out ok =>
    change pre ++ [last] <+: [] ++ [⟨none,.start out,m⟩] at h
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .start ok
    · simp at short
  | step prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .step prior ok
    · exact ih short
  | resume prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .resume prior ok
    · exact ih short
  | host prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .host prior ok
    · exact ih short
  | rejected prior ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .rejected prior ok
    · exact ih short

/-- Locate each accepted mint in the concrete input and output of its call. -/
theorem live_ledger_replay : Spec.live_ledger_replay := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run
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
    obtain ⟨pos,issue⟩ := History.mint_position valid.mint
    exact ⟨t,valid,lo,hi,pos,issue,run.issued_event issue⟩
  · rintro ⟨t,valid,lo,hi,_⟩
    exact ⟨t,valid,lo,hi⟩

/-- Positions across prefixes may differ in their future calls only. -/
theorem serial_unique_across_windows : Spec.serial_unique_across_windows := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run
  constructor
  · intro o token t hit
    exact ⟨run.minted_below hit,History.mint_position hit⟩
  intro left right lp rp o q a b t u pos other first second eq
  obtain ⟨addr,tok,time,before,call,l,e,r⟩ := run.unique_prefix lp rp first second eq
  exact ⟨addr,tok,time,before,call,l,e,r,by unfold History.Position.eventIndex; rw [l]⟩

/-- Extend the issuing prefix to compare against the current stored target. -/
theorem window_mint_scope : Spec.window_mint_scope := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run earlier sub
  intro o token t pos issue target w stored
  obtain ⟨tail,rfl⟩ := sub
  rw [run.stored_activation stored]
  exact run.mint_scope (issue.append tail).mint target

end LeanGtk.Proofs

import LeanGtk.Spec.Correctness.HostInput

/-! # Native host transactions (Plan.md §3.3, §4.1 S-7, §4.7 V-2/V-5/V-9, §4.11 C-1) -/

namespace LeanGtk.Proofs

/-- The exact partition survives admission followed by one bounded drain. -/
theorem host_retry : Spec.host_retry := by
  intro σ μ ε ρ lim p model cfg s xs
  have h := Host.partition s xs
  let o := Host.offer s xs
  exact ⟨h.1,h.2,(Host.drain_order o.state).2,(Host.drain o.state).state.queue.bounded,
    Host.retry_preserves s xs⟩

/-- The host installs both secure hooks before routing. -/
theorem host_native : Spec.host_native := by
  intro μ lim cfg subs s e
  exact Host.native_state cfg subs s e

/-- Dispatch binds metadata at the handler. Projection and filtering preserve
the exact order and pairing without comparing application messages. -/
theorem host_transactions : Spec.host_transactions := by
  intro μ lim
  refine ⟨fun t m b s c ok tap => EventDispatch.tap_animation t m ok tap b s c,?_⟩
  intro p
  refine ⟨p.transaction_messages,?_⟩
  unfold Host.Portion.transactions
  generalize p.items.toList = entries
  induction entries with
  | nil => rfl
  | cons x xs ih =>
    cases live : Commands.live p.state.route.session x.owner <;>
      simp [Host.Pending.deliver,live] at ih ⊢ <;> exact ih

/-- Replay is stable under arbitrary host inputs and presentation. -/
theorem host_activation : Spec.host_activation := by
  intro σ μ ε ρ lim p model cfg s e history h
  exact ⟨Host.replay_input p model cfg s e history h,fun root _ => Host.present_activation cfg _ s root⟩

/-- Check the exact new session at both cancellation and consumption. -/
theorem host_tasks : Spec.host_tasks := by
  intro μ lim cfg subs s root fresh
  have h := Host.present_tasks (fresh := fresh) cfg subs s root
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro m hm
  have live := Host.message_live _ m hm
  rw [h.1] at live
  exact live

/-- Timer refresh preserves deadlines and idle state does not poll. -/
theorem host_idle : Spec.host_idle := by
  intro μ lim cfg subs s
  refine ⟨Host.due_limit s.commands.timers,?_,Host.idle cfg subs s⟩
  intro t i d m slot sub
  simp [Host.retain,slot,sub]

end LeanGtk.Proofs

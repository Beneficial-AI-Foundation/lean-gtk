import LeanGtk.Spec.Privacy.Capabilities

/-! # Restricted startup proofs (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1b) -/

namespace LeanGtk.Proofs
open Windows Windows.Restricted

variable {σ μ ε ρ : Type} {lim : Limits} {cfg : Profile}

-- Window dispatch uses the window itself as owner, without a scoped job key.
private theorem issue_class (a : Activation.State) (session : Lifecycle.Session μ)
    (u v : Commands.State μ lim) (cmd : Cmd μ ε) (r : Commands.Request μ ε)
    (h : Commands.issue a session none u cmd = some (v,r)) :
    Capability.request r = none ∨ Capability.request r = some (Capability.command cmd) := by
  cases cmd with
  | task job =>
    change (if h : u.jobs.length < lim.eventQueue then
      some ({u with
        nextTask := u.nextTask + 1,jobs := ⟨u.nextTask,none⟩ :: u.jobs,
        jobsBound := Nat.succ_le_of_lt h},Commands.Request.task u.nextTask job) else none) =
      some (v,r) at h
    split at h <;> cases h
    exact .inr rfl
  | after d msg =>
    change (match u.timers.after a.now d msg with
      | (timers,none) => some ({u with timers},Commands.Request.scheduled (a.now+d))
      | (_,some _) => none) = some (v,r) at h
    split at h <;> cases h
    exact .inr rfl
  | openDialog token request =>
    cases allowed : a.accepts lim token <;> cases valid : request.validTypes <;>
      simp only [Commands.issue,Cmd.check,Cmd.execute,DialogRequest.checkTypes,valid,allowed,
        Bool.false_eq_true,↓reduceIte] at h <;>
      cases h <;> first | exact .inl rfl | exact .inr rfl
  | clipboardWrite token _ | openURI token _ | notify token _ | removeNotification token _
  | startDrag token _ =>
    cases allowed : a.accepts lim token <;>
      simp only [Commands.issue,Cmd.check,Cmd.execute,allowed,Bool.false_eq_true,↓reduceIte] at h <;>
      cases h <;> first | exact .inl rfl | exact .inr rfl
  | _ =>
    simp only [Commands.issue,Cmd.check,Cmd.execute] at h
    try split at h
    all_goals cases h <;> exact .inr rfl

private theorem allowed_rules (cfg : Profile) (lim : Limits) :
    Rules cfg lim (Spec.Allowed (μ := μ) (ε := ε) cfg) := by
  constructor
  · intro e c h
    contradiction
  · intro grant ticket c h
    cases h
    exact grant
  · intro judge x auth grant c h
    change Capability.request x.2.request = some c at h
    rcases auth with ⟨r,_,u,v,ok⟩ | ⟨id,e,cmd,op⟩ | ⟨cmd,op⟩ | ⟨e,op⟩
    · rcases issue_class _ _ _ _ _ _ ok with eq | eq
      · rw [eq] at h; contradiction
      · rw [eq] at h
        cases h
        exact grant
    · rw [cmd] at grant
      rw [op] at h
      cases h
      exact grant
    · rw [cmd] at grant
      rw [op] at h
      cases h
      exact grant
    · rw [op] at h
      contradiction

private theorem channels (cfg : Profile) (out : Windows.Output μ ε)
    (task : out.cancelTasks.isEmpty = false → Capability.task ∈ cfg.policy.grants) :
    ∀ c ∈ (Capability.windows out).channels, c ∈ cfg.policy.grants := by
  intro c hc
  change c ∈ (if (!out.frames.isEmpty || !out.added.isEmpty || !out.removed.isEmpty ||
      !out.pointers.isEmpty) then [Capability.display] else []) ++
    (if !out.cancelTasks.isEmpty then [Capability.task] else []) ++
    (if (out.plan.frame || out.plan.wakeAt.isSome) then [Capability.scheduling] else []) ++
    (if out.exit.isSome then [Capability.shutdown] else []) at hc
  simp only [List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  · split at h <;> simp at h
    exact h.symm ▸ cfg.display
  · split at h <;> simp at h
    rename_i present
    exact h.symm ▸ task (by simpa using present)
  · split at h <;> simp at h
    exact h.symm ▸ cfg.scheduling
  · split at h <;> simp at h
    exact h.symm ▸ cfg.shutdown

/-- Preservation for any restricted budget with an authorized incoming slot. -/
theorem resume_allowed (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (mode : Runtime.Mode μ)
    (slot : ∀ x ∈ s.machine.clipboard, Spec.Allowed cfg x.2) :
    let b := Restricted.resume p s mode
    Spec.HandoffAllowed cfg b.1.machine b.2 := by
  obtain ⟨h,cancels⟩ := resume_carries (allowed_rules cfg lim) p s mode slot
  exact ⟨h,channels _ _ cancels,fun _ _ => cfg.display⟩

/-- Task cancellation has an independent grant check at release. -/
theorem profile_cancellations : Spec.profile_cancellations := by
  intro μ ε cfg out
  by_cases h : Capability.task ∈ cfg.policy.grants <;> simp [release,h]

/-- Backend continuation is the same restricted budget. -/
theorem profile_resume_allowed : Spec.profile_resume_allowed := by
  intro σ μ ε ρ lim cfg p m mode slot
  obtain ⟨s,same,eq⟩ := resumeMachine_session cfg p m mode
  rw [eq]
  exact resume_allowed p s mode (by rw [same]; exact slot)

/-- Initial commands, serialized clipboard slot and publication channels. -/
theorem profile_start_allowed : Spec.profile_start_allowed := by
  intro σ μ ε ρ lim cfg p settings mode serialize s out ok
  obtain ⟨initial,empty,eq⟩ := start_resume ok
  have h := resume_allowed p initial mode (by simp [empty])
  rw [← eq] at h
  exact h

/-- The binding installed before display discovery uses checked startup. -/
theorem x11_profile_start_allowed : Spec.x11_profile_start_allowed := by
  intro σ μ ε ρ lim cfg p config name data mode now s out ok
  obtain ⟨fixed,profile,rt,pending,empty⟩ := X11.Multi.startRestricted_profile ok
  refine ⟨fixed,profile,rt,pending,empty,?_⟩
  intro t settings m first same launch
  rw [same] at launch
  obtain ⟨session,start,rfl⟩ := fixed.launch launch
  exact profile_start_allowed _ _ _ _ _ _ _ _ _ _ _ _ start

end LeanGtk.Proofs

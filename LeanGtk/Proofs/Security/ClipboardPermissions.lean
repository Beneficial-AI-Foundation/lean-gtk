import LeanGtk.Spec.Security.ClipboardPermissions

/-! # Serialized field replies (Plan.md §4.11 C-1, C-5, review/PLAN.md §2b) -/

namespace LeanGtk.Proofs
open Windows Windows.Restricted

variable {σ μ ε ρ : Type} {lim : Limits} {profile : Option Profile}
  {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ}
  {m t : Machine σ μ ε ρ lim}

private theorem proceeding (profile : Option Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    (History.proceed profile p m mode).1.serializeClipboard = m.serializeClipboard := by
  cases profile with
  | none => exact (History.resume_serialization p m mode).1
  | some policy => exact (History.resume_serialization p m mode).2 policy

private theorem outside {change : History.Change μ lim} (done : History.Between m change t) :
    t.serializeClipboard = m.serializeClipboard := by
  cases done with
  | clipboard h => exact History.clipboard_serialization h
  | paste h => exact History.paste_serialization h
  | @drop o d _ h =>
    cases has : m.fileTargets o with
    | none => simp [Machine.fileDrop,has] at h
    | some targets =>
      cases sent : targets.deliver d <;> simp [Machine.fileDrop,has,sent] at h
      subst t
      rfl
  | drive | interrupt | discard => rfl

private theorem channel {entries} {serialized : Bool}
    (run : History.Run profile p cfg mode serialized m entries) :
    m.serializeClipboard = serialized := by
  induction run with
  | start ok =>
    rw [History.launch_seed] at ok
    cases seed : History.seed p cfg serialized with
    | error => rw [seed] at ok; contradiction
    | ok u =>
      rw [seed] at ok
      have kept := proceeding profile p u mode
      simp only [Except.map] at ok
      rw [Except.ok.inj ok] at kept
      exact kept.trans (History.seed_commands seed).2.1
  | step prior ok ih =>
    obtain ⟨_,u,_,_,accepted,continued,_⟩ := History.advance_accepted ok
    have keep := proceeding profile p u mode
    rw [continued] at keep
    exact keep.trans ((accept_admitted accepted).serialization.trans ih)
  | @resume before _ _ _ prior ok ih =>
    have keep := proceeding profile p before mode
    rw [ok] at keep
    exact keep.trans ih
  | host prior ok ih => exact (outside ok).trans ih
  | rejected _ _ ih => exact ih

private theorem advance_error (profile : Option Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) (o : WindowRoster.Owner)
    (ticket : Nat) (text : String) (fixed : m.serializeClipboard = true) :
    ∃ error, History.advance profile p m (.pasted o ticket text) mode = .error error := by
  cases ok : History.advance profile p m (.pasted o ticket text) mode with
  | error why => exact ⟨why,rfl⟩
  | ok pair =>
    obtain ⟨next,out⟩ := pair
    obtain ⟨_,_,_,_,accepted,_⟩ := History.advance_accepted ok
    obtain ⟨_,rejected⟩ := History.serialized_reject m o ticket text fixed
    rw [rejected] at accepted
    contradiction

/-- No accepted window transition changes the channel selected at launch. -/
theorem serialized_paste_input : Spec.serialized_paste_input := by
  intro σ μ ε ρ lim profile p cfg mode m entries run
  have fixed := channel run
  refine ⟨fixed,fun o ticket text => ⟨History.serialized_reject m o ticket text fixed,
    advance_error profile p m mode o ticket text fixed,?_⟩⟩
  intro policy s same
  subst m
  obtain ⟨err,reject⟩ := History.serialized_reject s.machine o ticket text fixed
  simp only [Restricted.step,reject,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals exact ⟨_,rfl⟩

/-- Nonserialized live answers retain the ordinary admission path. -/
theorem direct_paste_admission : Spec.direct_paste_admission := by
  intro σ μ ε ρ lim
  exact History.direct_accept

/-- Exact release, suppression of callbacks and cleanup on the authorized path. -/
theorem serialized_paste_slot : Spec.serialized_paste_slot := by
  intro σ μ ε ρ lim cfg s owner r ticket msg text fixed idle slot field free
  obtain ⟨cmd,request⟩ := r
  change request = _ at field
  subst request
  have cancel : s.machine.completePaste owner none = .ok free := by
    simp [Machine.completePaste,Machine.completeClipboard,slot,Commands.Request.ticket?,idle,
      bind,Except.bind,pure,Except.pure,free]
  have mapped (answer : Option String) :
      (s.completePaste owner answer).map Session.machine = s.machine.completePaste owner
        (if Capability.fieldPaste ∈ cfg.policy.grants then answer else none) := by
    simp only [Session.completePaste,bind,Except.bind,pure,Except.pure]
    cases s.machine.completePaste owner (if Capability.fieldPaste ∈ cfg.policy.grants then answer else none) <;> rfl
  refine ⟨?_,?_,fun p mode late => advance_error (some cfg) p free mode owner ticket late fixed,
    fun o answer => ?_,?_⟩
  · simp [Session.completeClipboard,Machine.completeClipboard,slot,idle,bind,Except.bind,
      pure,Except.pure,free,Except.map]
  · simp [mapped,cancel]
  · exact ⟨.invalidArgument "unexpected paste completion",rfl⟩
  · rw [mapped]
    by_cases grant : Capability.fieldPaste ∈ cfg.policy.grants
    · simp only [grant,↓reduceIte,true_and]
      exact History.field_slot _ _ _ _ text idle slot rfl
    · simp [grant,cancel]

end LeanGtk.Proofs

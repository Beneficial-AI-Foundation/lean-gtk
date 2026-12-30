import LeanGtk.Spec.Privacy.LoginChannels
import LeanGtk.Proofs.Privacy.Capabilities

/-! # The channels of the sign-in program (Plan.md §4.9 X-6, §4.11 C-2, C-5) -/

namespace LeanGtk.Proofs

open Windows LoginObserver

/-- By definition of the program. -/
theorem login_no_commands : Spec.login_no_commands :=
  fun _ _ => ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

private theorem allowed_shown {μ ε : Type} {r : Commands.Receipt μ ε} (h : Spec.Allowed Login.profile r) (kind : Capability) :
    Request.of r.request ≠ .other kind := by
  obtain ⟨c,q⟩ := r
  have no (k : Capability) (out : k ∉ Login.profile.policy.grants) (eq : Capability.request q = some k) : False :=
    out (h k eq)
  cases q with
  | app => exact (no .appEffect (by decide) rfl).elim
  | task => exact (no .task (by decide) rfl).elim
  | clipboardRead => exact (no .clipboardRead (by decide) rfl).elim
  | announce => exact (no .announcement (by decide) rfl).elim
  | privileged t op =>
    cases op
    · exact (no .clipboardWrite (by decide) rfl).elim
    · exact (no .openURI (by decide) rfl).elim
    · exact (no .notification (by decide) rfl).elim
    · exact (no .notification (by decide) rfl).elim
    · exact (no .dialog (by decide) rfl).elim
    · exact (no .dragDrop (by decide) rfl).elim
  | _ => simp [Request.of]

/-- Every budget is one of the restricted runtime, which releases only granted classes. A change by the host
empties the slot or leaves it. -/
theorem login_channels : Spec.login_channels := by
  intro lim account check cfg mode serialize m entries run
  -- One output with the machine after it.
  have shown {next : Machine Login.Model Login.Msg Empty Unit lim} {out} (h : Spec.HandoffAllowed Login.profile next out)
      (call : Call) : (∀ x ∈ (look call out next).records, ∀ kind, x.2 ≠ .other kind) ∧
        (∀ x ∈ (look call out next).slot, ∀ kind, x.2 ≠ .other kind) ∧ (look call out next).cancelled = [] := by
    refine ⟨fun x mem kind => ?_,fun x mem kind => ?_,?_⟩
    · simp only [look,requests,List.mem_map] at mem
      obtain ⟨y,mem,rfl⟩ := mem
      exact allowed_shown (h.1.2 y mem) kind
    · cases slot : next.clipboard with
      | none => simp [look,requests,slot] at mem
      | some y =>
        simp only [look,requests,slot,Option.toList_some,List.map_cons,List.map_nil,List.head?_cons,
          Option.mem_def,Option.some.injEq] at mem
        subst mem
        exact allowed_shown (h.1.1 y (by simp [slot])) kind
    · have none' : out.cancelTasks.isEmpty = true := by
        cases empty : out.cancelTasks.isEmpty with
        | true => rfl
        | false =>
          refine absurd (h.2.1 .task ?_) (by decide)
          change Capability.task ∈ (if _ then _ else _) ++ (if !out.cancelTasks.isEmpty then [Capability.task] else []) ++ _ ++ _
          simp [empty]
      simpa [look] using none'
  have silent {next : Machine Login.Model Login.Msg Empty Unit lim} (slot : ∀ x ∈ next.clipboard, Spec.Allowed Login.profile x.2) :
      Spec.HandoffAllowed Login.profile next ({} : Windows.Output Login.Msg Empty) :=
    ⟨⟨slot,by simp⟩,fun c h => absurd (show c ∈ ([] : List Capability) from h) (by simp),by simp⟩
  suffices (∀ x ∈ m.clipboard, Spec.Allowed Login.profile x.2) ∧ ∀ e ∈ entries,
      (∀ x ∈ (observe e).records, ∀ kind, x.2 ≠ .other kind) ∧
      (∀ x ∈ (observe e).slot, ∀ kind, x.2 ≠ .other kind) ∧ (observe e).cancelled = [] from this.2
  have more {entries : List (History.Entry Login.Model Login.Msg Empty Unit lim)} {e}
      (old : ∀ e ∈ entries, (∀ x ∈ (observe e).records, ∀ kind, x.2 ≠ .other kind) ∧
        (∀ x ∈ (observe e).slot, ∀ kind, x.2 ≠ .other kind) ∧ (observe e).cancelled = [])
      (new : (∀ x ∈ (observe e).records, ∀ kind, x.2 ≠ .other kind) ∧
        (∀ x ∈ (observe e).slot, ∀ kind, x.2 ≠ .other kind) ∧ (observe e).cancelled = []) :
      ∀ x ∈ entries ++ [e], (∀ y ∈ (observe x).records, ∀ kind, y.2 ≠ .other kind) ∧
        (∀ y ∈ (observe x).slot, ∀ kind, y.2 ≠ .other kind) ∧ (observe x).cancelled = [] := by
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact old x mem
    · cases List.mem_singleton.mp mem; exact new
  induction run with
  | start ok =>
    simp only [History.launch,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i session made
    cases ok
    have h := profile_start_allowed _ _ _ _ lim Login.profile _ cfg mode serialize _ _ made
    exact ⟨h.1.1,fun e mem => by cases List.mem_singleton.mp mem; exact shown h .start⟩
  | @step m entries i next out before ok ih =>
    obtain ⟨t,errors,a,_,slot,turned,rfl⟩ := Restricted.stepMachine_resume ok
    have h := profile_resume_allowed _ _ _ _ lim Login.profile (Login.program account check) t mode
      (by rw [slot]; exact ih.1)
    rw [turned] at h
    -- The errors of the admission change neither a request nor a channel.
    exact ⟨h.1.1,more ih.2 (shown (out := {a with errors := errors.toArray ++ a.errors}) h .step)⟩
  | @resume m entries next out before ok ih =>
    have h := profile_resume_allowed _ _ _ _ lim Login.profile (Login.program account check) m mode ih.1
    rw [show Restricted.resumeMachine Login.profile (Login.program account check) m mode = (next,out) from ok] at h
    exact ⟨h.1.1,more ih.2 (shown h .resume)⟩
  | @host m entries change next before moved ih =>
    have slot : ∀ x ∈ next.clipboard, Spec.Allowed Login.profile x.2 := by
      cases moved with
      | clipboard ok => simp [(completeClipboard_ok ok).2.2.2]
      | paste ok => simp [(completePaste_ok ok).2.2.2.2.1]
      | drop ok =>
        simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
        obtain ⟨_,_,_,_,rfl⟩ := ok
        exact ih.1
      | discard => simp
      | _ => exact ih.1
    exact ⟨slot,more ih.2 (shown (silent slot) .host)⟩
  | @rejected m entries failure before bad ih =>
    refine ⟨ih.1,more ih.2 ?_⟩
    cases failure <;> exact shown (silent ih.1) _

/-- Each field of the observation is the field of the output, or a map that loses nothing. -/
theorem login_observer_complete : Spec.login_observer_complete := by
  intro σ μ ε ρ lim c d a b m n same
  have fail := congrArg LoginObserver.failures same
  rw [look_failures,look_failures] at fail
  simp only [look,LoginObserver.mk.injEq] at same
  obtain ⟨_,processed,frames,trees,records,_,cancelled,added,removed,pointers,errors,refused,plan,exit,busy⟩ := same
  have sizes := congrArg List.length records
  simp only [requests,List.length_map,Array.length_toList] at sizes
  refine ⟨?_,added,removed,pointers,Array.toList_inj.mp cancelled,plan,exit,Array.toList_inj.mp errors,
    Array.toList_inj.mp refused,fail,processed,sizes,?_,busy,?_⟩
  · have one (f g : Windows.Frame) (h : Picture.of f = Picture.of g) : f = g := by
      obtain ⟨_,_,_,p,_⟩ := f
      obtain ⟨_,_,_,q,_⟩ := g
      simp only [Picture.of,Picture.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,h,rfl⟩ := h
      have := (List.map_inj_right (fun (x y : PresentOp) (h : (x.rect,x.format,x.bytes) = (y.rect,y.format,y.bytes)) => by
        cases x; cases y; simp only [Prod.mk.injEq] at h; simp [h])).mp h
      rw [Array.toList_inj.mp this]
    exact Array.toList_inj.mp ((List.map_inj_right one).mp frames)
  · intro x mem
    obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
    simp only [List.length_zip,Nat.lt_min] at lt
    rw [List.getElem_zip] at eq
    subst eq
    have at' := congrArg (·[i]?) records
    simp only [requests,List.getElem?_map,List.getElem?_eq_getElem lt.1,List.getElem?_eq_getElem lt.2,
      Option.map_some,Option.some.injEq,Prod.mk.injEq] at at'
    refine ⟨at'.1,?_⟩
    generalize a.records.toList[i].2.request = r at at' ⊢
    generalize b.records.toList[i].2.request = q at at' ⊢
    have eq := at'.2
    cases r <;> cases q <;> simp_all [Request.of]
  · have := congrArg (List.map Prod.fst) trees
    simpa [List.map_map,Function.comp_def] using this

/-- Neither field occurs in the observation, except for the number of messages. -/
theorem login_observer_trusted : Spec.login_observer_trusted := by
  intro σ μ ε ρ lim c out m events messages same
  simp only [look,same]

end LeanGtk.Proofs

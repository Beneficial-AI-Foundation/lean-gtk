import LeanGtk.Spec.Privacy.MultiFootprint

/-! # Closed native multi-window output (Plan.md §3.4, §4.11 C-0) -/

namespace LeanGtk.Proofs

/-- The driver's actual input type has exactly the reviewed fields. Both
extraction paths eliminate the uninhabited effect payload in pure apps. -/
theorem multi_display_footprint : Spec.multi_display_footprint := by
  refine ⟨?_,?_,?_⟩
  · intro μ ε batch
    refine ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,?_⟩
    intro o _
    exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩
  · intro σ μ ε ρ lim b wire write r t out work session poll fits ok claim done
    obtain ⟨_,frame,_,before,packet,inside,_⟩ :=
      X11.Multi.ClaimFrame.protected_suffix work session poll fits ok claim done
    rw [write.checked.1] at frame
    exact ⟨frame,before,packet,inside⟩
  · intro μ batch o _
    constructor
    · exact List.eq_nil_iff_forall_not_mem.mpr fun x _ => nomatch x.2.2
    · intro r _
      cases Commands.effect? r.2.request with
      | none => rfl
      | some x => exact nomatch x.2

open LeanGtk.Windows in
private theorem turn_footprint {σ μ ε ρ : Type} {lim : Limits} {mode : Runtime.Mode μ}
    {p : Program σ μ ε ρ} {m t next : Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (turn : Turn mode p t next out) (model : t.state.model = m.state.model)
    (waiting : t.waiting = m.waiting) :
    Spec.TurnFootprint mode p m next out (t.fieldWrites p) (t.asking p) := by
  refine ⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩,?_,?_,turn.refused⟩
  · obtain ⟨o,issued,asked,own,_,all,delivered,authentic,less,_⟩ := turn.commands
    rw [model,waiting] at all
    have sub : ∀ x ∈ out.records, x ∈ issued ∨ ∃ ticket, (x.1,ticket) ∈ t.asking p ∧ x.2 = .paste ticket := by
      intro x hx
      suffices x ∈ issued ++ asked.map fun x => (x.1,.paste x.2) by
        refine (List.mem_append.mp this).imp id fun h => ?_
        obtain ⟨y,mem,rfl⟩ := List.mem_map.mp h
        exact ⟨y.2,less.subset (List.mem_append_left _ mem),rfl⟩
      have hx := Array.mem_toList_iff.mpr hx
      rcases delivered with ⟨eq,_⟩ | ⟨_,_,_,_,same,eq,_⟩
      · exact eq ▸ hx
      · rw [same]
        rw [eq] at hx
        simp only [List.mem_append,List.mem_cons] at hx ⊢
        exact hx.imp id .inr
    have known : ∀ x ∈ issued, ((x.1,x.2.command) ∈ m.waiting ∨ x.1 = o ∧
        x.2.command ∈ (folded mode p m.state.model out.processed).commands) ∨
        x.1 = o ∧ x.2.command ∈ t.fieldWrites p := by
      intro x hx
      have : (x.1,x.2.command) ∈ issued.map (fun x => (x.1,x.2.command)) ++ next.waiting :=
        List.mem_append_left _ (List.mem_map_of_mem (f := fun x => (x.1,x.2.command)) hx)
      rw [all] at this
      rcases List.mem_append.mp this with h | h
      · exact .inl (.inl h)
      · obtain ⟨c,hc,eq⟩ := List.mem_map.mp h
        cases eq
        rcases List.mem_append.mp hc with hc | hc
        · exact .inr ⟨rfl,hc⟩
        · exact .inl (.inr ⟨rfl,hc⟩)
    refine ⟨o,own,fun x hx => (sub x hx).elim (fun h => (known x h).imp id .inl) (fun h => .inr (.inr h)),?_,?_⟩
    · intro x hx
      obtain ⟨r,hr,eq⟩ := List.mem_filterMap.mp hx
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp eq
      have hr := Array.mem_toList_iff.mp hr
      have hi : r ∈ issued := (sub r hr).resolve_right fun ⟨_,_,q⟩ => by rw [q] at hy; cases hy
      have cmd : r.2.command = .app y.2 := by
        rcases authentic r hi with ⟨_,_,u,v,ran⟩ | ⟨id,e,c,q⟩ | ⟨_,q⟩ | ⟨_,q⟩
        · have := (Commands.issued _ _ _ u v _ _ ran).2
          rw [hy] at this
          cases hc : r.2.command <;> rw [hc] at this <;> simp [Commands.appEffect] at this
          rw [this]
        · rw [q] at hy
          cases hy
          exact c
        all_goals
          rw [q] at hy
          contradiction
      rcases known r hi with own | ⟨_,field⟩
      · exact cmd ▸ own
      · obtain ⟨_,_,write⟩ := fieldWrites_only p t _ field
        rw [write] at cmd
        cases cmd
    · intro x hx
      obtain ⟨r,hr,eq⟩ := List.mem_filterMap.mp hx
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp eq
      have hr := Array.mem_toList_iff.mp hr
      have task : r.2.request = .task y.1 y.2 := by
        unfold Commands.task? at hy
        split at hy
        · rename_i id job q
          cases hy
          exact q
        · contradiction
      have hi : r ∈ issued := (sub r hr).resolve_right fun ⟨_,_,q⟩ => by rw [q] at task; cases task
      refine ⟨r,hr,rfl,?_,task⟩
      rcases known r hi with own | ⟨_,field⟩
      · exact own
      · obtain ⟨token,text,write⟩ := fieldWrites_only p t _ field
        rcases authentic r hi with ⟨_,_,u,v,ran⟩ | ⟨id,e,_,q⟩ | ⟨_,q⟩ | ⟨_,q⟩
        · rw [write,task] at ran
          simp only [Commands.issue,Cmd.execute] at ran
          split at ran <;> rename_i eq <;> (try split at eq) <;> cases eq <;> cases ran
        all_goals
          rw [task] at q
          cases q
  · intro f hf
    obtain ⟨spec,mem,_,w,subs,published,there,eq⟩ := turn.frames f hf
    obtain ⟨frame⟩ := Runtime.publishWindow_frame mode w spec subs published
    refine ⟨spec,mem,w,subs,published,?_,?_,there⟩
    · rw [eq]
    · rw [eq]
      exact frame.title

open LeanGtk.Windows in
/-- Everything is read off the one turn that each of the three functions does. -/
theorem window_runtime_footprint : Spec.window_runtime_footprint := by
  intro σ μ ε ρ lim mode p
  constructor
  · intro cfg serialize next out ok
    obtain ⟨t,first,eq,todo,model,waiting,_,pastes,_⟩ := start_ok ok
    refine ⟨t,first,model,waiting,?_⟩
    have none : t.fieldWrites p = [] := by simp [Machine.fieldWrites,Machine.turn?,todo]
    have still : t.asking p = [] := by simp [Machine.asking,Machine.turn?,todo,pastes]
    rw [← none,← still]
    have turn := resume_turn mode p t
    rw [← eq] at turn
    exact turn_footprint turn rfl rfl
  · intro m
    refine ⟨turn_footprint (resume_turn mode p m) rfl rfl,?_⟩
    intro input next out ok
    obtain ⟨_,t,errors,accepted,rfl,rfl⟩ := step_ok ok
    have admitted := accept_admitted accepted
    exact ⟨t,errors,accepted,turn_footprint ((resume_turn mode p t).report errors.toArray)
      admitted.model admitted.waiting⟩

end LeanGtk.Proofs

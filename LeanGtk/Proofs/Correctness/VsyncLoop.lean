import LeanGtk.Spec.Correctness.VsyncLoop
import LeanGtk.Proofs.Correctness.Vsync

/-! # Proofs for vsync pacing in the X11 loop (Plan.md §1.4 R-NES-8, §4.7 V-9, §4.8 A-4, A-5) -/

namespace LeanGtk.Proofs
open Scheduler X11 X11.Wire

private theorem wake_timer {σ μ ε ρ : Type} {lim : Limits} {s : Multi.State σ μ ε ρ lim}
    {l : Vsync.Link} (rt : Windows.Machine σ μ ε ρ lim) (on : s.vsync = some l)
    (idle : l.state.pacer.leads = false) : s.wake rt = (Windows.plan rt).wakeAt := by
  have : s.vsync.filter (·.state.pacer.leads) = none := by
    rw [on]; simp only [Option.filter,idle,Bool.false_eq_true,↓reduceIte]
  simp only [Multi.State.wake,this]

private theorem wake_display {σ μ ε ρ : Type} {lim : Limits} {s : Multi.State σ μ ε ρ lim}
    {l : Vsync.Link} (rt : Windows.Machine σ μ ε ρ lim) (on : s.vsync = some l)
    (leads : l.state.pacer.leads = true) : s.wake rt =
      ((Windows.otherPlan rt).wakeAt.toList ++ (Vsync.wake l.cfg l.state).toList).min? := by
  have : s.vsync.filter (·.state.pacer.leads) = some l := by
    rw [on]; simp only [Option.filter,leads,↓reduceIte]
  simp only [Multi.State.wake,this]

/-- The clock of the loop makes a run. -/
theorem vsync_loop_follows : Spec.vsync_loop_follows := by
  intro σ μ ε ρ lim s t i out ok
  have h := Multi.step_follows ok
  cases a : s.vsync <;> cases b : t.vsync <;> simp_all [Vsync.Link.Follows]

/-- Without the switch every hook does nothing. -/
theorem vsync_loop_off : Spec.vsync_loop_off := by
  intro σ μ ε ρ lim
  refine ⟨?_,?_⟩
  · intro p cfg name data mode now s out ok
    simp only [Multi.start,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)
  · intro s off
    have still : s.relink = s := by simp [Multi.State.relink,off]
    refine ⟨fun wire r => by simp [Multi.State.receive,off],rfl,still,fun rt => ⟨?_,?_,?_⟩,?_⟩
    · simp [Multi.State.arm,off,pure,Except.pure]
    · simp [Multi.State.wake,off]
    · intro time
      simp [Multi.State.timed,still,off]
    · exact fun i t out ok => (vsync_loop_follows s t i out ok).1 off

/-- The limit bounds every wait for an answer. -/
theorem vsync_loop_progress : Spec.vsync_loop_progress := by
  intro σ μ ε ρ lim s rt l on
  refine ⟨fun idle => ⟨?_,fun time => ?_⟩,fun leads anchor h => ?_,fun time m h => ?_⟩
  · exact wake_timer rt on idle
  · simp [Vsync.Link.clock,idle]
  · obtain ⟨due,wakes,bound,_,frames⟩ := vsync_progress l.cfg l.state anchor h
    obtain ⟨wake,min⟩ : ∃ w, ((Windows.otherPlan rt).wakeAt.toList ++ [due]).min? = some w := by
      cases (Windows.otherPlan rt).wakeAt <;> simp
    refine ⟨due,wake,bound,?_,?_,fun time => ⟨?_,?_⟩⟩
    · rw [wake_display rt on leads,wakes]; exact min
    · exact (List.min?_eq_some_iff.mp min).2 due (by simp)
    · have := frames time
      simp only [Vsync.Link.clock,Vsync.Link.step,leads,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      by_cases d : due ≤ max l.state.clock.now time <;> simp_all
    · intro d late
      have f := (frames time).mpr d
      simp only [Vsync.step] at f
      simp only [Vsync.Link.clock,Vsync.Link.step,Vsync.step,f,↓reduceIte,Vsync.Pacer.leads,
        Vsync.Pacer.frame,late,Bool.false_eq_true,Bool.false_or]
      split <;> simp_all [Vsync.Pacer.leads]
  · simp [Multi.State.timed,h]

/-- Without an animation nothing is requested. -/
theorem vsync_loop_idle : Spec.vsync_loop_idle := by
  intro σ μ ε ρ lim s t rt settled still ok
  have same : ∀ u : Multi.State σ μ ε ρ lim, u.relink.session = u.session := by
    intro u
    unfold Multi.State.relink
    dsimp only
    split
    · rfl
    · split <;> rfl
  have wake : ∀ u : Multi.State σ μ ε ρ lim, (∀ l, u.vsync = some l →
      Vsync.wake l.cfg l.state = none) →
      u.wake rt = (Windows.plan rt).wakeAt ∨ u.wake rt = (Windows.otherPlan rt).wakeAt := by
    intro u h
    cases on : u.vsync with
    | none => exact .inl (by simp [Multi.State.wake,on])
    | some l =>
      cases leads : l.state.pacer.leads with
      | false => exact .inl (wake_timer rt on leads)
      | true =>
        refine .inr ?_
        rw [wake_display rt on leads,h l on]
        cases (Windows.otherPlan rt).wakeAt <;> simp
  simp only [Multi.State.arm,settled,still,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i off
    cases ok
    have off : s.vsync = none := by simpa using off
    exact ⟨rfl,by simp [off],wake s (by simp [off])⟩
  split at ok
  · rename_i l _
    simp only [Vsync.Link.step,Vsync.step,Clock.arm,Vsync.Pacer.arm] at ok
    cases ok
    refine ⟨same s,?_,wake _ ?_⟩
    · intro m h; cases h; exact ⟨rfl,rfl,rfl⟩
    · intro m h; cases h; rfl
  · rename_i off
    cases ok
    exact ⟨same s,fun m h => absurd h (off m),wake _ fun m h => absurd h (off m)⟩

/-- Only our own refused request is treated in another way. -/
theorem vsync_loop_errors : Spec.vsync_loop_errors := by
  refine ⟨fun s r p answer ok => s.receivePaced_ok r p answer ok,?_,?_⟩
  · intro lim s client serial
    exact ⟨rfl,rfl,rfl,by simp [MultiSession.State.pacable?,MultiSession.State.unpaced,guard],rfl,
      fun n => rfl⟩
  · intro σ μ ε ρ lim s l on gone asked
    refine ⟨?_,rfl⟩
    have differs : (none == s.asked) = false := by
      cases h : s.asked with
      | none => simp [h] at asked
      | some x => rfl
    simp [Multi.State.relink,on,gone,differs]

/-- The host's own reading is published. -/
theorem vsync_loop_time : Spec.vsync_loop_time := by
  intro μ lim cfg subs s time last live h
  have := Host.clock_driven cfg subs s time last live h
  exact ⟨this.1.1,this.1.2,this.2⟩

end LeanGtk.Proofs

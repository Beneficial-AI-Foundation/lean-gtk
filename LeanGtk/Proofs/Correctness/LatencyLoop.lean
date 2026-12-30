import LeanGtk.Spec.Correctness.LatencyLoop

/-! # Proofs for late latching in the X11 loop (Plan.md §4.1 S-7, §4.6 H-3, H-8, H-9, §8.4) -/

namespace LeanGtk.Proofs
open X11 X11.Multi

/-- The ordinary start: both switches are off, and the application is `Windows.step`. -/
private theorem ordinary_start {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim}
    {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant} {s : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out)) :
    s.latching = false ∧ s.vsync = none ∧ ∀ m e, s.give m e = Windows.step p m e mode := by
  simp only [Multi.start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,fun _ _ => rfl⟩)

/-- Every start on X11 leaves both switches off. The application is that of the launch. -/
theorem every_start {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim}
    {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant} {s : State σ μ ε ρ lim} {out : Output μ ε} :
    (start p cfg name data mode now = .ok (s,out) ∨
        (∃ address uid timeout, startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) →
      s.latching = false ∧ s.vsync = none ∧ ∀ m e, s.give m e = Windows.step p m e mode) ∧
    (∀ profile config, startScoped profile config p cfg name data mode now = .ok (s,out) → s.latching = false ∧
      s.vsync = none ∧ ∀ m e, s.give m e = Windows.Restricted.Scoped.stepMachine profile p m e mode) ∧
    ∀ profile, startRestricted profile p cfg name data mode now = .ok (s,out) → s.latching = false ∧ s.vsync = none ∧
      ∀ m e, s.give m e = Windows.Restricted.stepMachine profile p m e mode := by
  refine ⟨?_,fun profile config ok => ?_,fun profile ok => ?_⟩
  · rintro (ok | ⟨address,uid,timeout,ok⟩)
    · exact ordinary_start ok
    · simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i begun
      cases ok
      have h := ordinary_start begun
      exact ⟨h.1,h.2.1,fun m e => h.2.2 m e⟩
  · simp only [startScoped,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i begun
    cases ok
    exact ⟨(ordinary_start begun).1,(ordinary_start begun).2.1,fun _ _ => rfl⟩
  · simp only [startRestricted,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i begun
    cases ok
    exact ⟨(ordinary_start begun).1,(ordinary_start begun).2.1,fun _ _ => rfl⟩

/-- So both are off after any of them. -/
theorem every_start_off {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim}
    {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant} {s : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out) ∨
      (∃ address uid timeout, startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) ∨
      (∃ profile access, startProfile profile access p cfg name data mode now = .ok (s,out))) :
    s.latching = false ∧ s.vsync = none := by
  rcases ok with ok | ok | ⟨profile,access,ok⟩
  · exact ⟨(every_start.1 (.inl ok)).1,(every_start.1 (.inl ok)).2.1⟩
  · exact ⟨(every_start.1 (.inr ok)).1,(every_start.1 (.inr ok)).2.1⟩
  · rcases access with config | _
    · exact ⟨(every_start.2.1 profile config ok).1,(every_start.2.1 profile config ok).2.1⟩
    · exact ⟨(every_start.2.2 profile ok).1,(every_start.2.2 profile ok).2.1⟩

/-- Read the log of the turn. -/
theorem latency_loop_follows : Spec.latency_loop_follows := by
  intro σ μ ε ρ lim s t i out ok
  obtain ⟨same,_,log,eq,fair,_⟩ := step_moves ok
  refine ⟨same,log,eq,fun skipped next report mem some' => ?_⟩
  rcases fair _ mem with ⟨none,_⟩ | ⟨_,_,_,_,_,skips⟩
  · exact absurd none some'
  · obtain ⟨on,rt,⟨o,q,w,rfl,act,all,few,live,found,allowed⟩,_⟩ := skips some'
    exact ⟨on,few,o,q,rfl,act,all,rt,w,live,found,allowed⟩

/-- Read the answers in the log of the turn. -/
theorem latency_loop_received : Spec.latency_loop_received := by
  intro σ μ ε ρ lim
  refine ⟨?_,?_⟩
  · intro p cfg name data mode now s out
    exact ⟨fun ok => (every_start.1 ok).2.2,fun profile config ok => (every_start.2.1 profile config ok).2.2,
      fun profile ok => (every_start.2.2 profile ok).2.2⟩
  · intro s t i out ok
    obtain ⟨_,same,log,eq,fair,sub⟩ := step_moves ok
    exact ⟨same,log,eq,sub,fun skipped next report mem => fair _ mem⟩

/-- One decision splits the queue. -/
theorem latency_loop_take : Spec.latency_loop_take :=
  fun _ _ _ some' ok => take_split some' ok

/-- A skip would need motion at the front and the permission of its window. -/
theorem latency_loop_exact : Spec.latency_loop_exact := by
  intro σ μ ε ρ lim s rt t e rest waits ok protect
  obtain ⟨skipped,eq,len,fair⟩ := take_split (by simp [waits]) ok
  rw [waits] at eq
  cases skipped with
  | nil =>
    cases eq
    exact ⟨rfl,len.symm,rfl⟩
  | cons x xs =>
    obtain ⟨_,o,q,w,_,_,all,_,_,found,allowed⟩ := fair (by simp)
    obtain rfl : e = x := by simpa using congrArg List.head? eq
    obtain ⟨p,rfl,act,_⟩ := all e (by simp)
    simp only [Runtime.Latency.allowed,Bool.and_eq_true] at allowed
    rcases protect with no | ⟨o',raw,same,no⟩
    · exact absurd act (no o p rfl)
    · cases same
      rcases no w found with held | out | ⟨root,installed,y,member,sens⟩
      · simp [held] at allowed
      · simp [out] at allowed
      · have blocked : (HitTarget.frontToBack root).any (Runtime.Input.sensitive w) :=
          List.any_eq_true.mpr ⟨y,member,sens⟩
        simp [Runtime.Input.eligible,installed,blocked] at allowed

/-- Every new branch asks for the switch first. -/
theorem latency_loop_off : Spec.latency_loop_off := by
  intro σ μ ε ρ lim
  refine ⟨?_,?_⟩
  · intro p cfg name data mode now s out ok
    have off := (every_start_off ok).1
    exact ⟨off,by cases s; cases off; rfl⟩
  · intro s off
    have oldest : ∀ rt e tail, s.choose rt e tail = ⟨e,tail,0⟩ := by
      intro rt e tail
      unfold State.choose
      cases e <;> simp [off]
    refine ⟨by simp [State.ahead,off],oldest,fun rt t ok => ?_,
      fun i t out ok => (latency_loop_follows s t i out ok).1.trans off⟩
    have none : t.skipped = 0 := by
      unfold State.take at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; first | rfl | rw [oldest])
    simp [Taken.start,none]

/-- The router's lemma for moves, and a lookup after one update. -/
theorem latency_loop_pointer : Spec.latency_loop_pointer := by
  refine ⟨?_,?_⟩
  · intro σ μ ε ρ lim p w q r allowed act clamped
    have inside : w.host.route.stream.inside := by
      simp only [Runtime.Latency.allowed,Bool.and_eq_true] at allowed
      exact allowed.1.1
    exact ⟨rfl,Runtime.Latency.move_pointer p (Runtime.Latency.interrupt w) q r act (.inl inside) clamped⟩
  · intro σ μ ε ρ lim t rt o raw next some' x
    simp only [Taken.start,some',↓reduceIte,next]
    rw [Std.HashMap.getElem?_modify]
    by_cases h : o = x <;> simp [h]

/-- The test looks at the front of the queue. -/
theorem latency_loop_ahead : Spec.latency_loop_ahead := by
  intro σ μ ε ρ lim s ahead
  obtain ⟨on,_,front⟩ := ahead_front ahead
  exact ⟨on,front⟩

end LeanGtk.Proofs

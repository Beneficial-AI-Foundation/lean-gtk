import LeanGtk.Spec.Correctness.LatencyLoop

/-! # Proofs for late latching in the X11 loop (Plan.md §4.1 S-7, §4.6 H-3, H-8, H-9, §8.4) -/

namespace LeanGtk.Proofs
open X11 X11.Multi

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
  · intro p cfg name data mode now s out ok
    simp only [Multi.start,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact fun _ _ => rfl)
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
    simp only [Multi.start,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)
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

import LeanGtk.Spec.Correctness.Vsync

/-! # Proofs for frame pacing from display notifications (Plan.md §4.7 V-9, §4.8 A-4, A-5) -/

namespace LeanGtk.Proofs
open Scheduler Vsync Spec

/- Instants and durations are natural numbers, but `omega` does not look through the names. -/
local macro "times" : tactic =>
  `(tactic| ((try simp only [Instant,Duration] at *); omega))

private theorem least_le (cfg : Vsync.Config) (p : Pacer) :
    cfg.least ≤ max 1 (p.pace cfg) := by
  unfold Pacer.pace Config.least Config.limit
  split
  · times
  split <;> times

private theorem pace_le (cfg : Vsync.Config) (p : Pacer) :
    max 1 (p.pace cfg) ≤ cfg.limit := by
  unfold Pacer.pace Config.least Config.limit
  split
  · times
  split <;> times

private theorem advance_some {c : Clock} {sample interval cap : Nat} :
    (c.advance sample interval cap).2.isSome = true ↔
      ∃ a, c.lastFrame = some a ∧ a + max 1 interval ≤ max c.now sample := by
  unfold Clock.advance Clock.tick
  cases h : c.lastFrame with
  | none => simp
  | some a =>
    by_cases early : max c.now sample < a + max 1 interval
    · simp [early]
    · simp [early]; times

private theorem advance_now (c : Clock) (sample interval cap : Nat) :
    (c.advance sample interval cap).1.now = max c.now sample := by
  unfold Clock.advance Clock.tick Clock.frame
  cases h : c.lastFrame with
  | none => rfl
  | some a => by_cases early : max c.now sample < a + max 1 interval <;> simp [early]

private theorem advance_last (c : Clock) (sample interval cap : Nat) :
    (c.advance sample interval cap).1.lastFrame =
      if (c.advance sample interval cap).2.isSome then some (max c.now sample)
      else c.lastFrame := by
  unfold Clock.advance Clock.tick Clock.frame
  cases h : c.lastFrame with
  | none => simp
  | some a => by_cases early : max c.now sample < a + max 1 interval <;> simp [early]

private def Balanced (s : Vsync.State) (t : VsyncTally) : Prop :=
  t.requests = t.answers + s.pacer.waiting.isSome.toNat ∧
  t.synced + s.pacer.ready.toNat ≤ t.answers

private theorem balanced_step (cfg : Vsync.Config) (s : Vsync.State) (t : VsyncTally) (i : Input)
    (h : Balanced s t) : Balanced (step cfg s i).1 (t.add s i (step cfg s i).2) := by
  obtain ⟨h1,h2⟩ := h
  cases i with
  | offer => simpa [Balanced,step,VsyncTally.add,vsyncAnswers] using ⟨h1,h2⟩
  | refuse =>
    simp only [Balanced,step,VsyncTally.add,vsyncAnswers,Pacer.refuse]
    simp; times
  | clock sample =>
    simp only [Balanced,step,VsyncTally.add,vsyncAnswers]
    generalize (s.clock.advance sample (s.pacer.pace cfg) cfg.cap).2 = f
    cases f <;> cases r : s.pacer.ready <;> cases w : s.pacer.waiting <;>
      simp_all [Pacer.frame] <;> times
  | notice n sample =>
    simp only [Balanced,step,VsyncTally.add,vsyncAnswers,Pacer.answer]
    cases w : s.pacer.waiting with
    | none => simp_all
    | some x =>
      by_cases e : n.serial = x.1
      · have := Bool.toNat_le s.pacer.ready
        have := Bool.toNat_le (decide ((s.clock.tick sample).now ≤ x.2 + cfg.limit) &&
          (s.clock.tick sample).lastFrame.isSome)
        simp only [w,e,Option.isSome_some,Bool.toNat_true,Option.any_some,beq_self_eq_true,
          Bool.and_false,Bool.toNat_false,Option.isSome_none,↓reduceIte] at h1 ⊢
        times
      · have e' : (x.1 == n.serial) = false := beq_false_of_ne fun h => e h.symm
        simp only [w,e,e',Option.any_some,Bool.toNat_false,↓reduceIte] at h1 ⊢
        exact ⟨h1,by simpa using h2⟩
  | arm animating =>
    simp only [Balanced,step,VsyncTally.add,vsyncAnswers,Pacer.arm,Pacer.ask]
    cases animating with
    | false => simp_all; times
    | true =>
      cases o : s.pacer.offered <;> cases r : s.pacer.ready <;> cases w : s.pacer.waiting <;>
        simp_all

/-- One outstanding request and one frame per answer. -/
theorem vsync_single : Spec.vsync_single := by
  intro cfg inputs
  suffices h : ∀ s t, Balanced s t →
      Balanced (vsyncTally cfg s t inputs).1 (vsyncTally cfg s t inputs).2 from
    h {} {} ⟨rfl,Nat.le_refl _⟩
  induction inputs with
  | nil => exact fun _ _ h => h
  | cons i rest ih => exact fun s t h => ih _ _ (balanced_step cfg s t i h)

/-- The earliest time that the next frame can be measured from. -/
private def base (s : Vsync.State) : Nat := s.clock.lastFrame.getD s.clock.now

private def Spaced (cfg : Vsync.Config) (start : Nat) (s : Vsync.State) (t : VsyncTally) : Prop :=
  start + t.frames * cfg.least ≤ base s ∧ base s ≤ s.clock.now

private theorem spaced_step (cfg : Vsync.Config) (start : Nat) (s : Vsync.State) (t : VsyncTally)
    (i : Input) (h : Spaced cfg start s t) :
    Spaced cfg start (step cfg s i).1 (t.add s i (step cfg s i).2) := by
  obtain ⟨h1,h2⟩ := h
  cases i with
  | offer => exact ⟨h1,h2⟩
  | refuse => exact ⟨h1,h2⟩
  | clock sample =>
    simp only [Spaced,step,VsyncTally.add,base,advance_last,advance_now]
    cases f : (s.clock.advance sample (s.pacer.pace cfg) cfg.cap).2.isSome with
    | false =>
      unfold base at h1 h2
      cases l : s.clock.lastFrame <;> simp_all <;> times
    | true =>
      obtain ⟨a,l,due⟩ := advance_some.mp f
      have := least_le cfg s.pacer
      have := Nat.le_max_right s.clock.now sample
      simp only [base,l,Option.getD_some] at h1
      simp only [↓reduceIte,Option.getD_some,Bool.toNat_true,Nat.add_mul,Nat.one_mul]
      times
  | notice n sample =>
    simp only [Spaced,step,VsyncTally.add,base,Clock.tick] at h1 h2 ⊢
    cases l : s.clock.lastFrame <;> simp_all <;> times
  | arm animating =>
    simp only [Spaced,step,VsyncTally.add,base,Clock.arm] at h1 h2 ⊢
    cases animating <;> cases l : s.clock.lastFrame <;> simp_all <;> times

/-- Frames keep their distance. -/
theorem vsync_rate : Spec.vsync_rate := by
  constructor
  · intro cfg s inputs idle
    suffices h : ∀ s t start, Spaced cfg start s t →
        Spaced cfg start (vsyncTally cfg s t inputs).1 (vsyncTally cfg s t inputs).2 by
      have := h s {} s.clock.now (by simp [Spaced,base,idle])
      exact Nat.le_trans this.1 this.2
    clear idle s
    induction inputs with
    | nil => exact fun _ _ _ h => h
    | cons i rest ih => exact fun s t start h => ih _ _ start (spaced_step cfg start s t i h)
  · intro cfg s i anchor l f r
    cases i with
    | clock sample =>
      simp only [step] at f ⊢
      obtain ⟨a,l',due⟩ := advance_some.mp f
      rw [l] at l'
      cases l'
      rw [advance_now]
      unfold Pacer.pace Config.limit at due
      simp only [r,Bool.false_eq_true,↓reduceIte] at due
      split at due <;> times
    | _ => simp [step] at f

/-- A due reading starts a frame, within the limit. -/
theorem vsync_progress : Spec.vsync_progress := by
  intro cfg s anchor l
  have := pace_le cfg s.pacer
  refine ⟨_,by simp only [wake,l,Option.map_some]; rfl,by times,?_,?_⟩
  · intro lim μ
    simp [plan,Timers.deadline,l]
  · intro sample
    simp only [step,advance_some,l,Option.some.injEq,exists_eq_left']
    times

/-- Nothing animates, nothing happens. -/
theorem vsync_idle : Spec.vsync_idle := by
  intro cfg s
  refine ⟨rfl,rfl,fun l => ⟨by simp [wake,l],?_⟩⟩
  intro i other
  cases i with
  | arm animating =>
    cases animating with
    | false => exact ⟨rfl,rfl⟩
    | true => exact absurd rfl other
  | clock sample => simp [step,Clock.advance,Clock.tick,l]
  | _ => simp [step,Clock.tick,l]

/-- Time is monotone and capped. -/
theorem vsync_time : Spec.vsync_time := by
  intro cfg s i
  cases i with
  | clock sample =>
    simp only [step,Clock.advance,Clock.tick,Clock.frame]
    cases l : s.clock.lastFrame with
    | none => simp; times
    | some a =>
      by_cases early : max s.clock.now sample < a + max 1 (s.pacer.pace cfg)
      · simp [early]; times
      · simp [early]; times
  | notice n sample => simp [step,Clock.tick]; times
  | _ => simp [step,Clock.arm]

private theorem timer_step (cfg : Vsync.Config) (s : Vsync.State) (i : Input)
    (r : s.pacer.ready = false) (p : s.pacer.prompt = false) :
    timerStep cfg s.clock i = ((step cfg s i).1.clock,(step cfg s i).2.frame) := by
  cases i <;> simp [step,timerStep,Pacer.pace,r,p]

/-- Without timely answers the clock is the timer. -/
theorem vsync_timer : Spec.vsync_timer := by
  refine ⟨?_,?_,?_⟩
  · intro cfg c inputs none
    suffices h : ∀ s : Vsync.State, s.pacer = {} →
        timerRun cfg s.clock inputs =
          ((Vsync.run cfg s inputs).1.clock,(Vsync.run cfg s inputs).2.map Output.frame) ∧
        ∀ o ∈ (Vsync.run cfg s inputs).2, o.request = .none from h {clock := c} rfl
    clear c
    induction inputs with
    | nil => intro s _; simp [timerRun,Vsync.run]
    | cons i rest ih =>
      intro s idle
      simp only [List.mem_cons,not_or] at none
      have keep : (step cfg s i).1.pacer = {} ∧ (step cfg s i).2.request = .none := by
        cases i with
        | offer => exact absurd rfl none.1
        | arm animating =>
          cases animating <;> simp [step,idle,Pacer.arm,Pacer.ask]
        | _ => simp [step,idle,Pacer.refuse,Pacer.frame,Pacer.answer]
      obtain ⟨same,quiet⟩ := ih none.2 _ keep.1
      simp only [timerRun,Vsync.run,timer_step cfg s i (by rw [idle]) (by rw [idle]),same]
      refine ⟨by simp,?_⟩
      intro o mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keep.2
      · exact quiet o mem
  · intro cfg s inputs r p none
    induction inputs generalizing s with
    | nil => simp [timerRun,Vsync.run]
    | cons i rest ih =>
      have keep : (step cfg s i).1.pacer.ready = false ∧ (step cfg s i).1.pacer.prompt = false := by
        cases i with
        | notice n t => exact absurd List.mem_cons_self (none n t)
        | clock sample =>
          simp only [step]
          split <;> simp [Pacer.frame,r,p]
          split <;> simp [r,p]
        | arm animating =>
          cases animating
          · simp [step,Pacer.arm,p]
          · simp only [step,Pacer.arm,Pacer.ask,↓reduceIte]
            split <;> simp [r,p]
        | _ => simp [step,Pacer.refuse,r,p]
      have same := ih _ keep.1 keep.2 fun n t mem => none n t (List.mem_cons_of_mem _ mem)
      simp only [timerRun,Vsync.run,timer_step cfg s i r p] at same ⊢
      rw [same]
      simp
  · intro cfg s i h
    rcases h with ⟨r,w,f⟩ | rfl | ⟨n,t,serial,since,rfl,w,e,late⟩
    · cases i with
      | clock sample =>
        simp only [step] at f ⊢
        simp [f,Pacer.frame,r,w]
      | _ => simp [step] at f
    · exact ⟨rfl,rfl⟩
    · have : ¬ max s.clock.now t ≤ since + cfg.limit := by times
      simp [step,Pacer.answer,w,e,Clock.tick,this]

/-- Only the serial of the outstanding request matters. -/
theorem vsync_counters : Spec.vsync_counters := by
  intro cfg s n sample
  have ignored : ∀ (s : Vsync.State) (n : Notice) sample,
      vsyncAnswers s (.notice n sample) = false →
      step cfg s (.notice n sample) = ({s with clock := s.clock.tick sample},{}) := by
    intro s n sample h
    simp only [vsyncAnswers] at h
    simp only [step,Pacer.answer]
    cases w : s.pacer.waiting with
    | none => rfl
    | some x =>
      have : ¬ n.serial = x.1 := by
        intro e
        simp [w,e] at h
      simp [this]
  refine ⟨fun _ _ => rfl,ignored s n sample,?_⟩
  intro copy again next same
  apply ignored
  simp only [next,vsyncAnswers,step,Pacer.answer]
  cases w : s.pacer.waiting with
  | none => simp [w]
  | some x =>
    by_cases e : n.serial = x.1
    · simp [e]
    · have : ¬ x.1 = n.serial := fun h => e h.symm
      simp [e,w,same,this]

end LeanGtk.Proofs

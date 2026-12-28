import LeanGtk.Spec.Correctness.WaylandKeyRepeat

/-! # Key repeat on Wayland: proofs (Plan.md §4.10 B-6, §4.7 V-9) -/

namespace LeanGtk.Proofs
open Wayland Spec.WaylandKeyRepeat

/-- Induction that adds the newest act. -/
private theorem newest {P : History → Prop} (nil : P []) (snoc : ∀ h x, P h → P (h ++ [x]))
    (h : History) : P h := by
  have all : ∀ r : History, P r.reverse := fun r => by
    induction r with
    | nil => exact nil
    | cons x r ih => simpa using snoc _ x ih
  simpa using all h.reverse

private theorem after_snoc (h : History) (x : Nat × Act) : after (h ++ [x]) = act (after h) x := by
  simp [after]

private theorem asked_after (h : History) : asked h = ((after h).rate,(after h).delay) := by
  induction h using newest with
  | nil => rfl
  | snoc h x ih =>
    obtain ⟨now,a⟩ := x
    have one : asked (h ++ [(now,a)]) =
        match a with | .info rate delay => (rate,delay) | _ => asked h := by
      cases a <;> simp [asked]
    rw [one,after_snoc]
    cases a <;> simp only [act,ih,KeyRepeat.press,KeyRepeat.release,KeyRepeat.info,KeyRepeat.stop,
      KeyRepeat.step] <;> (repeat' split) <;> rfl

/-- A history with one more act has a press at its end, or in the part before. -/
private theorem snoc_split {h before since : History} {x p : Nat × Act} :
    h ++ [x] = before ++ p :: since ↔ (h = before ∧ x = p ∧ since = []) ∨
      ∃ rest, since = rest ++ [x] ∧ h = before ++ p :: rest := by
  rcases List.eq_nil_or_concat since with rfl | ⟨rest,y,rfl⟩
  · simp
  rw [List.concat_eq_append]
  · rw [show before ++ p :: (rest ++ [y]) = (before ++ p :: rest) ++ [y] by simp]
    constructor
    · intro e
      obtain ⟨same,last⟩ := List.append_inj' e rfl
      exact .inr ⟨rest,by rw [List.singleton_inj.mp last],same⟩
    · rintro (⟨_,_,e⟩ | ⟨other,e,rfl⟩)
      · simp at e
      · obtain ⟨same,last⟩ := List.append_inj' e rfl
        rw [same,List.singleton_inj.mp last]

/-- The right side of `wayland_key_repeat_exact`. -/
private def Ready (h : History) (now : Nat) (code : UInt32) : Prop :=
  ∃ before t since, Holds h before t code since ∧ t + (asked before).2 * 1000000 ≤ now ∧
    ∀ early u late, since = early ++ (u,.look) :: late →
      repeated (before ++ (t,.press code true) :: early) u ≠ none →
        u + KeyRepeat.interval (asked (before ++ (t,.press code true) :: early)).1 ≤ now

private theorem holds_snoc {h : History} {x : Nat × Act} {code : UInt32} :
    (∃ before t since, Holds (h ++ [x]) before t code since) ↔
      (x.2 = .press code true ∧ (asked h).1 ≠ 0) ∨
      (¬ Ends code x.2 ∧ ∃ before t since, Holds h before t code since) := by
  constructor
  · rintro ⟨before,t,since,split,rate,quiet⟩
    rcases snoc_split.mp split with ⟨rfl,rfl,_⟩ | ⟨rest,rfl,e⟩
    · exact .inl ⟨rfl,rate⟩
    · exact .inr ⟨quiet x (by simp),before,t,rest,e,rate,fun y m => quiet y (by simp [m])⟩
  · rintro (⟨e,rate⟩ | ⟨open_,before,t,rest,e,rate,quiet⟩)
    · exact ⟨h,x.1,[],by rw [← e],rate,by simp⟩
    · refine ⟨before,t,rest ++ [x],by simp [e],rate,fun y m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact quiet y m
      · cases List.mem_singleton.mp m; exact open_

private theorem ready_snoc {h : History} {x : Nat × Act} {now : Nat} {code : UInt32} :
    Ready (h ++ [x]) now code ↔
      (x.2 = .press code true ∧ (asked h).1 ≠ 0 ∧ x.1 + (asked h).2 * 1000000 ≤ now) ∨
      (¬ Ends code x.2 ∧ Ready h now code ∧
        (x.2 = .look → repeated h x.1 ≠ none → x.1 + KeyRepeat.interval (asked h).1 ≤ now)) := by
  constructor
  · rintro ⟨before,t,since,⟨split,rate,quiet⟩,delay,gaps⟩
    rcases snoc_split.mp split with ⟨rfl,rfl,_⟩ | ⟨rest,rfl,e⟩
    · exact .inl ⟨rfl,rate,delay⟩
    · refine .inr ⟨quiet x (by simp),⟨before,t,rest,⟨e,rate,fun y m => quiet y (by simp [m])⟩,delay,
        fun early u late same => gaps early u (late ++ [x]) (by simp [same])⟩,fun look => ?_⟩
      rw [e]
      exact gaps rest x.1 [] (by rw [← look])
  · rintro (⟨e,rate,delay⟩ | ⟨open_,⟨before,t,rest,⟨e,rate,quiet⟩,delay,gaps⟩,last⟩)
    · exact ⟨h,x.1,[],⟨by rw [← e],rate,by simp⟩,delay,by simp⟩
    · refine ⟨before,t,rest ++ [x],⟨by simp [e],rate,fun y m => ?_⟩,delay,fun early u late same => ?_⟩
      · rcases List.mem_append.mp m with m | m
        · exact quiet y m
        · cases List.mem_singleton.mp m; exact open_
      · rcases snoc_split.mp same with ⟨rfl,rfl,_⟩ | ⟨tail,_,same⟩
        · rw [← e]; exact last rfl
        · exact gaps early u tail same

private theorem repeated_iff (h : History) (now : Nat) (code : UInt32) :
    repeated h now = some code ↔ ∃ key, (after h).held = some key ∧ key.code = code ∧ key.due ≤ now := by
  unfold repeated KeyRepeat.step
  cases (after h).held with
  | none => simp
  | some key => by_cases d : key.due ≤ now <;> simp [d]

private theorem repeated_some (h : History) (now : Nat) :
    repeated h now ≠ none ↔ ∃ key, (after h).held = some key ∧ key.due ≤ now := by
  unfold repeated KeyRepeat.step
  cases (after h).held with
  | none => simp
  | some key => by_cases d : key.due ≤ now <;> simp [d]

private theorem held_rate (h : History) : (after h).held ≠ none → (after h).rate ≠ 0 := by
  induction h using newest with
  | nil => simp [after]
  | snoc h x ih =>
    obtain ⟨now,a⟩ := x
    rw [after_snoc]
    cases a <;> simp only [act,KeyRepeat.press,KeyRepeat.release,KeyRepeat.info,KeyRepeat.stop,
      KeyRepeat.step] <;> grind

/-- How one act changes the held key. -/
private theorem held_snoc (h : History) (x : Nat × Act) (key : KeyRepeat.Held) :
    (after (h ++ [x])).held = some key ↔
      (x.2 = .press key.code true ∧ (asked h).1 ≠ 0 ∧ key.due = x.1 + (asked h).2 * 1000000) ∨
      (¬ Ends key.code x.2 ∧ ∃ old, (after h).held = some old ∧ old.code = key.code ∧
        ((x.2 = .look ∧ old.due ≤ x.1 ∧ key.due = x.1 + KeyRepeat.interval (asked h).1) ∨
          (¬ (x.2 = .look ∧ old.due ≤ x.1) ∧ key.due = old.due))) := by
  obtain ⟨now,a⟩ := x
  obtain ⟨code,due⟩ := key
  have positive := held_rate h
  rw [after_snoc,asked_after]
  generalize after h = s at positive ⊢
  obtain ⟨rate,delay,held⟩ := s
  rcases held with _ | ⟨old,first⟩
  · cases a with
    | press other repeats =>
      cases repeats <;> by_cases r : rate = 0 <;> simp [act,KeyRepeat.press,Ends,r]
      grind
    | info next => by_cases r : next = 0 <;> simp [act,KeyRepeat.info,Ends,r]
    | release | stop | look => simp [act,KeyRepeat.release,KeyRepeat.stop,KeyRepeat.step,Ends]
  · cases a with
    | press other repeats =>
      cases repeats <;> by_cases r : rate = 0 <;> simp [act,KeyRepeat.press,Ends,r] <;> grind
    | release other =>
      by_cases same : old = other <;> simp [act,KeyRepeat.release,Ends,same] <;> grind
    | info next => by_cases r : next = 0 <;> simp [act,KeyRepeat.info,Ends,r]; grind
    | stop => simp [act,KeyRepeat.stop,Ends]
    | look => by_cases d : first ≤ now <;> simp [act,KeyRepeat.step,Ends,d] <;> grind

private theorem ready_iff (h : History) (now : Nat) (code : UInt32) :
    repeated h now = some code ↔ Ready h now code := by
  induction h using newest generalizing now with
  | nil => simp [repeated,after,KeyRepeat.step,Ready,Holds]
  | snoc h x ih =>
    rw [ready_snoc,← ih,repeated_iff,repeated_iff]
    simp only [held_snoc,repeated_some]
    constructor
    · rintro ⟨key,⟨press,rate,due⟩ | ⟨quiet,old,held,same,due⟩,rfl,le⟩
      · exact .inl ⟨press,rate,by omega⟩
      · refine .inr ⟨quiet,⟨old,held,same,by omega⟩,fun look => ?_⟩
        rintro ⟨other,e,d⟩
        cases held.symm.trans e
        rcases due with due | due
        · omega
        · exact absurd ⟨look,d⟩ due.1
    · rintro (⟨press,rate,le⟩ | ⟨quiet,⟨old,held,rfl,le⟩,gap⟩)
      · exact ⟨⟨code,_⟩,.inl ⟨press,rate,rfl⟩,rfl,le⟩
      · by_cases d : x.2 = .look ∧ old.due ≤ x.1
        · exact ⟨⟨old.code,x.1 + KeyRepeat.interval (asked h).1⟩,.inr ⟨quiet,old,held,rfl,
            .inl ⟨d.1,d.2,rfl⟩⟩,rfl,gap d.1 ⟨old,held,d.2⟩⟩
        · exact ⟨old,.inr ⟨quiet,old,held,rfl,.inr ⟨d,rfl⟩⟩,rfl,le⟩

private theorem held_iff (h : History) (code : UInt32) :
    (∃ key, (after h).held = some key ∧ key.code = code) ↔
      ∃ before t since, Holds h before t code since := by
  induction h using newest with
  | nil => simp [after,Holds]
  | snoc h x ih =>
    rw [holds_snoc,← ih]
    simp only [held_snoc]
    constructor
    · rintro ⟨key,⟨press,rate,_⟩ | ⟨quiet,old,held,same,_⟩,rfl⟩
      · exact .inl ⟨press,rate⟩
      · exact .inr ⟨quiet,old,held,same⟩
    · rintro (⟨press,rate⟩ | ⟨quiet,old,held,rfl⟩)
      · exact ⟨⟨code,_⟩,.inl ⟨press,rate,rfl⟩,rfl⟩
      · by_cases d : x.2 = .look ∧ old.due ≤ x.1
        · exact ⟨⟨old.code,x.1 + KeyRepeat.interval (asked h).1⟩,.inr ⟨quiet,old,held,rfl,
            .inl ⟨d.1,d.2,rfl⟩⟩,rfl⟩
        · exact ⟨old,.inr ⟨quiet,old,held,rfl,.inr ⟨d,rfl⟩⟩,rfl⟩

private theorem interval_bounds (rate : Nat) :
    5000000 ≤ KeyRepeat.interval rate ∧ KeyRepeat.interval rate ≤ 1000000000 ∧
      (0 < rate → rate ≤ 200 → KeyRepeat.interval rate = 1000000000 / rate) := by
  unfold KeyRepeat.interval KeyRepeat.highestRate
  refine ⟨?_,Nat.div_le_self _ _,fun low high => ?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  · rw [show min (max rate 1) 200 = rate by omega]

/-- A key repeats exactly when it is held, its delay has passed, and an interval since each repeat. -/
theorem wayland_key_repeat_exact : Spec.wayland_key_repeat_exact := ready_iff

/-- The time to wake up and the answer agree, and the next time counts from now. -/
theorem wayland_key_repeat_wakes : Spec.wayland_key_repeat_wakes := by
  intro h
  refine ⟨?_,fun now => ⟨?_,fun some_ => ?_,fun none_ => ?_⟩⟩
  · constructor
    · intro some_
      cases held : (after h).held with
      | none => simp [KeyRepeat.due,held] at some_
      | some key =>
        obtain ⟨before,t,since,holds⟩ := (held_iff h key.code).mp ⟨key,held,rfl⟩
        exact ⟨before,t,key.code,since,holds⟩
    · rintro ⟨before,t,code,since,holds⟩
      obtain ⟨key,held,_⟩ := (held_iff h code).mpr ⟨before,t,since,holds⟩
      simp [KeyRepeat.due,held]
  · rw [repeated_some]
    cases held : (after h).held <;> simp [KeyRepeat.due,held]
  · obtain ⟨key,held,le⟩ := (repeated_some h now).mp some_
    have next : after (h ++ [(now,.look)]) = {after h with
        held := some ⟨key.code,now + KeyRepeat.interval (asked h).1⟩} := by
      rw [after_snoc,asked_after]
      simp [act,KeyRepeat.step,held,le]
    have wait := (interval_bounds (asked h).1).1
    refine ⟨by rw [next]; rfl,?_⟩
    rw [repeated,next]
    simp only [KeyRepeat.step]
    rw [ite_eq_right (by omega)]
  · rw [after_snoc]
    unfold repeated at none_
    simp only [act]
    unfold KeyRepeat.step at none_ ⊢
    split
    · rfl
    · split
      · simp_all
      · rfl

/-- The interval is between 5 ms and one second, and exact up to the highest rate. -/
theorem wayland_key_repeat_interval : Spec.wayland_key_repeat_interval := interval_bounds

end LeanGtk.Proofs

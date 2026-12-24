import LeanGtk.Spec.Correctness.Cadence

/-! # Proofs for frame deadlines on a grid (Plan.md §1.4 R-NES-1, R-NES-2, §4.7 V-9, §4.8 A-4, A-5) -/

namespace LeanGtk.Proofs
open Scheduler Spec

/-- A grid point is a multiple of the interval, at or before the time and less than one
interval away. -/
private theorem point_spec (i : Duration) (t : Instant) :
    gridPoint i t % max 1 i = 0 ∧ gridPoint i t ≤ t ∧ t < gridPoint i t + max 1 i := by
  have pos : 0 < max 1 i := by simp only [Duration] at *; omega
  have small := Nat.mod_lt t pos
  have le := Nat.mod_le t (max 1 i)
  have split := Nat.div_add_mod t (max 1 i)
  unfold gridPoint
  simp only [Instant,Duration] at *
  refine ⟨?_,by omega,by omega⟩
  rw [Nat.sub_eq_of_eq_add split.symm]
  exact Nat.mul_mod_right ..

/-- Two multiples of `p` that are closer than `p` are in order. -/
private theorem multiple_le {p a b : Nat} (ha : a % p = 0) (hb : b % p = 0) (h : a < b + p) :
    a ≤ b := by
  obtain ⟨x,rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  obtain ⟨y,rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  have : x < y + 1 := Nat.lt_of_mul_lt_mul_left (a := p) (by rw [Nat.mul_succ]; exact h)
  exact Nat.mul_le_mul_left _ (by omega)

/-- The defining property of a grid point. -/
private theorem point_eq {i : Duration} {t x : Nat} (hx : x % max 1 i = 0) (lo : x ≤ t)
    (hi : t < x + max 1 i) : gridPoint i t = x := by
  obtain ⟨m,le,lt⟩ := point_spec i t
  simp only [Instant,Duration] at *
  exact Nat.le_antisymm (multiple_le m hx (by omega)) (multiple_le hx m (by omega))

private theorem point_mono (i : Duration) {s t : Nat} (h : s ≤ t) :
    gridPoint i s ≤ gridPoint i t := by
  obtain ⟨ms,ls,_⟩ := point_spec i s
  obtain ⟨mt,_,gt⟩ := point_spec i t
  simp only [Instant,Duration] at *
  exact multiple_le ms mt (by omega)

private theorem next_multiple {p a : Nat} (h : a % p = 0) (n : Nat) : (a + n * p) % p = 0 := by
  rw [Nat.add_mul_mod_self_right,h]

/-- The pace leads from the last frame to its deadline. -/
private theorem pace_due {c : Clock} {last : Instant} (i : Duration) (h : c.lastFrame = some last) :
    last + max 1 (c.gridPace i) = cadenceDue i last ∧ 1 ≤ c.gridPace i := by
  have pos : 0 < max 1 i := by simp only [Duration] at *; omega
  have small := Nat.mod_lt last pos
  have le := Nat.mod_le last (max 1 i)
  unfold cadenceDue gridPoint Clock.gridPace
  rw [h]
  simp only [Option.getD_some,Instant,Duration] at *
  omega

/-- One reading, in terms of the deadline. -/
private theorem advance_due {c : Clock} {last : Instant} (i cap : Duration) (sample : Instant)
    (h : c.lastFrame = some last) :
    let r := c.advance sample (c.gridPace i) cap
    r.1.now = max c.now sample ∧
    r.2.isSome = decide (cadenceDue i last ≤ max c.now sample) ∧
    r.1.lastFrame = if cadenceDue i last ≤ max c.now sample then some (max c.now sample)
      else some last := by
  have due := (pace_due i h).1
  simp only [Clock.advance,h,Clock.tick]
  rw [due]
  by_cases early : max c.now sample < cadenceDue i last
  · have : ¬ cadenceDue i last ≤ max c.now sample := Nat.not_le.mpr early
    simp [early,this]
  · have : cadenceDue i last ≤ max c.now sample := Nat.not_lt.mp early
    simp [early,this,Clock.frame]

private theorem advance_idle {c : Clock} (pace cap : Duration) (sample : Instant)
    (h : c.lastFrame = none) :
    c.advance sample pace cap = (c.tick sample,none) := by simp [Clock.advance,h]

private theorem run_point (i cap : Duration) (xs : List (Instant × Bool)) : ∀ (c : Clock),
    c.lastFrame.getD c.now ≤ c.now →
    let r := cadenceRun i cap c xs
    r.1.lastFrame.getD r.1.now ≤ r.1.now ∧
    gridPoint i (c.lastFrame.getD c.now) + r.2 * max 1 i ≤
      gridPoint i (r.1.lastFrame.getD r.1.now) := by
  induction xs with
  | nil => intro c ok; simpa [cadenceRun] using ok
  | cons x xs ih =>
    intro c ok
    obtain ⟨sample,running⟩ := x
    let next := (c.advance sample (c.gridPace i) cap).1
    let info := (c.advance sample (c.gridPace i) cap).2
    -- One reading, before the demand changes.
    have one : next.lastFrame.getD next.now ≤ next.now ∧
        gridPoint i (c.lastFrame.getD c.now) + info.isSome.toNat * max 1 i ≤
          gridPoint i (next.lastFrame.getD next.now) := by
      cases h : c.lastFrame with
      | none =>
        have e := advance_idle (c.gridPace i) cap sample h
        simp only [next,info,e,Clock.tick,h,Option.getD_none]
        refine ⟨Nat.le_refl _,?_⟩
        simpa using point_mono i (Nat.le_max_left c.now sample)
      | some last =>
        obtain ⟨now,frame,anchor⟩ := advance_due i cap sample h
        simp only [h,Option.getD_some] at ok ⊢
        change next.now = _ at now
        change info.isSome = _ at frame
        change next.lastFrame = _ at anchor
        rw [now,frame,anchor]
        by_cases due : cadenceDue i last ≤ max c.now sample
        · simp only [due,ite_true,Option.getD_some,decide_true,Bool.toNat_true,Nat.one_mul]
          refine ⟨Nat.le_refl _,?_⟩
          have m := next_multiple (point_spec i last).1 1
          rw [Nat.one_mul] at m
          have gt := (point_spec i (max c.now sample)).2.2
          refine multiple_le m (point_spec i _).1 ?_
          exact Nat.lt_of_le_of_lt due gt
        · simp only [due,ite_false,Option.getD_some,decide_false,Bool.toNat_false,Nat.zero_mul]
          exact ⟨Nat.le_trans ok (Nat.le_max_left ..),Nat.le_refl _⟩
    -- Arming keeps the reference point or moves it forward to now.
    have arm : (next.arm running).lastFrame.getD (next.arm running).now ≤ (next.arm running).now ∧
        next.lastFrame.getD next.now ≤ (next.arm running).lastFrame.getD (next.arm running).now := by
      unfold Clock.arm
      cases running <;> cases h : next.lastFrame <;> simp_all
    have rest := ih (next.arm running) arm.1
    refine ⟨rest.1,?_⟩
    have step := point_mono i arm.2
    have sum := rest.2
    change gridPoint i (c.lastFrame.getD c.now) +
      (info.isSome.toNat + (cadenceRun i cap (next.arm running) xs).2) * max 1 i ≤
      gridPoint i ((cadenceRun i cap (next.arm running) xs).1.lastFrame.getD
        (cadenceRun i cap (next.arm running) xs).1.now)
    rw [Nat.add_mul]
    have first := one.2
    simp only [Instant,Duration] at *
    omega

/-- Every frame uses up a grid point. -/
theorem cadence_rate : Spec.cadence_rate := by
  intro c i cap xs start
  change start ≤ c.now → _
  intro ok
  have run := run_point i cap xs c ok
  generalize cadenceRun i cap c xs = r at run ⊢
  obtain ⟨final,frames⟩ := r
  have total : gridPoint i start + frames * max 1 i ≤ gridPoint i final.now :=
    Nat.le_trans run.2 (point_mono i run.1)
  refine ⟨total,?_⟩
  have pos : 0 < max 1 i := by simp only [Duration] at *; omega
  have lo := (point_spec i start).2.2
  have hi := (point_spec i final.now).2.1
  have room : frames * max 1 i < (final.now - start) + max 1 i := by
    simp only [Instant,Duration] at *; omega
  have : frames < (final.now - start + max 1 i) / max 1 i + 1 := by
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le pos]
    exact Nat.le_of_lt room
  rw [Nat.add_div_right _ pos] at this
  exact Nat.lt_succ_iff.mp this

/-- A frame that is late by less than an interval leaves the grid where it is. -/
private theorem due_late {i : Duration} {last t : Nat} (lo : cadenceDue i last ≤ t)
    (hi : t < cadenceDue i last + max 1 i) :
    cadenceDue i t = cadenceDue i last + max 1 i := by
  have m := next_multiple (point_spec i last).1 1
  rw [Nat.one_mul] at m
  unfold cadenceDue at *
  rw [point_eq m lo hi]

/-- Delays shorter than an interval do not add up. -/
theorem cadence_exact : Spec.cadence_exact := by
  intro c i cap last late h early small
  induction late generalizing c last with
  | nil => exact ⟨rfl,last,h,by simp⟩
  | cons l late ih =>
    have hl := small l (List.mem_cons_self ..)
    let sample := cadenceDue i last + l
    have now : max c.now sample = sample := by
      simp only [sample,Instant,Duration] at *; omega
    have due : cadenceDue i last ≤ sample := Nat.le_add_right ..
    obtain ⟨hn,frame,anchor⟩ := advance_due i cap sample h
    rw [now] at hn frame anchor
    simp only [due,ite_true,decide_true] at frame anchor
    let next := (c.advance sample (c.gridPace i) cap).1
    have moved : cadenceDue i sample = cadenceDue i last + max 1 i :=
      due_late due (Nat.add_lt_add_left hl _)
    have armed : (next.arm true).lastFrame = some sample := by
      simp only [Clock.arm,next,anchor]; rfl
    have ahead : (next.arm true).now < cadenceDue i sample := by
      change next.now < _
      rw [moved]
      change (c.advance sample (c.gridPace i) cap).1.now < _
      rw [hn]
      exact Nat.add_lt_add_left hl _
    have rest := ih (next.arm true) sample armed ahead
      (fun x hx => small x (List.mem_cons_of_mem _ hx))
    have same : (late.mapIdx fun k l => (cadenceDue i sample + k * max 1 i + l,true)) =
        late.mapIdx fun k l => (cadenceDue i last + (k+1) * max 1 i + l,true) := by
      apply congrArg (fun f => List.mapIdx f late)
      funext k l
      rw [moved,Nat.succ_mul]
      congr 1
      simp only [Instant,Duration] at *
      omega
    rw [same] at rest
    simp only [List.mapIdx_cons,Nat.zero_mul,Nat.add_zero]
    obtain ⟨count,t,ht,total⟩ := rest
    refine ⟨?_,t,ht,?_⟩
    · exact (congr (congrArg Nat.add (congrArg Bool.toNat frame)) count).trans (Nat.add_comm ..)
    · rw [total,moved,List.length_cons,Nat.succ_mul]
      simp only [Instant,Duration] at *
      omega

/-- The deadline is the first grid point after the last frame. -/
theorem cadence_late : Spec.cadence_late := by
  intro c i cap last sample h due
  obtain ⟨now,frame,anchor⟩ := advance_due i cap sample h
  generalize c.advance sample (c.gridPace i) cap = r at now frame anchor ⊢
  obtain ⟨next,info⟩ := r
  simp only at now frame anchor ⊢
  rw [← now] at frame anchor
  refine ⟨by rw [frame]; simp [due],?_,?_⟩
  · intro none
    rw [none] at frame
    have : ¬ cadenceDue i last ≤ next.now := by simpa using frame.symm
    simpa [this] using anchor
  · intro some
    rw [some] at frame
    have late : cadenceDue i last ≤ next.now := by simpa using frame.symm
    obtain ⟨m,le,lt⟩ := point_spec i next.now
    refine ⟨by simpa [late] using anchor,lt,Nat.add_le_add_right le _,?_,due_late late⟩
    have := next_multiple m 1
    rwa [Nat.one_mul] at this

/-- Readings before the deadline give no frame. -/
private theorem run_early (i cap : Duration) (last : Instant) (xs : List Instant) :
    ∀ c : Clock, c.lastFrame = some last → c.now < cadenceDue i last →
      (∀ t ∈ xs, t < cadenceDue i last) → (cadenceRun i cap c (xs.map (·,true))).2 = 0 := by
  induction xs with
  | nil => intros; rfl
  | cons t xs ih =>
    intro c h early all
    have ht := all t (List.mem_cons_self ..)
    have now : max c.now t < cadenceDue i last := Nat.max_lt.mpr ⟨early,ht⟩
    obtain ⟨hn,frame,anchor⟩ := advance_due i cap t h
    have quiet : ¬ cadenceDue i last ≤ max c.now t := Nat.not_le.mpr now
    simp only [quiet,ite_false,decide_false] at frame anchor
    have rest := ih ((c.advance t (c.gridPace i) cap).1.arm true)
      (by simp only [Clock.arm,anchor]; rfl) (by change (c.advance _ _ _).1.now < _; rwa [hn])
      (fun x hx => all x (List.mem_cons_of_mem _ hx))
    exact congr (congrArg Nat.add (congrArg Bool.toNat frame)) rest

/-- A stall gives one frame. -/
theorem cadence_gap : Spec.cadence_gap := by
  intro c i cap sample more
  cases h : c.lastFrame with
  | none => simp [advance_idle _ cap sample h]
  | some last =>
    have late := cadence_late c i cap last sample h
    generalize c.advance sample (c.gridPace i) cap = r at late ⊢
    obtain ⟨next,info⟩ := r
    intro some all
    obtain ⟨_,_,after⟩ := late
    exact run_early i cap next.now more next (after some).1 (after some).2.1 all

/-- Nothing to animate, nothing to do. -/
theorem cadence_idle : Spec.cadence_idle := by
  refine ⟨?_,?_,fun μ lim cfg subs s => Host.idle cfg subs s⟩
  · intro c i cap xs h
    induction xs generalizing c with
    | nil => rfl
    | cons t xs ih =>
      have rest := ih ((c.tick t).arm false) rfl
      simp only [List.map_cons,cadenceRun,advance_idle _ cap t h]
      simpa using rest
  · intro c i tracks host h
    simp [planTracks,h]

/-- The window and host clocks use the grid pace. -/
theorem cadence_runtime : Spec.cadence_runtime := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl,?_,?_⟩
  · intro σ μ lim s retry last h live
    have due := (pace_due s.cfg.host.interval h).1
    unfold Runtime.schedule WindowAnimation.State.planAll planTracks
    simp only [live,ite_true,h,Option.getD_some]
    rw [due]
    exact ⟨_,rfl,Nat.min_le_left ..⟩
  · intro μ lim cfg subs s dirty pending last live h
    have due := (pace_due (c := s.paced) cfg.interval h).1
    have base : ∃ w, (plan s.paced (s.paced.gridPace cfg.interval)
        { dirty, animating := Host.animation subs, pending := pending || !s.queue.items.isEmpty }
        s.commands.timers).wakeAt = some w ∧ w ≤ max s.clock.now (cadenceDue cfg.interval last) := by
      have anchor : s.paced.lastFrame = some last := h
      unfold plan
      simp only [live,anchor,Option.getD_some,ite_true]
      rw [due]
      split
      · exact ⟨_,rfl,Nat.le_max_left ..⟩
      · split
        · exact ⟨_,rfl,Nat.min_le_left ..⟩
        · exact ⟨_,rfl,Nat.le_refl _⟩
    obtain ⟨w,hw,le⟩ := base
    unfold Host.plan
    split
    · exact ⟨w,hw,le⟩
    · refine ⟨_,rfl,?_⟩
      simp only [hw,Option.getD_some]
      exact Nat.le_trans (Nat.min_le_right ..) le

/-- Frame observers see grid points. -/
theorem cadence_frames : Spec.cadence_frames := by
  intro μ lim cfg subs s time last live h next point
  have step := Host.clock_frames cfg subs s time last live h
  change (if (s.clock.tick time).now < _ then next.frameAnchor = _ ∧ next.clock = _
    else next.frameAnchor = _ ∧ next.clock = _) at step
  have pace := pace_due (c := {s.clock.tick time with lastFrame := some last}) cfg.interval rfl
  have due : last + ({s.clock.tick time with lastFrame := some last} : Clock).gridPace cfg.interval =
      cadenceDue cfg.interval last := by
    have := pace.1
    rwa [Nat.max_eq_right pace.2] at this
  rw [due] at step
  have now : next.clock.now = max s.clock.now time := by
    split at step <;> rw [step.2] <;> rfl
  refine ⟨now,?_⟩
  change if next.clock.now < _ then _ else _
  have tick : (s.clock.tick time).now = max s.clock.now time := rfl
  rw [tick,← now] at step
  split at step
  · rename_i early
    rw [ite_eq_left early]
    exact ⟨step.1,by rw [step.2]; rfl⟩
  · rename_i late
    rw [ite_eq_right late]
    refine ⟨step.1,?_,?_⟩
    · simp only [point,now]; rw [step.2]; rfl
    · simp only [point,now]; rw [step.2]; rfl

private theorem beats (i cap : Duration) (xs : List Instant) : ∀ (c : Clock) (first : Instant),
    c.lastFrame = some first → first ≤ gridPoint i c.now →
    let r := cadenceBeats i cap c xs
    (r.2.map FrameInfo.time).Pairwise (· ≤ ·) ∧
    (∀ f ∈ r.2, f.delta ≤ cap ∧ c.animation ≤ f.time) ∧
    r.1.animation = c.animation + (r.2.map FrameInfo.delta).sum ∧
    ((∀ f ∈ r.2, f.delta < cap) → xs ≠ [] ∨ first = gridPoint i c.now →
      first + (r.1.animation - c.animation) = gridPoint i r.1.now) := by
  induction xs with
  | nil => intro c first _ _; simp [cadenceBeats]
  | cons t xs ih =>
    intro c first h ok
    let point := gridPoint i (max c.now t)
    let delta := min cap (point - first)
    let next : Clock := {now := max c.now t,lastFrame := some point,animation := c.animation + delta}
    have beat : (c.tick t).beat i cap = (next,⟨c.animation + delta,delta⟩) := by
      simp only [Clock.beat,Clock.frame,Clock.tick,h,Option.getD_some]; rfl
    have ahead : first ≤ point := Nat.le_trans ok (point_mono i (Nat.le_max_left ..))
    obtain ⟨sorted,bounds,sum,follow⟩ := ih next point rfl (Nat.le_refl _)
    simp only [cadenceBeats,beat]
    generalize cadenceBeats i cap next xs = r at sorted bounds sum follow ⊢
    refine ⟨?_,?_,?_,?_⟩
    · simp only [List.map_cons,List.pairwise_cons,List.mem_map]
      refine ⟨?_,sorted⟩
      rintro _ ⟨f,hf,rfl⟩
      exact (bounds f hf).2
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨Nat.min_le_left ..,Nat.le_add_right ..⟩
      · exact ⟨(bounds f hf).1,Nat.le_trans (Nat.le_add_right ..) (bounds f hf).2⟩
    · rw [sum]
      simp only [List.map_cons,List.sum_cons,next]
      exact Nat.add_assoc ..
    · intro uncut _
      have whole : delta = point - first := by
        have : delta < cap := uncut _ (List.mem_cons_self ..)
        simp only [delta,Instant,Duration] at *
        omega
      have rest := follow (fun f hf => uncut f (List.mem_cons_of_mem _ hf)) (.inr rfl)
      have grow : next.animation ≤ r.1.animation := by rw [sum]; exact Nat.le_add_right ..
      simp only [next,Instant,Duration] at *
      omega

/-- Steps are capped, add up, and follow the host clock. -/
theorem cadence_time : Spec.cadence_time := by
  intro c i cap first xs h ok some
  have run := beats i cap xs c first h ok
  generalize cadenceBeats i cap c xs = r at run ⊢
  obtain ⟨final,infos⟩ := r
  obtain ⟨sorted,bounds,sum,follow⟩ := run
  refine ⟨sorted,bounds,sum,fun uncut => ?_⟩
  have whole := follow uncut (.inl some)
  obtain ⟨_,lo,hi⟩ := point_spec i final.now
  refine ⟨whole,?_⟩
  simp only [Instant,Duration] at *
  omega

/-- On-time frames are one interval apart, and the fixed step follows them. -/
theorem cadence_steps : Spec.cadence_steps := by
  refine ⟨?_,?_⟩
  · intro c i cap point h multiple lo hi
    have m := next_multiple multiple 1
    rw [Nat.one_mul] at m
    have here : gridPoint i c.now = point + max 1 i :=
      point_eq m lo (by simp only [Instant,Duration] at *; omega)
    simp only [Clock.beat,Clock.frame,h,Option.getD_some,here]
    rw [Nat.add_sub_cancel_left]
  · intro g rate i last f h carry time k batch
    have steps : batch.steps + batch.dropped = (g.fraction + i * rate.hz) / 1000000000 := by
      change min rate.cap ((g.fraction + (f.time - g.last.getD f.time) * rate.hz) / 1000000000) +
        ((g.fraction + (f.time - g.last.getD f.time) * rate.hz) / 1000000000 - rate.cap) = _
      rw [h,time,Option.getD_some,Nat.add_sub_cancel_left]
      omega
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    rw [steps]
    simp only [k,Duration]
    omega

/-- The wait is the time to the earliest deadline. -/
theorem cadence_wait : Spec.cadence_wait := by
  intro t wake
  unfold Driver.Loop.remaining
  cases h : wake.reduceOption.min? with
  | none =>
    intro d hd
    have : wake.reduceOption = [] := List.min?_eq_none_iff.mp h
    have mem : d ∈ wake.reduceOption := by simpa [List.reduceOption] using hd
    rw [this] at mem
    exact List.not_mem_nil mem
  | some d =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    have back : some d ∈ wake := by simpa [List.reduceOption] using mem
    simp only [Option.map_some]
    refine ⟨Nat.min_le_left ..,?_,?_,?_⟩
    · intro x hx
      have := least x (by simpa [List.reduceOption] using hx)
      simp only [Instant,Duration] at *
      omega
    · intro short
      refine ⟨d,back,?_⟩
      simp only [Instant,Duration] at *
      omega
    · intro p hp
      refine ⟨_,by simp only [Driver.Loop.Plan.timeoutMs,hp,Option.map_some]; rfl,?_,?_⟩ <;>
      · simp only [Instant,Duration] at *
        omega

end LeanGtk.Proofs

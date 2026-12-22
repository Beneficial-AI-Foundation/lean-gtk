import LeanGtk.Spec.Correctness.AudioDevices

/-! # Proofs of `LeanGtk.Spec.Correctness.AudioDevices` (Plan.md §4.15 M-1, M-5, M-8, M-10,
M-11) -/

namespace LeanGtk.Proofs

open LeanGtk.Audio LeanGtk.Audio.Null LeanGtk.Audio.Session

/-- Two advances of a device are one. -/
private theorem advance_advance (dev : Device) (w : StreamKey → Bool) (a b : Nat) :
    (dev.advance w a).advance w b = dev.advance w (a + b) := by
  unfold Device.advance
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp]
  by_cases h : w l.key = true
  · have hk : (l.advance a).key = l.key := rfl
    simp only [h, ↓reduceIte, hk, l.advance_advance]
  · simp [h]

/-- By the split law of `FrameClock`. -/
theorem audio_null_device_does_not_drift : LeanGtk.Spec.audio_null_device_does_not_drift := by
  intro dev runs d ds
  constructor
  · induction ds generalizing d with
    | nil => simp
    | cons a ds ih =>
      rw [List.foldl_cons, advance_advance, ih, List.sum_cons, Nat.add_assoc]
  · unfold Device.advance
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    simp only [Function.comp]
    by_cases hr : runs l.key = true
    · have h := l.clock.advance_total l.rate d
      unfold FrameClock.total nsPerSecond at h
      simp only [hr, ↓reduceIte, Line.advance, Prod.mk.injEq, true_and]
      exact h
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Advances after a run are a run. -/
private theorem foldl_advance_eq_run {lim : Limits} (r : Rig lim) (ops : List Rig.Op)
    (ds : List Nat) : ds.foldl Rig.advance (r.run ops) = r.run (ops ++ ds.map .advance) := by
  unfold Rig.run
  rw [List.foldl_append, List.foldl_map]
  rfl

/-- What time does to an entry of a reachable rig, by `Rig.plays_run`. -/
private theorem plays {lim : Limits} {r : Rig lim} (hh : Rig.Holds r) {e : Entry lim}
    (he : e ∈ r.session.entries) (hw : e.stream.wantsTime = true) :
    ∃ l ∈ r.device.lines, l.rate = e.stream.spec.rate ∧ ∀ ds : List Nat,
      ∃ e' ∈ (ds.foldl Rig.advance r).session.entries, e'.key = e.key ∧ e'.id = e.id ∧
        Rig.Plays e.stream e'.stream (l.due ds.sum) := by
  have hf := findKey_of_mem he
  obtain ⟨l, hl, hr⟩ := hh.line he
    (Stream.not_closed_of_serving (Stream.serving_of_wantsTime hw))
  refine ⟨l, (Device.find_some hl).1, hr, fun ds => ?_⟩
  obtain ⟨st, h1, h2⟩ := Rig.plays_run ds r hh hf hl hw
  exact ⟨_, (findKey_some h1).1, rfl, rfl, h2⟩

/-- Restates `Rig.plays_run`. -/
theorem audio_null_device_plays_the_frames_due :
    LeanGtk.Spec.audio_null_device_plays_the_frames_due := by
  intro lim output limit ops r e he hw
  obtain ⟨l, _, hr, h⟩ := plays (Rig.holds_run output limit ops) he hw
  refine ⟨l.clock.rem, l.wf, ?_⟩
  intro ds r' n
  obtain ⟨e', h1, h2, h3, h4⟩ := h ds
  have hn : l.due ds.sum = n := by
    show (l.clock.rem + ds.sum * l.rate) / nsPerSecond = _
    rw [hr]; rfl
  rw [hn] at h4
  exact ⟨e', h1, h2, h3, h4.contents, h4.delivered, h4.accepted, h4.dropped⟩

/-- By `Rig.plays_run`, with all queued frames due. -/
theorem audio_null_device_drains_end : LeanGtk.Spec.audio_null_device_drains_end := by
  intro lim output limit ops r e he hp hs hn ds ht r'
  have hc : e.stream.isClosed = false := by simp [Stream.isClosed, hp]
  have hw : e.stream.wantsTime = true := by
    have : e.stream.hasFrames = true :=
      (hasFrames_iff _).mpr ⟨hs, hn, hc, fun h => e.stream.not_draining_empty ⟨hp, h⟩⟩
    simp [Stream.wantsTime, this]
  obtain ⟨l, _, hr, h⟩ := plays (Rig.holds_run output limit ops) he hw
  obtain ⟨e', h1, h2, _, h4⟩ := h ds
  have hdue : e.stream.contents.length ≤ l.due ds.sum := by
    show _ ≤ (l.clock.rem + ds.sum * l.rate) / nsPerSecond
    rw [Nat.le_div_iff_mul_le nsPerSecond_pos, hr]
    exact Nat.le_trans ht (Nat.le_add_left _ _)
  have hph : e'.stream.phase = .closed true := by
    rw [h4.phase]; simp only [hp, hdue, and_self, ↓reduceIte]
  have hcl : e'.stream.isClosed = true := by simp [Stream.isClosed, hph]
  have hrun : r' = (Rig.start lim output limit).run (ops ++ ds.map .advance) :=
    foldl_advance_eq_run _ _ _
  refine ⟨e', h1, h2, hph, ?_, e'.stream.closed_empty _ hph, ?_, h4.dropped, ?_, ?_⟩
  · simp [Stream.status, Stream.state, hcl]
  · rw [h4.delivered, Nat.min_eq_right hdue]
  · intro x hx hk
    have hh : Rig.Holds r' := hrun ▸ Rig.holds_run output limit _
    have h5 := hh x.key
    rw [Device.find_of_mem hx] at h5
    obtain ⟨y, hy, hyk, hyc, _⟩ := openRate_eq_some.mp h5.symm
    have : y = e' := eq_of_key r'.session.wf.keys hy h1 (hyk.trans (hk.trans h2.symm))
    rw [this, hcl] at hyc; cases hyc
  · rw [hrun]; exact Rig.leaving_run output limit _

/-- By the definition of the device. -/
theorem audio_null_device_answers_at_once :
    LeanGtk.Spec.audio_null_device_answers_at_once := by
  intro dev k
  have hd : ∀ l ∈ (dev.drop k).lines, l.key ≠ k := by
    intro l hl; simpa using (List.mem_filter.mp hl).2
  refine ⟨?_, rfl, rfl, hd, hd, fun _ => rfl, rfl, rfl⟩
  intro id spec latency cap
  refine ⟨rfl, ?_⟩
  show (((dev.drop k).lines ++ [Line.new k spec latency]).filter _).map _ = _
  have : (dev.drop k).lines.filter (·.key == k) = [] :=
    List.filter_eq_nil_iff.mpr fun l hl => by simpa using hd l hl
  rw [List.filter_append, this]
  simp [Line.new]

/-- By `Rig.round_round`, `Rig.holds_run` and `Rig.leaving_run`. -/
theorem audio_rig_settles : LeanGtk.Spec.audio_rig_settles := by
  intro lim
  refine ⟨fun r i => ⟨Rig.round_round r i, rfl⟩, ?_⟩
  intro output limit ops r
  have hh : Rig.Holds r := Rig.holds_run output limit ops
  refine ⟨?_, hh.length_le, Rig.leaving_run output limit ops⟩
  intro k rate
  rw [← openRate_eq_some, ← hh k, Option.map_eq_some_iff]
  constructor
  · rintro ⟨l, hl, rfl, hr⟩; exact ⟨l, Device.find_of_mem hl, hr⟩
  · rintro ⟨l, hl, hr⟩
    obtain ⟨h1, h2⟩ := Device.find_some hl
    exact ⟨l, h1, h2, hr⟩

/-- By `Rig.reached_run`, `Session.History.traced` and `Stream.History.faithful`. -/
theorem audio_capture_keeps_what_was_sent :
    LeanGtk.Spec.audio_capture_keeps_what_was_sent := by
  intro lim output limit ops r
  obtain ⟨is, h1, h2, h3, h4, h5⟩ := Rig.reached_run (lim := lim) output (some limit) ops
  obtain ⟨c, hc, hl⟩ := Option.map_eq_some_iff.mp h3
  refine ⟨c, is, hc, h1, h2, ?_⟩
  intro e he
  replace he : e ∈ (Session.History.run
    { session := Session.empty lim output } is).session.entries := by rw [h2]; exact he
  obtain ⟨spec, cfg, st0, hs, t1, t2⟩ := (Session.History.traced output is).entry e he
  refine ⟨spec, cfg, st0, hs, t1, ?_, ?_⟩
  · have := (Stream.History.faithful hs ((Session.History.run
      { session := Session.empty lim output } is).ops e.key)).sent
    rw [t1] at this
    exact this
  · have hsent := h4 c hc e.key
    rw [← t2] at hsent
    cases hf : c.find e.key with
    | none => rw [hf] at hsent; exact hsent
    | some t =>
      rw [hf] at hsent
      obtain ⟨g1, g2, g3⟩ : t.Keeps c.limit _ := hsent
      have he' : e ∈ r.session.entries := by rw [h2] at he; exact he
      obtain ⟨n1, n2⟩ := (h5 c hc e.key t hf).2 e (findKey_of_mem he')
      refine ⟨n1, n2, ?_, g1⟩
      rw [← length_data_toList, g2, ← hl]
      exact g3

/-- By `Rig.advance_of_not_needsClock` and `Rig.nextTick_of_needsTick`. -/
theorem audio_null_device_rests : LeanGtk.Spec.audio_null_device_rests := by
  intro lim
  refine ⟨fun r h => Rig.nextTick_of_not_needsTick h, fun r h =>
    ⟨Rig.nextTick_of_not_needsTick (needsTick_of_not_needsClock h),
      Rig.advance_of_not_needsClock h⟩, ?_⟩
  intro output limit ops r h
  exact Rig.nextTick_of_needsTick (Rig.holds_run output limit ops) h

/-- By the laws of `Stream.take` and `Stream.feed`: both move the same frames. -/
theorem audio_credit_and_demand_agree : LeanGtk.Spec.audio_credit_and_demand_agree := by
  intro lim st n hs hn
  have hq : st.contents.length = st.queue.queued := Queue.length_contents st.queue
  have hle : n ≤ lim.audioQueue := Nat.le_trans hn (Rig.length_contents_le st)
  have hm : (st.moved n).length = n := by
    simp only [Stream.moved, hs, ↓reduceIte, List.length_take]; omega
  have h1 := st.handed_take (st.deviceSpec.bytesOfFrames n)
  have h2 := st.handed_feed n
  rw [Spec.framesOfBytes_bytesOfFrames] at h1
  have hu : ¬ (st.alert = true ∧ st.queue.queued < n) := by omega
  simp only [hu, ↓reduceIte] at h2
  have hc := List.append_cancel_left (h1.contents.trans h2.contents.symm)
  have hph : (st.take (st.deviceSpec.bytesOfFrames n)).2.phase = (st.feed n).2.phase := by
    rw [h1.phase, h2.phase, hc]
  refine ⟨(st.feed n).1, (st.feed n).2, by simp only [Stream.demand, hle, ↓reduceIte], ?_, hc,
    ?_, hph⟩
  · have hf : framesOf (st.take (st.deviceSpec.bytesOfFrames n)).1 = framesOf (st.feed n).1 := by
      rw [st.framesOf_take, st.framesOf_feed, Spec.framesOfBytes_bytesOfFrames, hm]
      simp
    refine Pcm.ext ?_ ?_
    · rw [st.spec_take, st.spec_feed]
    · apply byteArray_eq_of_toList
      rw [← flatten_framesOf, ← flatten_framesOf, hf]
  · have hqq : ∀ s : Stream lim, s.status.queued = s.contents.length :=
      fun s => (Queue.length_contents s.queue).symm
    have hstate : ∀ s : Stream lim, s.phase = (st.feed n).2.phase →
        s.failure = st.failure → s.paused = st.paused → s.started = st.started →
        s.status.state = (st.feed n).2.status.state := by
      intro s a1 a2 a3 a4
      obtain ⟨_, _, _, _, c5, c6, c7, _⟩ := h2.config
      simp only [Stream.status, Stream.state, Stream.isClosed, a1, a2, a3, a4, c5, c6, c7]
    obtain ⟨_, _, _, _, c5, c6, c7, _⟩ := h1.config
    have e1 := hstate _ hph c7 c5 c6
    have e2 := h1.accepted.trans h2.accepted.symm
    have e3 := h1.delivered.trans h2.delivered.symm
    have e4 : (st.take (st.deviceSpec.bytesOfFrames n)).2.status.queued =
        (st.feed n).2.status.queued := by rw [hqq, hqq, hc]
    have e5 := h1.dropped.trans h2.dropped.symm
    have e6 := h1.underruns.trans h2.underruns.symm
    generalize (st.take (st.deviceSpec.bytesOfFrames n)).2.status = a at e1 e2 e3 e4 e5 e6 ⊢
    generalize (st.feed n).2.status = b at e1 e2 e3 e4 e5 e6 ⊢
    cases a; cases b
    simp_all

end LeanGtk.Proofs

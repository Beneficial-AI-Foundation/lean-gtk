import LeanGtk.Spec.Correctness.AudioDelivery

/-!
# Proofs of `LeanGtk.Spec.Correctness.AudioDelivery` (Plan.md §4.15 M-5, M-8, M-10)

The statements over histories come from `Audio.Stream.History.faithful`, which relates every
history of a stream to a history of its queue; the others restate lemmas proved next to the
code in `Audio/Stream.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Audio

/-- By `Stream.History.faithful` and `Queue.History.Accounted.played_sublist`. -/
theorem audio_stream_sends_what_was_queued :
    LeanGtk.Spec.audio_stream_sends_what_was_queued := by
  intro lim s cfg device st hc ops
  have f := Stream.History.faithful hc ops
  obtain ⟨c1, c2, _⟩ := Stream.History.run_config { stream := st } ops
  obtain ⟨_, e1, e2, _⟩ := Stream.create_eq_ok hc
  obtain ⟨q, a1, a2, a3, _, a5⟩ := f.account
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := f.sent
    rw [c1, c2] at h1
    rw [show ({ stream := st } : Stream.History lim).stream = st from rfl, e1, e2] at h1
    refine h1.trans ?_
    congr 1
  · unfold Stream.History.played
    congr 1
  · have h1 := a5.played_sublist
    rw [a1, a2, a3] at h1
    exact h1
  · intro h0
    have h1 := a5.lossless (by rw [a1]; exact h0)
    rw [a1, a2, a3] at h1
    exact h1

/-- By `Stream.History.Plain.run`, `Stream.History.flatMap_plain` and
`Stream.History.faithful`. -/
theorem audio_stream_passes_bytes_through :
    LeanGtk.Spec.audio_stream_passes_bytes_through := by
  intro lim s cfg st hc ops hg hd h h0
  have f := Stream.History.faithful hc ops
  obtain ⟨c1, c2, _⟩ := Stream.History.run_config { stream := st } ops
  obtain ⟨_, e1, e2, _, _, _, e7, _⟩ := Stream.create_eq_ok hc
  have p0 : Stream.History.Plain ({ stream := st } : Stream.History lim) :=
    ⟨e7, fun x hx => by cases hx⟩
  obtain ⟨_, p2⟩ := p0.run ops hg hd
  rw [c1] at p2
  have h1 := f.sent
  rw [c1, c2] at h1
  rw [show ({ stream := st } : Stream.History lim).stream = st from rfl, e1, e2,
    Stream.History.flatMap_plain s _ (e1 ▸ p2)] at h1
  have h2 := (audio_stream_sends_what_was_queued lim s cfg _ st hc ops).2.2.2 h0
  have key : h.sent ++ h.stream.contents.flatten = h.written.flatten := by
    rw [← h2, List.flatten_append]
    exact congrArg (· ++ _) h1
  refine ⟨key, ⟨_, key⟩, ?_⟩
  intro hcl
  have h3 : h.stream.contents = [] := by
    unfold Stream.isClosed at hcl
    split at hcl
    · rename_i d hp
      have := h.stream.closed_empty d hp
      rw [← Queue.length_contents] at this
      exact List.length_eq_zero_iff.mp this
    · cases hcl
  rw [h3, List.flatten_nil, List.append_nil] at key
  exact key

/-- By `Stream.History.faithful` and the bounds in the type of the queue. -/
theorem audio_stream_status_accounts_for_every_frame :
    LeanGtk.Spec.audio_stream_status_accounts_for_every_frame := by
  intro lim s cfg device st hc ops
  have f := Stream.History.faithful hc ops
  obtain ⟨_, _, _, c4, _⟩ := Stream.History.run_config { stream := st } ops
  obtain ⟨_, _, _, _, e5, _⟩ := Stream.create_eq_ok hc
  obtain ⟨q, a1, a2, a3, a4, a5⟩ := f.account
  have h1 := a5.accepted
  have h2 := a5.delivered
  have h3 := a5.underruns
  rw [a1] at h1 h2 h3
  refine ⟨Queue.accepted_eq _, Queue.queued_le_cap _, c4.trans e5, Queue.cap_le _,
    h1.trans (by rw [a2]), h2.trans (by rw [a3]), (Queue.length_contents _).symm, ?_⟩
  rw [← a4, ← h3]
  rfl

/-- By `framesOf_render`, `render_eq_renderFast` and `render_silence`. -/
theorem audio_stream_renders_each_frame : LeanGtk.Spec.audio_stream_renders_each_frame := by
  refine ⟨fun d gain p => ⟨rfl, frames_render d gain p, ?_⟩, ?_, render_silence⟩
  · rw [framesOf_render]
    rfl
  · intro p
    rw [render_eq_renderFast]
    have h : (65536 : Nat) = unityGain := rfl
    simp only [renderFast, h, ↓reduceIte, Spec.deviceFormat, and_self]

/-- The frames `Stream.moved` names, written out. -/
private theorem moved_eq {lim : Limits} (st : Audio.Stream lim) (n : Nat) :
    st.moved n = if st.started = true ∧ st.paused = false ∧ st.isClosed = false then
      st.contents.take n else [] := by
  simp [Stream.moved, Stream.serving, and_assoc]

/-- By `Stream.framesOf_take`, `Stream.size_take_le` and `Stream.handed_take`. -/
theorem audio_stream_take_stays_within_credit :
    LeanGtk.Spec.audio_stream_take_stays_within_credit := by
  intro lim st credit
  have hh := st.handed_take credit
  have hf := st.framesOf_take credit
  rw [moved_eq] at hh hf
  refine ⟨st.spec_take credit, st.size_take_le credit, ?_, ?_, hh.contents, hh.accepted,
    hh.delivered, hh.dropped, hh.underruns⟩
  · rw [Pcm.size_eq, Stream.spec_take, ← length_framesOf, hf, List.length_map]
    rfl
  · rw [← flatten_framesOf, hf, List.flatMap_def]
    rfl

/-- By `Stream.framesOf_feed` and `Stream.handed_feed`. -/
theorem audio_stream_demand_is_exact : LeanGtk.Spec.audio_stream_demand_is_exact := by
  intro lim st n
  constructor
  · intro hn
    simp only [Stream.demand, Nat.not_le.mpr hn, ↓reduceIte]
  · intro hn
    refine ⟨(st.feed n).1, (st.feed n).2, by simp only [Stream.demand, hn, ↓reduceIte], ?_⟩
    have hh := st.handed_feed n
    have hf := st.framesOf_feed n
    have hl := st.length_moved_le n
    have hu := hh.underruns
    rw [moved_eq] at hh hf hl
    refine ⟨st.spec_feed n, ?_, hf, hh.contents, hh.accepted, hh.delivered, hh.dropped, ?_⟩
    · rw [← length_framesOf, hf, List.length_append, List.length_map, List.length_replicate]
      omega
    · rw [hu]
      congr 1
      have e : st.alert = true ↔
          (st.started = true ∧ st.paused = false ∧ st.phase = .live ∧ st.primed = true ∧
            st.dry = false) := by
        unfold Stream.alert Stream.expecting Stream.serving Stream.isClosed
        cases st.phase <;> simp [and_assoc]
      simp only [e]
      rfl

/-- What one operation of a gap does: it never clears `dry`, and it counts only when it sets it. -/
private theorem gap_step {lim : Limits} (h : Stream.History lim) (op : Stream.Op)
    (hu : op ≠ .underflow) (hw : ∀ b, op = .write b → b.size = 0) :
    (h.stream.dry = true → (h.step op).stream.dry = true ∧
      (h.step op).stream.status.underruns = h.stream.status.underruns) ∧
    ((h.step op).stream.status.underruns = h.stream.status.underruns ∨
      (h.step op).stream.dry = true ∧
        (h.step op).stream.status.underruns = h.stream.status.underruns + 1) := by
  cases op with
  | underflow => exact absurd rfl hu
  | write b =>
    have h0 := hw b rfl
    unfold Stream.History.step
    dsimp only
    split
    · rename_i st' hs
      obtain ⟨_, p, _, hb, _, _, _, _, rfl⟩ := Stream.write_eq_ok hs
      have : p.frames = 0 := by
        have : p.bytes.size = 0 := by rw [← length_data_toList, hb, length_data_toList, h0]
        unfold Pcm.frames Spec.framesOfBytes
        rw [this]; exact Nat.zero_div _
      exact ⟨fun hd => ⟨by simp [this, hd], rfl⟩, .inl rfl⟩
    · exact ⟨fun hd => ⟨hd, rfl⟩, .inl rfl⟩
  | demand n =>
    unfold Stream.History.step Stream.demand
    by_cases hq : n ≤ lim.audioQueue
    · simp only [hq, ↓reduceIte]
      have hh := (h.stream.handed_feed n).underruns
      rcases h.stream.feed_cases n with ⟨_, e⟩ | ⟨_, ha, hle, e⟩ | ⟨_, ha, hle, e⟩
      · rw [e]; exact ⟨fun hd => ⟨hd, rfl⟩, .inl rfl⟩
      · have hd : h.stream.dry = false := by
          unfold Stream.alert at ha; revert ha; cases h.stream.dry <;> simp
        refine ⟨fun h' => (by rw [hd] at h'; cases h'), ?_⟩
        by_cases hn : h.stream.queue.queued < n
        · refine .inr ⟨by rw [e]; exact decide_eq_true hn, ?_⟩
          rw [hh]; simp only [ha, hn, and_self, ↓reduceIte]
        · refine .inl ?_
          rw [hh]; simp only [hn, and_false, ↓reduceIte, Nat.add_zero]
      · simp only [ha, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at hh
        exact ⟨fun hd => ⟨by rw [e]; exact hd, hh⟩, .inl hh⟩
    · simp only [hq, ↓reduceIte]
      exact ⟨fun hd => ⟨hd, trivial⟩, .inl trivial⟩
  | take c =>
    have hh := (h.stream.handed_take c).underruns
    refine ⟨fun hd => ⟨?_, hh⟩, .inl hh⟩
    show (h.stream.take c).2.dry = true
    rcases h.stream.take_cases c with ⟨e, _⟩ | ⟨_, _, e, _⟩ <;> rw [e] <;> exact hd
  | stop d =>
    unfold Stream.History.step Stream.stop
    dsimp only
    split
    · exact ⟨fun hd => ⟨hd, rfl⟩, .inl rfl⟩
    · split <;> exact ⟨fun hd => ⟨hd, rfl⟩, .inl rfl⟩
  | _ => exact ⟨fun hd => ⟨hd, rfl⟩, .inl rfl⟩

/-- By `gap_step` along the operations. -/
theorem audio_stream_one_underrun_per_gap :
    LeanGtk.Spec.audio_stream_one_underrun_per_gap := by
  intro lim st
  refine ⟨?_, ?_, ?_⟩
  · intro ops
    suffices key : ∀ h : Stream.History lim,
        (∀ op ∈ ops, op ≠ .underflow ∧ ∀ b, op = .write b → b.size = 0) →
        (h.run ops).stream.status.underruns ≤ h.stream.status.underruns + 1 ∧
          (h.stream.dry = true →
            (h.run ops).stream.status.underruns = h.stream.status.underruns) from key _
    induction ops with
    | nil => intro h _; exact ⟨Nat.le_succ _, fun _ => rfl⟩
    | cons op ops ih =>
      intro h ho
      obtain ⟨h1, h2⟩ := ho op List.mem_cons_self
      obtain ⟨a, b⟩ := gap_step h op h1 h2
      obtain ⟨c, d⟩ := ih (h.step op) fun x hx => ho x (List.mem_cons_of_mem _ hx)
      show ((h.step op).run ops).stream.status.underruns ≤ _ ∧
        (_ → ((h.step op).run ops).stream.status.underruns = _)
      refine ⟨?_, fun hd => (d (a hd).1).trans (a hd).2⟩
      rcases b with b | ⟨b1, b2⟩
      · omega
      · have := d b1; omega
  · rintro ⟨h1, h2, h3, h4⟩
    have he : st.expecting = true := by
      simp [Stream.expecting, Stream.serving, Stream.isClosed, h1, h2, h3, h4]
    refine ⟨?_, fun hq => ?_⟩
    · intro n p st' hd hq
      unfold Stream.demand at hd
      split at hd
      · have h' : (st.feed n).2 = st' := congrArg Prod.snd (Except.ok.inj hd)
        subst h'
        rcases st.feed_cases n with ⟨hs, _⟩ | ⟨_, _, _, e⟩ | ⟨_, ha, _, e⟩
        · unfold Stream.expecting at he; rw [hs] at he; cases he
        · rw [e]; exact decide_eq_true hq
        · rw [e]
          show st.dry = true
          unfold Stream.alert at ha; rw [he] at ha
          revert ha; cases st.dry <;> simp
      · cases hd
    · have : st.queue.queued = 0 := hq
      simp [Stream.deviceUnderflow, he, this]
  · intro b st' hs hb
    obtain ⟨_, p, hp, hx, _, _, _, _, rfl⟩ := Stream.write_eq_ok hs
    have : p.frames ≠ 0 := by
      intro h0
      have h1 : p.bytes.size = b.size := by
        rw [← length_data_toList, hx, length_data_toList]
      exact hb (by rw [← h1, p.size_eq, h0]; exact Nat.zero_mul _)
    simp [this]

/-- By `Stream.take_of_quiescent`. -/
theorem audio_stream_quiescent_sends_nothing :
    LeanGtk.Spec.audio_stream_quiescent_sends_nothing := by
  intro lim st
  constructor
  · have e : st.contents = [] ↔ st.queue.queued = 0 := by
      rw [← Queue.length_contents, List.length_eq_zero_iff]; rfl
    simp [Stream.quiescent, e, or_assoc]
  · intro h credit
    rw [Stream.take_of_quiescent h]
    exact ⟨rfl, rfl⟩

/-- By `Stream.write_isOk_iff`, `Stream.write_eq_ok` and `Queue.contents_write`. -/
theorem audio_stream_write_is_checked : LeanGtk.Spec.audio_stream_write_is_checked := by
  intro lim st b
  refine ⟨st.write_isOk_iff b, ?_⟩
  intro st' h
  obtain ⟨hl, p, hs, hb, _, _, h1, h2, rfl⟩ := Stream.write_eq_ok h
  refine ⟨framesOf p, by rw [flatten_framesOf, hb], ?_, Queue.contents_write _ p hs, ?_, rfl,
    rfl, rfl⟩
  · intro f hf
    rw [length_of_mem_framesOf hf, hs]
  · rw [length_framesOf]
    rfl

/-- By unfolding `Stream.stop`, and by `Stream.handed_take` and `Stream.handed_feed`. -/
theorem audio_stream_stop_drains_or_drops :
    LeanGtk.Spec.audio_stream_stop_drains_or_drops := by
  intro lim st
  have e : st.contents = [] ↔ st.queue.queued = 0 := by
    rw [← Queue.length_contents, List.length_eq_zero_iff]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simp only [Stream.stop, h, Bool.false_eq_true, ↓reduceIte, e]
    exact ⟨rfl, rfl, trivial, trivial, rfl⟩
  · intro h
    refine ⟨?_, fun d => by simp only [Stream.stop, h, ↓reduceIte]⟩
    unfold Stream.isClosed at h
    split at h
    · rename_i d hp; exact e.mpr (st.closed_empty d hp)
    · cases h
  · intro d b
    have hp : (st.stop d).phase ≠ .live := by
      unfold Stream.stop
      split
      · rename_i h
        intro hl
        simp [Stream.isClosed, hl] at h
      · split
        · dsimp only
          split <;> simp
        · simp
    simp only [Stream.write, hp, ↓reduceDIte]
  · intro hd
    constructor
    · intro c
      have := (st.handed_take c).phase
      simpa only [hd, true_and] using this
    · intro n p st' h
      unfold Stream.demand at h
      split at h
      · have h' := Except.ok.inj h
        have h2 : (st.feed n).2 = st' := congrArg Prod.snd h'
        have := (st.handed_feed n).phase
        rw [h2] at this
        simpa only [hd, true_and] using this
      · cases h

/-- By unfolding `Stream.deviceFailed`. -/
theorem audio_stream_survives_a_failed_device :
    LeanGtk.Spec.audio_stream_survives_a_failed_device := by
  intro lim st reason
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [Stream.deviceFailed, Stream.serving, Stream.isClosed]

/-- By `Stream.create_isOk_iff` and `Stream.create_eq_ok`. -/
theorem audio_stream_creation : LeanGtk.Spec.audio_stream_creation := by
  intro lim s cfg device
  refine ⟨Stream.create_isOk_iff lim s cfg device, ?_⟩
  intro st h
  obtain ⟨_, h2, h3, h4, h5, h6, h7, _, h9, h10, _⟩ := Stream.create_eq_ok h
  exact ⟨h2, h3, h4, h5, h6, h7, h9, h10⟩

/-- By unfolding, and `Stream.phase_settle` for the flush. -/
theorem audio_stream_controls_move_no_frame :
    LeanGtk.Spec.audio_stream_controls_move_no_frame := by
  intro lim st p g
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have h := st.phase_settle st.queue.flush false (Nat.zero_le _)
  have e : (st.settle st.queue.flush false (Nat.zero_le _)).contents = [] := rfl
  simp only [e, and_true] at h
  exact h

end LeanGtk.Proofs

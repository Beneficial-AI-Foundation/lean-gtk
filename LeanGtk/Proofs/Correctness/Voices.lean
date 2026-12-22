import LeanGtk.Spec.Correctness.Voices

/-!
# Proofs of `LeanGtk.Spec.Correctness.Voices` (M-2, M-3, M-4, M-5)

The laws of one voice (`Voice.advance_add`, `Voice.advance_once`, `Voice.advance_loop`) and of
the pool (`Voices.renderFrames_add`, `Voices.sample_renderFrames`) are proved next to the code
in `Audio/Voices.lean`; the theorems here put them in terms of `play` and `render`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Audio

/-- The mix of the voices as a sum over the voices. -/
private theorem mixLevel_inputs {s : Audio.Spec} (vs : List (Voice s)) (n f c : Nat) :
    mixLevel (Voices.inputs vs n) f c = max (-32768) (min 32767
      ((vs.map fun v => (v.advance n).1.sample f c * (v.gain : Int)).sum / 65536)) := by
  unfold mixLevel Voices.inputs
  rw [mixTotal_eq, List.map_map]
  rfl

/-- A pool with no voices has the empty list. -/
private theorem list_nil {lim : Limits} {s : Audio.Spec} {p : Voices lim s} (h : p.count = 0) :
    p.list = [] := List.eq_nil_of_length_eq_zero h

/-- From `Voices.render_eq`. -/
theorem voices_render_exact_frames : LeanGtk.Spec.voices_render_exact_frames := by
  intro lim s p n
  refine ⟨fun h => ⟨(p.renderFrames n).1, (p.renderFrames n).2, ?_, p.spec_renderFrames n,
    p.frames_renderFrames n, ?_⟩, fun h => ?_⟩
  · exact (p.render_eq_ok_iff n _).mpr ⟨h, rfl⟩
  · rw [Pcm.size_eq_frames_channels_width, p.frames_renderFrames, p.spec_renderFrames]
  · have h' : ¬ n ≤ lim.audioQueue := by omega
    rw [p.render_eq]; simp only [h', ↓reduceIte]

/-- From `Voices.renderFrames_add`. -/
theorem voices_render_chunks_equal_whole : LeanGtk.Spec.voices_render_chunks_equal_whole := by
  intro lim s p a b h
  have hs : ((p.renderFrames a).2.renderFrames b).1.spec = (p.renderFrames a).1.spec := by
    rw [Voices.spec_renderFrames, Voices.spec_renderFrames]
  exact ⟨_, _, _, _, hs, (p.render_eq_ok_iff a _).mpr ⟨by omega, rfl⟩,
    (Voices.render_eq_ok_iff _ b _).mpr ⟨by omega, rfl⟩,
    (p.render_eq_ok_iff (a + b) _).mpr ⟨h, (p.renderFrames_add a b hs).symm⟩⟩

/-- From `Voices.renderFrames_nil`. -/
theorem voices_empty_pool_is_silent : LeanGtk.Spec.voices_empty_pool_is_silent :=
  fun _ _ p n h hn => (p.render_eq_ok_iff n _).mpr
    ⟨hn, (Voices.renderFrames_nil (list_nil h) n).symm⟩

/-- From `Voices.sample_renderFrames`. -/
theorem voices_render_is_mix_of_voices : LeanGtk.Spec.voices_render_is_mix_of_voices := by
  intro lim s p q n out h f c hf hc
  have e : out = (p.renderFrames n).1 := congrArg Prod.fst ((p.render_eq_ok_iff n _).mp h).2
  rw [e, p.sample_renderFrames hf hc, mixLevel_inputs]

/-- A buffer that repeats another is its `cycle`. -/
private theorem eq_cycle {b long : Pcm} (h : LeanGtk.Spec.Parts.Repeats b long) :
    long = b.cycle 0 long.frames := by
  refine Pcm.ext_sample ?_ ?_ ?_
  · rw [h.1, Pcm.spec_cycle]
  · rw [Pcm.frames_cycle]
  · intro f c hf _
    rw [Pcm.sample_cycle b 0 hf, Nat.zero_add, h.2 f c hf]

/-- From `Voice.advance_once` and `Voice.advance_loop`. -/
theorem voices_voice_is_resampled_clip : LeanGtk.Spec.voices_voice_is_resampled_clip := by
  intro lim s p q c cfg h hp
  obtain ⟨_, _, rfl, _, r, hr, hl⟩ := Voices.play_eq_ok hp
  obtain ⟨_, _, h1, h2⟩ := voiceStep_ok p.spec_ok.rate_pos c.valid.rate_pos hr
  have hf := p.fresh_newVoice c cfg r
  refine ⟨p.newVoice c cfg r, r, hl, rfl, rfl, h1, h2, fun ho n f k hn => ?_,
    fun ho hc long hrep n f k hn hle => ?_⟩
  · rw [Voice.advance_once hf ho n, Gain.sample_take _ hn]
    rfl
  · have hle' : n ≤ r.outputs 0 long.frames := by
      unfold Ratio.outputs; rw [Nat.zero_add]; exact hle
    have e := Voice.advance_loop hf ho hc (n := n) (k := long.frames) hle'
    have ec : (p.newVoice c cfg r).clip.cycle 0 long.frames = long := (eq_cycle hrep).symm
    rw [e, ec, Gain.sample_take _ hn]
    rfl

/-- The output of a new voice that is alone in the pool, at unity gain. -/
private theorem sample_single {lim : Limits} {s : Audio.Spec} {p q r : Voices lim s}
    {c : Clip lim} {cfg : PlayConfig} {h : VoiceId} {n : Nat} {out : Pcm} (h0 : p.count = 0)
    (hg : cfg.gain = 65536) (hp : p.play c cfg = .ok (h, q)) (hr : q.render n = .ok (out, r)) :
    out.spec = s ∧ out.frames = n ∧ ∃ step,
      voiceStep s.rate c.pcm.spec.rate cfg.speed = .ok step ∧
      (p.newVoice c cfg step).Fresh ∧
      ∀ f k : Nat, f < n → k < s.channels.count → out.sample f k =
        s.format.quantize (((p.newVoice c cfg step).advance n).1.sample f k) := by
  obtain ⟨_, _, _, _, step, hs, hl⟩ := Voices.play_eq_ok hp
  have e : out = (q.renderFrames n).1 := congrArg Prod.fst ((q.render_eq_ok_iff n _).mp hr).2
  subst e
  rw [list_nil h0, List.nil_append] at hl
  exact ⟨q.spec_renderFrames n, q.frames_renderFrames n, step, hs, p.fresh_newVoice c cfg step,
    fun f k hf hk => Voices.sample_renderFrames_single hl hg hf hk⟩

/-- Equal rates and normal speed give ratio 1. -/
private theorem step_one {rate : Nat} {step : Ratio} (hr : 0 < rate)
    (h : voiceStep rate rate ⟨1, 1, by decide, by decide⟩ = .ok step) : step.num = step.den := by
  have h1 := (voiceStep_ok hr hr h).2.2.1
  simp only [Nat.mul_one] at h1
  rw [Nat.mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left hr h1

/-- A clip in the format of the pool goes through the voice unchanged. -/
private theorem quantize_through {b : Pcm} {step : Ratio} (h1 : step.num = step.den) (f : Nat)
    {k : Nat} (hk : k < b.spec.channels.count) :
    b.spec.format.quantize (((b.convert b.spec.channels .s16le).resampleChunk step
      b.spec.rate {}).2.sample f k) = b.sample f k := by
  have e : ((b.convert b.spec.channels .s16le).resampleChunk step b.spec.rate {}).2 =
      b.convert b.spec.channels .s16le := Pcm.resampleChunk_one step h1 _
  rw [e]
  by_cases hf : f < b.frames
  · rw [Pcm.sample_convert _ hf hk, Pcm.remix_same rfl,
      SampleFormat.quantize_of_carries (SampleFormat.carries_s16le (b.sample_inRange f k))]
    exact SampleFormat.quantize_of_carries (b.carries_sample f k)
  · rw [Pcm.sample_of_frame_ge (p := b.convert _ _) k (by rw [Pcm.frames_convert]; omega),
      Pcm.sample_of_frame_ge k (by omega), SampleFormat.quantize_zero]

/-- The clip itself, then silence. -/
theorem voices_single_voice_is_clip : LeanGtk.Spec.voices_single_voice_is_clip := by
  intro lim s p q r c h n out hs h0 hp hr
  obtain ⟨e1, e2, step, h1, hf, h2⟩ := sample_single h0 rfl hp hr
  have hsp : c.pcm.spec = s := hs.symm.trans (Pcm.spec_silence s n)
  subst hsp
  have h3 := step_one c.valid.rate_pos h1
  refine Pcm.ext_sample ?_ ?_ ?_
  · rw [e1]; rfl
  · rw [e2, Pcm.frames_take, Pcm.frames_append, Pcm.frames_silence]; omega
  · intro f k hfn hk
    rw [e2] at hfn
    rw [e1] at hk
    rw [h2 f k hfn hk, Voice.advance_once hf rfl n, Gain.sample_take _ hfn,
      Gain.sample_take _ hfn, Pcm.sample_append, Pcm.sample_silence]
    refine (quantize_through (b := c.pcm) h3 f hk).trans ?_
    split
    · rfl
    · exact Pcm.sample_of_frame_ge k (by omega)

/-- The clip again and again. -/
theorem voices_single_loop_is_clip_repeated :
    LeanGtk.Spec.voices_single_loop_is_clip_repeated := by
  intro lim s p q r c h n out h0 hsp hc hp hr f k hfn
  obtain ⟨e1, e2, step, h1, hf, h2⟩ := sample_single h0 rfl hp hr
  subst hsp
  have h3 := step_one c.valid.rate_pos h1
  by_cases hk : k < c.pcm.spec.channels.count
  · have hle : n ≤ step.outputs 0 n := by
      unfold Ratio.outputs; rw [h3, Nat.zero_add, Nat.mul_div_cancel _ step.den_pos]
      exact Nat.le_refl _
    have ha := Voice.advance_loop hf rfl hc hle
    rw [h2 f k hfn hk, ha, Gain.sample_take _ hfn]
    refine (quantize_through (b := c.pcm.cycle 0 n) h3 f hk).trans ?_
    rw [Pcm.sample_cycle _ 0 hfn, Nat.zero_add]
  · rw [Pcm.sample_of_channel_ge f (by rw [e1]; omega), Pcm.sample_of_channel_ge _ (by omega)]

/-- From `Pcm.resample_ok_iff` and `Voice.advance_once`. -/
theorem voices_voice_matches_whole_resample :
    LeanGtk.Spec.voices_voice_matches_whole_resample := by
  intro lim kind s p q r c h n out whole h0 hp hr hw f k hfn hk
  obtain ⟨e1, e2, step, h1, hf, h2⟩ := sample_single h0 rfl hp hr
  obtain ⟨_, _, _, r', hr', rfl⟩ := (Pcm.resample_ok_iff _ _ _ _ _).mp hw
  have h3 := (voiceStep_ok p.spec_ok.rate_pos c.valid.rate_pos h1).2.1
  have hr'' : Ratio.ofRates s.rate c.pcm.spec.rate = .ok r' := hr'
  have h3 : Ratio.ofRates (s.rate * 1) (c.pcm.spec.rate * 1) = .ok step := h3
  rw [Nat.mul_one, Nat.mul_one, hr''] at h3
  have e := Except.ok.inj h3
  subst e
  rw [h2 f k hfn hk, Voice.advance_once hf rfl n, Gain.sample_take _ hfn]
  rfl

/-- From the bounds in the type of the pool, `Voices.play_isOk_iff` and `Voice.reads_le`. -/
theorem voices_pool_bounded : LeanGtk.Spec.voices_pool_bounded := by
  intro lim s p
  refine ⟨p.length_le, fun c cfg => p.play_isOk_iff c cfg, fun h c cfg => Voices.play_full h c cfg,
    fun v hv => ?_⟩
  have g := p.good v hv
  exact ⟨g.step_ok.1, g.step_ok.2.1, g.ready_lt, fun n => Voice.reads_le g n⟩

/-- From `Ratio.ofRates_of_pos`. -/
theorem voices_ratio_checked : LeanGtk.Spec.voices_ratio_checked := by
  intro rate own speed hr ho
  obtain ⟨r, h, hg, e1, e2⟩ := Ratio.ofRates_of_pos (Nat.mul_pos hr speed.den_pos)
    (Nat.mul_pos ho speed.num_pos)
  refine ⟨r, ?_, hg, fun hs => ?_, fun hs => ?_⟩
  · generalize Nat.gcd (rate * speed.den) (own * speed.num) = g at e1 e2
    rw [e1, e2, Nat.mul_left_comm, Nat.mul_assoc]
  · have hs' : StepInRange r := hs
    unfold voiceStep; rw [h]; simp only [hs', ↓reduceIte]
  · have hs' : ¬ StepInRange r := hs
    unfold voiceStep; rw [h]; simp only [hs', ↓reduceIte]
    exact ⟨_, rfl⟩

/-- From `Voices.sample_renderFrames` and `Voices.list_stop_play`. -/
theorem voices_stopped_voice_is_silent : LeanGtk.Spec.voices_stopped_voice_is_silent := by
  intro lim s p
  refine ⟨fun h => ⟨?_, rfl, ?_⟩, ?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro hp
    obtain ⟨v, hv, e⟩ := (Voices.isPlaying_iff _ _).mp hp
    have := (List.mem_filter.mp hv).2
    simp [e] at this
  · intro n out q hr f c hf hc
    exact voices_render_is_mix_of_voices lim s (p.stop h) q n out hr f c hf hc
  · intro c cfg h q hp n
    rw [Voices.render_eq, Voices.render_eq]
    split
    · exact congrArg Except.ok (Voices.renderFrames_congr (Voices.list_stop_play hp) n).1
    · rfl
  · intro n hn
    have : p.stopAll.list = [] := by
      show p.list.filter (fun _ => false) = []
      simp
    exact (Voices.render_eq_ok_iff _ n _).mpr ⟨hn, (Voices.renderFrames_nil this n).symm⟩

/-- From `Voices.isPlaying_renderFrames`. -/
theorem voices_ended_voice_leaves : LeanGtk.Spec.voices_ended_voice_leaves := by
  intro lim s p q r c cfg h n out step hl hp hs hr
  have e : r = (q.renderFrames n).2 := congrArg Prod.snd ((q.render_eq_ok_iff n _).mp hr).2
  subst e
  rw [Voices.isPlaying_renderFrames hp hl hs]
  unfold Ratio.outputs
  rw [Nat.zero_add]

/-- From `Voices.Later.follows`. -/
theorem voices_handles_unique : LeanGtk.Spec.voices_handles_unique := by
  intro lim s p q c cfg h hp
  obtain ⟨_, _, rfl, hn, step, _, hl⟩ := Voices.play_eq_ok hp
  refine ⟨?_, ?_, ?_, fun r hr => ⟨?_, ?_⟩⟩
  · exact List.pairwise_map.mpr (q.sorted.imp fun h => Nat.ne_of_lt h)
  · rw [Bool.eq_false_iff]
    intro hx
    obtain ⟨v, hv, e⟩ := (Voices.isPlaying_iff _ _).mp hx
    have := p.id_lt v hv
    have e : v.id = p.next := e
    omega
  · exact (Voices.isPlaying_iff _ _).mpr
      ⟨_, by rw [hl]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  · intro c' cfg' h' t ht e
    obtain ⟨_, _, e', _⟩ := Voices.play_eq_ok ht
    have h1 := hr.follows.1
    have h2 : r.next = p.next := congrArg VoiceId.id (e'.symm.trans e)
    omega
  · intro hx t ht
    rw [Bool.eq_false_iff] at hx ⊢
    intro hy
    obtain ⟨v, hv, e⟩ := (Voices.isPlaying_iff _ _).mp hy
    have h1 := hr.follows.1
    have e' : v.id = p.next := e
    obtain ⟨w, hw, ew⟩ := ht.follows.2 v hv (by omega)
    exact hx ((Voices.isPlaying_iff _ _).mpr ⟨w, hw, ew.trans e⟩)

/-- By the definitions of `Voices.setGain` and `Voices.setLooping`. -/
theorem voices_changes_touch_one_voice : LeanGtk.Spec.voices_changes_touch_one_voice := by
  intro lim s p h
  have hid : ∀ (f : Voice s → Voice s), p.isPlaying h = false →
      (p.list.map fun v => if v.id = h.id then f v else v) = p.list := by
    intro f hx
    rw [Bool.eq_false_iff] at hx
    refine (List.map_congr_left fun v hv => ?_).trans (List.map_id _)
    have : ¬ v.id = h.id := fun e => hx ((Voices.isPlaying_iff _ _).mpr ⟨v, hv, e⟩)
    simp only [this, ↓reduceIte, id]
  have hg : ∀ g : Nat, g ≤ 256 * 65536 → ∃ q, p.setGain h g = .ok q ∧ q.next = p.next ∧
      q.list = p.list.map fun v => if v.id = h.id then { v with gain := g } else v := by
    intro g hg
    have hg : g ≤ maxVoiceGain := hg
    unfold Voices.setGain
    simp only [hg, ↓reduceDIte]
    refine ⟨_, rfl, rfl, ?_⟩
    show p.list.map _ = _
    simp only [beq_iff_eq]
  have hloop : ∀ b : Bool, (p.setLooping h b).list =
      p.list.map fun v => if v.id = h.id then { v with looping := b } else v := by
    intro b
    show p.list.map _ = _
    simp only [beq_iff_eq]
  have hbad : ∀ g : Nat, 256 * 65536 < g → p.setGain h g = .error (gainTooLarge g) := by
    intro g hg
    have hg : ¬ g ≤ maxVoiceGain := Nat.not_le.mpr hg
    unfold Voices.setGain
    simp only [hg, ↓reduceDIte]
  refine ⟨fun g h1 => ?_, fun g h1 => ⟨_, hbad g h1⟩, hloop, fun hx => ⟨fun g q hq => ?_,
    fun b => Voices.ext ((hloop b).trans (hid _ hx)) rfl⟩⟩
  · obtain ⟨q, h2, _, h3⟩ := hg g h1
    exact ⟨q, h2, h3⟩
  · by_cases h1 : g ≤ 256 * 65536
    · obtain ⟨q', h2, h3, h4⟩ := hg g h1
      rw [hq] at h2
      have e := Except.ok.inj h2
      subst e
      exact Voices.ext (h4.trans (hid _ hx)) h3
    · rw [hbad g (by omega)] at hq; cases hq

/-- Restates `Clip.ofWav_eq_ok_iff`, `Clip.ofWav_eq_error_iff` and `Clip.ofPcm_eq_ok_iff`. -/
theorem clip_sources_checked : LeanGtk.Spec.clip_sources_checked :=
  fun lim => ⟨Clip.ofWav_eq_ok_iff lim, Clip.ofWav_eq_error_iff lim, Clip.ofPcm_eq_ok_iff lim⟩

/-- Restates `Pcm.cycle_eq_cycleFast` and `Pcm.sample_cycle`. -/
theorem voices_repeat_fast_is_reference : LeanGtk.Spec.voices_repeat_fast_is_reference :=
  ⟨fun p pos n => congrFun (congrFun (congrFun Pcm.cycle_eq_cycleFast p) pos) n,
    fun p pos _ _ c hf => p.sample_cycle pos hf c⟩

end LeanGtk.Proofs

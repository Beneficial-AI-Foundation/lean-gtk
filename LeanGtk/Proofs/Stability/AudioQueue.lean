import LeanGtk.Spec.Stability.AudioQueue

/-!
# Proofs of `LeanGtk.Spec.Stability.AudioQueue` (Plan.md §4.15 M-5)

Each theorem restates lemmas proved next to the code in `Audio/Queue.lean`; the statements
over histories come from `Audio.Queue.History.accounted`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Audio

/-- By `Queue.History.accounted`, `Queue.accepted_eq` and `Queue.History.run_config`. -/
theorem audio_queue_accounts_for_every_frame :
    LeanGtk.Spec.audio_queue_accounts_for_every_frame := by
  intro lim s cap policy q hq ops
  have a := Queue.History.accounted hq ops
  obtain ⟨c1, c2⟩ := Queue.History.run_config { queue := q } ops
  obtain ⟨e1, e2, _⟩ := Queue.create_eq_ok hq
  exact ⟨Queue.accepted_eq _, Queue.queued_le_cap _, c1.trans e1,
    ((Queue.create_isOk_iff lim s cap policy).mp ⟨q, hq⟩).2, c2.trans e2, a.accepted,
    a.delivered, (Queue.length_contents _).symm, a.underruns⟩

/-- By `Queue.History.accounted` and `Queue.History.Accounted.played_sublist`; the number of
dropped positions follows from the accounting. -/
theorem audio_queue_delivers_in_order : LeanGtk.Spec.audio_queue_delivers_in_order := by
  intro lim s cap policy q hq ops
  have a := Queue.History.accounted hq ops
  refine ⟨?_, a.played_sublist⟩
  obtain ⟨out, inn, lost, h1, h2, h3, h4⟩ := a.positions
  refine ⟨out, inn, lost, h1, h2, ?_, h3, h4⟩
  have l2 := h2.length_eq
  have l3 := congrArg List.length h3
  have l4 := congrArg List.length h4
  simp only [List.length_append, List.length_range, List.length_map,
    Queue.length_contents] at l2 l3 l4
  have := Queue.accepted_eq (Queue.History.run { queue := q } ops).queue
  have := a.accepted
  have := a.delivered
  omega

/-- By `Queue.History.accounted`. -/
theorem audio_queue_without_drop_is_lossless :
    LeanGtk.Spec.audio_queue_without_drop_is_lossless := by
  intro lim s cap policy q hq ops h h0
  have e := (Queue.History.accounted hq ops).lossless h0
  exact ⟨e, _, e⟩

/-- By `Queue.contents_write` and `Queue.dropped_write`. -/
theorem audio_queue_overflow_policy : LeanGtk.Spec.audio_queue_overflow_policy := by
  intro lim s q p h
  have hc := q.queued_le_cap
  refine ⟨⟨rfl, rfl, rfl⟩, fun hf => q.write_of_fits p h (by unfold Queue.free; omega), ?_⟩
  intro hf
  have hw := q.contents_write p h
  have hd := q.dropped_write p h
  have hn : ¬ q.queued + p.frames ≤ q.cap := by omega
  have hl := congrArg List.length hw
  rw [Queue.length_contents] at hl
  simp only [Queue.keep, Queue.length_contents, length_framesOf, hn, ↓reduceIte] at hw hl
  cases hp : q.policy <;> simp only [hp] at hw hl ⊢
  · have e : q.contents.take q.cap = q.contents :=
      List.take_of_length_le (by rw [Queue.length_contents]; exact hc)
    rw [List.take_append, Queue.length_contents, e] at hw
    simp only [List.length_take, List.length_append, Queue.length_contents,
      length_framesOf] at hl
    exact ⟨hw, by omega⟩
  · simp only [List.length_drop, List.length_append, Queue.length_contents,
      length_framesOf] at hl
    exact ⟨hw, by omega⟩
  · simp only [List.length_drop, length_framesOf] at hl
    exact ⟨hw, by omega⟩

/-- Restates `Queue.frames_demand`, `Queue.toList_bytes_demand`, `Queue.contents_demand` and
`Queue.counters_demand`. -/
theorem audio_queue_demand_pads_with_silence :
    LeanGtk.Spec.audio_queue_demand_pads_with_silence :=
  ⟨rfl, rfl, fun _ _ q n => ⟨q.spec_demand n, q.frames_demand n, q.toList_bytes_demand n,
    q.contents_demand n, q.counters_demand n⟩⟩

/-- Restates `Queue.frames_take`, `Queue.toList_bytes_take` and `Queue.take_append_rest`. -/
theorem audio_queue_take_is_exact : LeanGtk.Spec.audio_queue_take_is_exact :=
  fun _ _ q n => ⟨rfl, q.frames_take n, q.toList_bytes_take n, q.take_append_rest n, rfl, rfl,
    rfl, rfl⟩

/-- By the definition of `Queue.flush`. -/
theorem audio_queue_flush_is_counted : LeanGtk.Spec.audio_queue_flush_is_counted :=
  fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Restates `Queue.create_isOk_iff` and `Queue.create_eq_ok`. -/
theorem audio_queue_creation : LeanGtk.Spec.audio_queue_creation := by
  intro lim s cap policy
  refine ⟨Queue.create_isOk_iff lim s cap policy, ?_, ?_, fun q hq => Queue.create_eq_ok hq⟩
  · intro h0
    exact ⟨_, by unfold Queue.create; simp only [h0, ↓reduceDIte]; rfl⟩
  · intro h0 h1
    have n0 : ¬ cap = 0 := by omega
    have n1 : ¬ cap ≤ lim.audioQueue := by omega
    unfold Queue.create
    simp only [n0, n1, ↓reduceDIte]

/-- Restates `Queue.chunkCount_le` and `Queue.heldBytes_le`. -/
theorem audio_queue_memory_is_bounded : LeanGtk.Spec.audio_queue_memory_is_bounded := by
  intro lim s q
  refine ⟨q.chunkCount_le, q.heldBytes_le, Nat.le_trans q.heldBytes_le ?_⟩
  apply Nat.mul_le_mul_right
  have := q.queued_le_cap
  omega

/-- Restates `length_framesOf`, `length_of_mem_framesOf`, `flatten_framesOf` and
`framesOf_eq`. -/
theorem audio_frames_of_a_buffer : LeanGtk.Spec.audio_frames_of_a_buffer :=
  fun p => ⟨length_framesOf p, fun _ h => length_of_mem_framesOf h, flatten_framesOf p,
    fun _ h1 h2 => (framesOf_eq h1 h2.symm).symm⟩

end LeanGtk.Proofs

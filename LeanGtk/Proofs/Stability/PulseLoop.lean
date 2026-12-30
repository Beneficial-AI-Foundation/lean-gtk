import LeanGtk.Spec.Stability.PulseLoop

/-!
# Proofs: the session loop of the sound server (Plan.md §4.15 M-10, M-7, M-8)

The proofs of `LeanGtk/Spec/Stability/PulseLoop.lean`, from the facts beside the code in
`LeanGtk/Backend/Pulse/Loop.lean`: `Kempt` holds after any events, and each statement reads one
part of it.
-/

namespace LeanGtk.Proofs
open Pulse Pulse.Loop
open Spec.Parts

/-- What holds of every record. -/
theorem PulseLoop.kempt {lim : Limits} {h : History lim} (r : LoopReached lim h) :
    ∃ p hello, Kempt p hello h := by
  obtain ⟨_, _, _, s, es, ok, rfl⟩ := r
  obtain ⟨hello, _, k, _⟩ := kempt_start ok
  exact ⟨_, _, k.run es⟩

/-- What an event makes of the answers and of the requests passed on, also after the end. -/
theorem PulseLoop.says {lim : Limits} {s : State lim} (r : s.Resting) (t : Nat) (e : Event) :
    Says (s.course = .running) e ((s.step t e).ops.filterMap Op.answer?) (asked (s.step t e).fed) ∧
      (∀ x, .connect x ∈ (s.step t e).ops → s.config.server = .ok x) := by
  by_cases hc : s.course = .ended
  · obtain ⟨_, h2, h3⟩ := r.after hc t e
    have hr : ¬ s.course = .running := by rw [hc]; nofun
    rw [h2, h3]
    constructor
    · cases e <;> first
        | exact ⟨rfl, rfl⟩ | exact .inr ⟨hr, rfl, rfl⟩ | exact ⟨rfl, nofun, fun _ => rfl⟩
    · intro x hx
      cases e <;> first | (cases List.mem_singleton.mp hx; done) | cases hx
  · obtain ⟨as, rs, h, hs⟩ := sums_step hc t e
    rw [h.answers, h.requests]
    exact ⟨hs, h.server⟩

/-- M-7, M-8: the loop drives the playback machine. -/
theorem pulse_loop_drives_playback : LeanGtk.Spec.pulse_loop_drives_playback := by
  intro lim config reads opened s ok
  obtain ⟨hello, hp, k, _⟩ := kempt_start ok
  refine ⟨hello, hp, fun events => ?_⟩
  have k := k.run events
  refine ⟨by rw [playback_run]; exact k.booked.play, fun t e => ?_⟩
  have h := (PulseLoop.says k.resting t e).1
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · rintro r rfl
    rcases h with ⟨hr, _, _, _, h⟩ | ⟨hr, _, h⟩
    · exact ⟨fun _ => h, fun hn => absurd hr hn⟩
    · exact ⟨fun h => absurd h hr, fun _ => h⟩
  · rintro rfl
    exact ⟨h.2.1, h.2.2⟩
  · cases e with
    | request r => exact absurd rfl (h1 r)
    | shutdown => exact absurd rfl h2
    | _ => exact h.2

/-- M-8: the bytes reach the socket in order. -/
theorem pulse_loop_writes_in_order : LeanGtk.Spec.pulse_loop_writes_in_order := by
  intro lim config reads opened s ok
  obtain ⟨hello, hp, k, _⟩ := kempt_start ok
  exact ⟨hello, hp, fun events => ⟨(k.run events).booked.after, rfl⟩⟩

/-- M-10: the bytes that wait are bounded. -/
theorem pulse_loop_queue_bounded : LeanGtk.Spec.pulse_loop_queue_bounded := by
  intro lim h r
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  have small : h.state.unsent.length ≤ maxUnsent lim := by
    rw [State.length_unsent]; exact k.resting.calm.small
  refine ⟨small, Nat.le_trans h.state.stored_le (Nat.mul_le_mul_left 2 small), ?_⟩
  have hu : h.state.unsent ≠ [] ↔ h.state.unsentSize ≠ 0 := by
    rw [← State.length_unsent, ne_eq, ne_eq, List.length_eq_zero_iff]
  rw [hu]
  unfold State.plan
  split
  · rename_i hc; simp [hc]
  · rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨fun h => ⟨hc, h⟩, (·.2)⟩

/-- M-10: with nothing playing and nothing outstanding nothing wakes the driver. -/
theorem pulse_loop_quiescent : LeanGtk.Spec.pulse_loop_quiescent := by
  intro lim h r
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  intro s h1 h2 h3 h4 h5
  have quiet : ∀ e : Audio.Stream lim, e.contents = [] → (e.primed = false ∨ e.dry = true) →
      e.wantsTick = false := by
    intro st hc hd
    have : st.queue.queued = 0 := (Audio.Queue.length_contents st.queue).symm.trans
      (List.length_eq_zero_iff.mpr hc)
    unfold Audio.Stream.wantsTick Audio.Stream.hasFrames Audio.Stream.alert Audio.Stream.expecting
    rcases hd with hd | hd <;> simp [this, hd]
  have still : s.Still := ⟨h1, fun e he => (h2 e he).imp_right (.imp_right (.imp_right
    fun ⟨a, b⟩ => quiet _ a b)), h3.imp_right (.imp_right fun ⟨a, b, c⟩ =>
    ⟨a, b, by rw [← State.length_unsent, c]; rfl⟩), h4, h5⟩
  refine ⟨still.plan k.resting k.whither.fits, fun t => ?_⟩
  obtain ⟨a, b, c⟩ := still.tick k.resting k.whither.fits t
  exact ⟨b, c, a⟩

/-- M-10: no busy loop. -/
theorem pulse_loop_no_spin : LeanGtk.Spec.pulse_loop_no_spin := by
  intro lim h r wait hw
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  exact k.resting.wait hw

/-- M-10, M-7: `Kempt.timed`, and the alarms are what waits. -/
theorem pulse_loop_sound_waits_briefly : LeanGtk.Spec.pulse_loop_sound_waits_briefly := by
  intro lim h r
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  intro s hc
  refine ⟨((k.resting.whole hc).watched hc).2, fun a ha => ?_⟩
  obtain ⟨h1, _, e, he, hk, h2⟩ := k.timed a ha
  have hm : a.due ∈ s.deadlines := by
    unfold State.deadlines
    exact List.mem_append_right _ (List.mem_map_of_mem ha)
  obtain ⟨m, g1, g2, g3⟩ := min_le hm
  have : s.now < m := k.resting.future m g3
  refine ⟨h1, k.resting.ahead.watch.2 a ha, ⟨m - s.now, ?_, by omega⟩, e, he, hk, ?_⟩
  · unfold State.plan
    split
    · exact absurd ‹_› hc
    · simp only [g1]; rfl
  · obtain ⟨⟨_, _ | _⟩, _, _⟩ := a <;> exact h2

/-- M-7: `rung_step`. -/
theorem pulse_loop_gives_up_only_without_credit :
    LeanGtk.Spec.pulse_loop_gives_up_only_without_credit := by
  intro lim h r t e
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  have := rung_step k.resting ⟨k.whither, k.timed⟩ t e
  exact ⟨this.fed, fun a ha => (this.since a ha).2⟩

/-- M-10: the end comes in time. -/
theorem pulse_loop_shutdown : LeanGtk.Spec.pulse_loop_shutdown := by
  intro lim h r hc t₀ es hs
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  obtain ⟨_, c2, c3⟩ := clock_step k.resting t₀ .shutdown
  have k' := k.step t₀ .shutdown
  have i := Ending.run k' (due := (h.step t₀ .shutdown).state.now + shutdownLimit) (t₀ := t₀)
    (n₀ := (h.step t₀ .shutdown).state.now) (t := t₀)
    ⟨by
      show (h.state.step t₀ .shutdown).state.course = .closing ((h.state.step t₀ _).state.now + _) ∨ _
      rw [c3]; exact bound_shutdown hc t₀, c2, Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩ es hs
  have k'' := k'.run es
  intro s last
  rcases i.course with h1 | h1
  · right
    obtain ⟨h2, w, h3, h4⟩ := k''.resting.closing h1
    have h5 := i.now
    have h6 := i.later
    refine ⟨?_, w, h3, ?_⟩
    · show (es.getLast?.map (·.1)).getD t₀ < _
      omega
    · show (es.getLast?.map (·.1)).getD t₀ + w ≤ _
      omega
  · exact .inl h1

/-- M-10: after the end nothing is left. -/
theorem pulse_loop_ended : LeanGtk.Spec.pulse_loop_ended := by
  intro lim h r
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  constructor
  · rw [← count_filter Op.ends isEnded (by intro o; cases o <;> rfl)]
    exact Nat.le_trans (Nat.le_add_right _ _) k.ends
  · intro hc
    refine ⟨(k.resting.calm.over hc).1, by unfold State.plan; rw [hc], fun t e => ?_⟩
    exact k.resting.after hc t e

/-- M-7 (d): every request is answered once, in order. -/
theorem pulse_loop_answers : LeanGtk.Spec.pulse_loop_answers := by
  intro lim config reads opened s ok events
  obtain ⟨hello, _, k, _⟩ := kempt_start ok
  constructor
  · intro t e
    have h := (PulseLoop.says (k.run events).resting t e).1
    constructor
    · rintro r rfl
      rcases h with ⟨hr, a, h1, h2, _⟩ | ⟨hr, h1, _⟩
      · exact ⟨a, h1, fun _ => h2, fun hn => absurd hr hn⟩
      · exact ⟨_, h1, fun h => absurd h hr, fun _ => rfl⟩
    · intro hn
      cases e with
      | request r => exact absurd rfl (hn r)
      | _ => exact h.1
  · have key : ∀ (es : List (Nat × Event)) (h : History lim), Kempt s.play hello.data.toList h →
        ((h.run es).ops.filterMap Op.answer?).map (·.1) =
          (h.ops.filterMap Op.answer?).map (·.1) ++
            (es.filterMap fun x => requestOf x.2).map (·.id) := by
      intro es
      induction es with
      | nil => exact fun _ _ => (List.append_nil _).symm
      | cons x es ih =>
        intro h k
        have hs := (PulseLoop.says k.resting x.1 x.2).1
        have one : ((h.state.step x.1 x.2).ops.filterMap Op.answer?).map (·.1) =
            (requestOf x.2).toList.map (·.id) := by
          obtain ⟨t, e⟩ := x
          cases e with
          | request r =>
            rcases hs with ⟨_, a, h1, _⟩ | ⟨_, h1, _⟩ <;> dsimp only at h1 ⊢ <;> rw [h1] <;> rfl
          | _ => dsimp only; rw [hs.1]; rfl
        show (((h.step x.1 x.2).run es).ops.filterMap _).map _ = _
        rw [ih _ (k.step x.1 x.2)]
        show ((h.ops ++ (h.state.step x.1 x.2).ops).filterMap _).map _ ++ _ = _
        rw [List.filterMap_append, List.map_append, one, List.append_assoc, List.filterMap_cons]
        cases requestOf x.2 <;> rfl
    exact key events _ k

/-- M-7: no stream is without a device. -/
theorem pulse_loop_falls_back : LeanGtk.Spec.pulse_loop_falls_back := by
  intro lim h r
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  obtain ⟨fit, fits, parted, known⟩ := k.whither
  refine ⟨fun e he hc => ?_, fun l hl => ?_, fun ho => ⟨fun key => ?_, fun e he hc => ?_⟩⟩
  · have hf := fits e.key
    cases hh : h.state.play.holds e.key with
    | true =>
      left
      rw [show ({ state := h.state } : Turn lim).state.play.holds e.key = true from hh] at hf
      exact ⟨rfl, Option.map_eq_none_iff.mp hf⟩
    | false =>
      right
      rw [show ({ state := h.state } : Turn lim).state.play.holds e.key = false from hh] at hf
      have := Audio.Null.openRate_eq_some.mpr ⟨e, he, rfl, hc, rfl⟩
      exact ⟨rfl, Option.map_eq_some_iff.mp (hf.trans this)⟩
  · have hf := fits l.key
    rw [show ({ state := h.state } : Turn lim).state.device.find l.key = some l from
      Audio.Null.Device.find_of_mem hl] at hf
    cases hh : h.state.play.holds l.key with
    | true =>
      rw [show ({ state := h.state } : Turn lim).state.play.holds l.key = true from hh] at hf
      cases hf
    | false =>
      rw [show ({ state := h.state } : Turn lim).state.play.holds l.key = false from hh] at hf
      obtain ⟨e, he, h1, h2, _⟩ := Audio.Null.openRate_eq_some.mp hf.symm
      exact ⟨rfl, e, he, h1, h2⟩
  · have hs : h.state.play.slots = [] := fit.1.owed.ended ho
    unfold Playback.State.holds
    rw [hs]; rfl
  · exact (parted (known ho) e he).resolve_left (by rw [hc]; nofun)

/-- M-7, M-8: falling back keeps the streams. -/
theorem pulse_loop_keeps_streams : LeanGtk.Spec.pulse_loop_keeps_streams := by
  intro lim h r t e h1 h2
  obtain ⟨_, _, k⟩ := PulseLoop.kempt r
  exact (since_step k.resting k.whither t e fun _ => ⟨h1, h2⟩).later

/-- M-7, M-10: when the driver connects. -/
theorem pulse_loop_connects : LeanGtk.Spec.pulse_loop_connects := by
  intro lim config reads opened s ok events
  obtain ⟨hello, hp, k0, h1, h2, _⟩ := kempt_start ok
  have hcfg : s.config = config := by
    obtain ⟨_, _, _, _, rfl⟩ := State.resting_start ok; rfl
  have k := k0.run events
  refine ⟨?_, ?_, ?_, ?_, fun ho hc => ?_, fun r hr => (k.lost hr).2⟩
  · rw [← count_filter Op.connects isConnect (by intro o; cases o <;> rfl)]
    exact Nat.le_trans (Nat.le_add_right _ _) k.connects
  · have key : ∀ (es : List (Nat × Event)) (h : History lim), Kempt s.play hello.data.toList h →
        h.state.config = config → (∀ x, .connect x ∈ h.ops → config.server = .ok x) →
        ∀ x, .connect x ∈ (h.run es).ops → config.server = .ok x := by
      intro es
      induction es with
      | nil => exact fun _ _ _ h => h
      | cons x es ih =>
        intro h k hc ho
        refine ih _ (k.step x.1 x.2) ((clock_step k.resting x.1 x.2).1.trans hc) fun y hy => ?_
        rcases List.mem_append.mp hy with hy | hy
        · exact ho y hy
        · exact hc ▸ (PulseLoop.says k.resting x.1 x.2).2 y hy
    exact key events _ k0 hcfg nofun
  · have key : ∀ (es : List (Nat × Event)) (h : History lim), Kempt s.play hello.data.toList h →
        (∀ x ∈ es, ∀ id spec cfg, x.2 ≠ .request (.start id spec cfg)) →
        (h.state.play.slots = [] ∧ (h.state.link = .idle ∨ h.state.link = .gone)) →
        (∀ x, .connect x ∉ h.ops) → ∀ x, .connect x ∉ (h.run es).ops := by
      intro es
      induction es with
      | nil => exact fun _ _ _ _ h => h
      | cons x es ih =>
        intro h k he hs ho
        have u := unasked_step k.resting hs x.1 x.2 (he x List.mem_cons_self)
        exact ih _ (k.step x.1 x.2) (fun y hy => he y (List.mem_cons_of_mem _ hy))
          ⟨u.slots, u.link⟩ fun y hy => (List.mem_append.mp hy).elim (ho y) (u.ops y)
    exact fun he => key events _ k0 he ⟨h1, .inl h2⟩ nofun
  · rw [← count_filter Op.losses isLost (by intro o; cases o <;> rfl)]
    exact Nat.le_trans (Nat.le_add_right _ _) k.losses
  · exact (k.told (k.resting.calm.parted ho)).resolve_left hc

end LeanGtk.Proofs

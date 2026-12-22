import LeanGtk.Spec.Stability.AudioSession
import LeanGtk.Proofs.Correctness.AudioDelivery

/-! # Proofs of `LeanGtk.Spec.Stability.AudioSession` (Plan.md §4.15 M-5, M-8, M-10) -/

namespace LeanGtk.Proofs

open LeanGtk.Audio LeanGtk.Audio.Session

/-- From the invariant `Session.WellFormed`. -/
theorem audio_session_is_bounded : LeanGtk.Spec.audio_session_is_bounded := by
  intro lim s
  refine ⟨s.wf.room, ?_, ?_, s.wf.leaving_nodup, s.wf.leaving_closed⟩
  · exact (List.pairwise_map.mp s.wf.ids).and (List.pairwise_map.mp s.wf.keys)
  · rw [← List.countP_eq_length_filter]; exact s.wf.devices

/-- Restates `Session.History.traced`. -/
theorem audio_session_streams_follow_their_history :
    LeanGtk.Spec.audio_session_streams_follow_their_history :=
  fun _ output inputs => (Session.History.traced output inputs).entry

/-- A status with another state has the same counters. -/
private theorem report_accounted {lim : Limits} (e : Entry lim) :
    e.report.accepted = e.report.delivered + e.report.queued + e.report.dropped := by
  have h := e.stream.queue.accepted_eq
  unfold Entry.report
  split <;> exact h

/-- By `Session.History.traced`, the account of one stream, and the account in the type of the
queue for the answers. -/
theorem audio_session_statuses_account_for_every_frame :
    LeanGtk.Spec.audio_session_statuses_account_for_every_frame := by
  intro lim output inputs h
  constructor
  · intro e he
    obtain ⟨spec, cfg, st0, hc, h1, _⟩ := (Session.History.traced output inputs).entry e he
    have ha := audio_stream_status_accounts_for_every_frame lim spec cfg _ st0 hc
      (h.ops e.key)
    dsimp only at ha
    rw [h1] at ha
    obtain ⟨a1, a2, _, a4, a5, a6, _, a8⟩ := ha
    exact ⟨a1, a2, a4, spec, cfg, st0, hc, a5, a6, a8⟩
  · intro r a ha
    rcases h.session.handle_cases r with ⟨_, hs, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ |
      ⟨e, he, hr, h3, _⟩
    · rw [h3] at ha
      cases r with
      | start id spec cfg => exact absurd rfl (hs id spec cfg)
      | query id => cases ha; rfl
      | stop id d => cases ha; rfl
      | _ => cases ha
    · rw [h3] at ha
      rcases h.session.openStream_cases id spec cfg with ⟨err, h4, _⟩ |
        ⟨st0, _, _, _, _, _, _, _, h5, _⟩
      · rw [h4] at ha; cases ha; rfl
      · rw [h5] at ha; cases ha; exact (onDevice h.session.lost st0).queue.accepted_eq
    · rw [h3] at ha
      replace ha : (e.request _ r).answer = some a := ha
      cases r with
      | start id spec cfg => cases ha; rfl
      | query id => cases ha; exact report_accounted e
      | stop id d => cases ha; exact report_accounted _
      | write id b => simp only [Entry.request] at ha; split at ha <;> cases ha
      | _ => cases ha

/-- By the cases of `Session.handle`. -/
theorem audio_session_answers_every_question :
    LeanGtk.Spec.audio_session_answers_every_question := by
  intro lim s
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rcases s.handle_cases r with ⟨_, hs, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
    · rw [h3]
      cases r with
      | start id spec cfg => exact absurd rfl (hs id spec cfg)
      | _ => rfl
    · rw [h3]
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, _, _, _, _, _, _, h5, _⟩
      · rw [h4]; rfl
      · rw [h5]; rfl
    · rw [h3]
      show (e.request _ r).answer.isSome = _
      cases r with
      | write id b => simp only [Entry.request]; split <;> rfl
      | _ => rfl
  · intro e he
    rw [handle_of_mem he (r := .query e.id) rfl nofun]
    show some e.report = _
    unfold Entry.report
    split <;> (rename_i h; rw [h]) <;> rfl
  · intro id hn
    rcases s.handle_cases (.query id) with ⟨_, _, h3⟩ | ⟨_, _, _, h, _⟩ | ⟨e, he, hr, _⟩
    · rw [h3]; rfl
    · cases h
    · exact absurd hr.symm (hn e he)

/-- The state after a failure. -/
private theorem state_failed {lim : Limits} {st : Stream lim} {reason : String}
    (h : (st.deviceFailed reason).isClosed = false) :
    (st.deviceFailed reason).state = .failed (st.failure.getD reason) := by
  have h2 : (st.deviceFailed reason).failure = some (st.failure.getD reason) := rfl
  unfold Stream.state
  rw [h]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]

/-- By `Session.openStream_cases` and `Stream.create_eq_ok`. -/
theorem audio_session_start_opens_or_refuses :
    LeanGtk.Spec.audio_session_start_opens_or_refuses := by
  intro lim s id spec cfg r accepted
  have hr : r = s.handle (.start id spec cfg) := rfl
  rcases s.handle_cases (.start id spec cfg) with ⟨_, hs, _⟩ | ⟨_, _, _, h1, h2, h3⟩ |
    ⟨e, he, hid, h3, hc⟩
  · exact absurd rfl (hs _ _ _)
  · cases h1
    rw [h3] at hr
    rcases s.openStream_cases id spec cfg with ⟨err, h4, h5⟩ |
      ⟨st0, h5, h6, h7, _, _, _, _, h8, _, h9, _⟩
    · refine ⟨?_, fun _ => ?_⟩
      · rintro ⟨_, a2, st, a3⟩
        rcases h5 with ⟨b1, _⟩ | ⟨_, b2⟩
        · exact absurd a2 (Nat.not_lt.mpr b1)
        · rw [a3] at b2; cases b2
      · rw [hr, h4]; exact ⟨rfl, rfl, _, rfl⟩
    · refine ⟨fun _ => ?_, fun hn => absurd ⟨h2, h5, st0, h6⟩ hn⟩
      obtain ⟨_, c1, _, _, _, _, _, _, c2, c3, _⟩ := Stream.create_eq_ok h6
      rw [hr]
      refine ⟨_, by rw [h7]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl,
        ?_, ?_, rfl, ?_, ?_, ?_, by rw [h9]; rfl⟩
      · intro x hx; exact Nat.ne_of_lt (s.wf.keys_lt x hx)
      · intro hk; exact absurd (s.wf.leaving_lt _ hk) (Nat.lt_irrefl _)
      · cases s.lost <;> exact c1
      · cases s.lost <;> exact c2
      · rw [h8]
        cases s.lost with
        | none => exact congrArg some c3
        | some reason =>
          have hf : st0.failure = none ∧ st0.isClosed = false := by
            have h := congrArg Status.state c3
            simp only [Stream.status, Stream.state] at h
            split at h
            · cases h
            · split at h
              · cases h
              · rename_i h1 _ h2; exact ⟨h2, by simpa using h1⟩
          have hq : (st0.deviceFailed reason).status =
              { st0.status with state := .failed reason } := by
            have : (st0.deviceFailed reason).state = .failed reason := by
              have hc : (st0.deviceFailed reason).isClosed = false := hf.2
              rw [state_failed hc, hf.1]
              rfl
            simp only [Stream.status, this]
            rfl
          exact congrArg some (hq.trans (by rw [c3]))
  · refine ⟨?_, fun _ => ?_⟩
    · rintro ⟨a1, _⟩
      have := a1 e he hid.symm
      rw [hc _ _ _ rfl] at this; cases this
    · rw [hr, h3]
      exact ⟨apply_same s e he _ _ rfl rfl, rfl, _, rfl⟩

/-- By `Session.handle_of_mem`, three times. -/
theorem audio_session_reports_a_refused_write_once :
    LeanGtk.Spec.audio_session_reports_a_refused_write_once := by
  intro lim s e he b err hw r q
  have h1 : r = s.requestTo (.write e.id b) e he rfl := handle_of_mem he rfl nofun
  have hreq : ∀ tail, e.request tail (.write e.id b) =
      { stream := e.stream, fault := some (e.fault.getD (toString err)), log := some err } := by
    intro tail; simp only [Entry.request, hw]
  let e1 : Entry lim := { e with fault := some (e.fault.getD (toString err)) }
  have he1 : e1 ∈ r.session.entries := by
    rw [h1, (s.requestTo_eq _ e he rfl).1, hreq]
    exact mem_setEntry_self _ _ he
  have h2 : q = r.session.requestTo (.query e.id) e1 he1 rfl := handle_of_mem he1 rfl nofun
  let e2 : Entry lim := { e with fault := none }
  have he2 : e2 ∈ q.session.entries := by
    rw [h2, (r.session.requestTo_eq _ e1 he1 rfl).1]
    exact mem_setEntry_self _ _ he1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; show (e.request _ _).log = _; rw [hreq]
  · rw [h1]; show (e.request _ _).actions = _; rw [hreq]
  · rw [h2]; rfl
  · rw [handle_of_mem he2 (r := .query e.id) rfl nofun]; rfl

/-- By the cases of a step; entries are known by their id and by their key. -/
theorem audio_session_streams_are_isolated :
    LeanGtk.Spec.audio_session_streams_are_isolated := by
  intro lim s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r e he hne
    rcases s.handle_cases r with ⟨_, hs, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨x, hx, hr, h3, _⟩
    · rw [h3, s.absent_session hs]; exact .inl he
    · rw [h3]
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, _, h7, _⟩
      · rw [h4]; exact .inl he
      · rw [h7]
        have hf : e ∈ s.entries.filter fun e => e.id != id :=
          List.mem_filter.mpr ⟨he, by simpa [Request.id] using hne⟩
        cases hc : e.stream.isClosed with
        | true => exact .inr ⟨⟨_, _, _, rfl⟩, rfl⟩
        | false =>
          refine .inl (List.mem_append_left _ ?_)
          unfold makeRoom
          dsimp only
          split
          · exact hf
          · exact (List.mem_eraseP_of_neg (by simp [hc])).mpr hf
    · rw [h3]
      refine .inl (mem_setEntry_of_ne _ _ he ?_)
      intro hk
      exact hne (by rw [eq_of_key s.wf.keys he hx hk, hr])
  · intro ev k hk e he hne
    rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨x, hx, hkx, hc, h3⟩
    · cases hk
    · rw [h3]; exact (s.before_eq ev).1 ▸ he
    · rw [h3]
      refine mem_setEntry_of_ne _ _ ((s.before_eq ev).1 ▸ he) ?_
      intro h
      exact hne (h.trans (Option.some.inj (hkx.symm.trans hk)))
  · intro r a ha
    rcases s.handle_cases r with ⟨_, hs, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨x, hx, hr, h3, _⟩
    · rw [h3] at ha
      cases r with
      | start id spec cfg => exact absurd rfl (hs id spec cfg)
      | _ => cases ha
    · rw [h3] at ha ⊢
      rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ |
        ⟨st0, _, _, h7, _, _, _, _, _, _, h9, _⟩
      · rw [h4] at ha; cases ha
      · rw [h9] at ha
        exact ⟨_, by rw [h7]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl,
          key_describe a ha⟩
    · rw [h3] at ha ⊢
      exact ⟨_, mem_setEntry_self _ _ hx, hr.symm, (tells_request x _ r).own a ha⟩
  · intro ev k hk a ha
    rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨x, hx, hkx, hc, h3⟩
    · cases hk
    · rw [h3] at ha; cases ha
    · rw [h3] at ha
      exact ((tells_device x ev).own a ha).trans (Option.some.inj (hkx.symm.trans hk))

/-- Restates `Session.told_step`. -/
theorem audio_session_tells_the_device : LeanGtk.Spec.audio_session_tells_the_device :=
  fun _ s i k => s.told_step i k

/-- By unfolding `Session.loseDevice`. -/
theorem audio_session_survives_the_loss_of_the_device :
    LeanGtk.Spec.audio_session_survives_the_loss_of_the_device := by
  intro lim s reason s'
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show (failAll s.entries reason).map _ = _
    unfold failAll; rw [List.map_map]; rfl
  · intro e he
    refine ⟨{ e with stream := (e.fail reason).stream }, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, rfl,
      ?_, ?_, ?_, ?_⟩
    · unfold Entry.fail; split <;> rfl
    · unfold Entry.fail; split <;> rfl
    · intro hc; simp only [Entry.fail, hc, ↓reduceIte]
    · intro hc
      simp only [Entry.fail, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨state_failed (st := e.stream) hc, rfl⟩

/-- What rests stays at rest. -/
private theorem rest_event {lim : Limits} {s : Session lim}
    (h : ∀ e ∈ s.entries, (e.stream.paused || e.stream.isClosed) = true) (ev : Event) :
    ∀ e ∈ (s.event ev).session.entries, (e.stream.paused || e.stream.isClosed) = true := by
  intro x hx
  rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, hk, hc, h3⟩
  · rw [h3] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (rests_fail y (h y hy) r (.lost r) rfl).rest
  · rw [h3] at hx; exact h x ((s.before_eq ev).1 ▸ hx)
  · rw [h3] at hx
    obtain ⟨y, hy, rfl⟩ := mem_setEntry hx
    split
    · exact (rests_device e (h e ((s.before_eq ev).1 ▸ he)) ev).rest
    · exact h y ((s.before_eq ev).1 ▸ hy)

/-- By `Session.rests_device`, after an induction over the events. -/
theorem audio_session_is_quiet_when_nothing_plays :
    LeanGtk.Spec.audio_session_is_quiet_when_nothing_plays := by
  intro lim s h events
  replace h : ∀ e ∈ s.entries, (e.stream.paused || e.stream.isClosed) = true := by
    intro e he; simpa using h e he
  have hrun : ∀ e ∈ (events.foldl (fun s ev => (s.event ev).session) s).entries,
      (e.stream.paused || e.stream.isClosed) = true := by
    induction events generalizing s with
    | nil => exact h
    | cons ev evs ih => exact ih _ (rest_event h ev)
  intro s'
  replace hrun : ∀ e ∈ s'.entries, (e.stream.paused || e.stream.isClosed) = true := hrun
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨e, he, _, hf⟩ := mem_waiting.mp hk
    rw [(wants_nothing (hrun e he)).2.1] at hf; cases hf
  · unfold Session.needsClock
    rw [List.any_eq_false]
    intro e he
    rw [(wants_nothing (hrun e he)).2.2]; nofun
  · refine needsTick_of_not_needsClock ?_
    unfold Session.needsClock
    rw [List.any_eq_false]
    intro e he
    rw [(wants_nothing (hrun e he)).2.2]; nofun
  · intro ev r
    have hr : r = s'.event ev := rfl
    rcases s'.event_cases ev with ⟨x, rfl, h3⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, hk, hc, h3⟩
    · rw [h3] at hr
      rw [hr]
      refine ⟨?_, nofun, nofun, fun _ _ hl => absurd rfl (hl x)⟩
      intro k hk
      obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp hk
      exact (rests_fail e (hrun e he) x (.lost x) rfl).notReady k ha
    · rw [h3] at hr
      rw [hr]
      exact ⟨nofun, nofun, nofun, fun _ _ _ => rfl⟩
    · rw [h3] at hr
      rw [hr]
      have hq := rests_device e (hrun e ((s'.before_eq ev).1 ▸ he)) ev
      refine ⟨hq.notReady, ?_, hq.silent, ?_⟩
      · intro k c hev p hp
        have := hq.taken k c hev
        replace hp : (e.device ev).pcm = some p := hp
        rw [hp] at this
        exact congrArg List.length this
      · intro h1 h2 h3
        refine hq.idle ?_
        cases ev with
        | failed k x => exact absurd rfl (h1 k x)
        | closed k => exact absurd rfl (h2 k)
        | lost x => exact absurd rfl (h3 x)
        | _ => rfl

/-- What a demand does to a stream that does not want a tick. -/
private theorem feed_unwanted {lim : Limits} {st : Stream lim} (h : st.wantsTick = false)
    (n : Nat) : (∃ spec m, (st.feed n).1 = Pcm.silence spec m) ∧
      (st.feed n).2.contents = st.contents ∧ (st.feed n).2.status = st.status ∧
      (st.feed n).2.wantsTick = false ∧ (st.feed n).2.wantsTime = st.wantsTime ∧
      (st.feed n).2.isClosed = st.isClosed := by
  obtain ⟨hf, hx⟩ := Bool.or_eq_false_iff.mp h
  cases hs : st.serving with
  | false =>
    rcases st.feed_cases n with ⟨_, e⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [e]; exact ⟨⟨_, _, rfl⟩, rfl, rfl, h, rfl, rfl⟩
    · rw [hs] at h1; cases h1
    · rw [hs] at h1; cases h1
  | true =>
    have hc : st.contents = [] := by
      simp only [Stream.hasFrames, hs, Bool.true_and, bne_eq_false_iff_eq] at hf
      exact List.eq_nil_of_length_eq_zero ((Queue.length_contents st.queue).trans hf)
    have hm : st.moved n = [] := by simp [Stream.moved, hc]
    have hh := st.handed_feed n
    rw [hm, hx] at hh
    simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hh
    have hcon : (st.feed n).2.contents = st.contents := hh.contents
    have hph : (st.feed n).2.phase = st.phase := by
      have := hh.phase
      rw [hcon, hc] at this
      split at this
      · rename_i hd; exact absurd ⟨hd.1, hc⟩ st.not_draining_empty
      · exact this
    obtain ⟨_, _, _, _, c5, c6, c7, c8⟩ := hh.config
    have hcl : (st.feed n).2.isClosed = st.isClosed := by simp only [Stream.isClosed, hph]
    have hst : (st.feed n).2.state = st.state := by simp only [Stream.state, hcl, c5, c6, c7]
    have hqu : (st.feed n).2.status.queued = st.status.queued := by
      have := congrArg List.length hcon
      exact (Queue.length_contents _).symm.trans (this.trans (Queue.length_contents _))
    refine ⟨⟨st.deviceSpec, n, ?_⟩, hcon, ?_, ?_, ?_, hcl⟩
    · have hfr := st.framesOf_feed n
      rw [hm] at hfr
      simp only [List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero] at hfr
      rw [← framesOf_silence] at hfr
      have hb := congrArg List.flatten hfr
      rw [flatten_framesOf, flatten_framesOf] at hb
      refine Pcm.ext (st.spec_feed n) ?_
      exact ByteArray.ext (Array.toList_inj.mp hb)
    · have a1 := hh.accepted
      have a2 := hh.delivered
      have a3 := hh.dropped
      have a4 := hh.underruns
      generalize h1 : (st.feed n).2.status = x at a1 a2 a3 a4 hqu
      generalize h2 : st.status = y at a1 a2 a3 a4 hqu
      have a5 : x.state = y.state := by rw [← h1, ← h2]; exact hst
      cases x; cases y
      dsimp only at a1 a2 a3 a4 a5 hqu
      rw [a1, a2, a3, a4, a5, hqu]; rfl
    · have h1 := hasFrames_feed hf n
      have h2 : (st.feed n).2.expecting = st.expecting := by
        simp only [Stream.expecting, Stream.serving, hcl, hph, c5, c6, c8]
      have h2 : (st.feed n).2.alert = false := by
        rcases st.feed_cases n with ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨_, _, _, e⟩
        · rw [hs] at h'; cases h'
        · rw [hx] at h'; cases h'
        · have hd : (st.feed n).2.dry = st.dry := by rw [e]; rfl
          rw [← hx]
          simp only [Stream.alert, Stream.expecting, Stream.serving, hcl, hph, c5, c6, c8, hd]
      simp only [Stream.wantsTick, h1, h2, Bool.or_self]
    · have h1 := hasFrames_feed hf n
      have h2 : (st.feed n).2.expecting = st.expecting := by
        simp only [Stream.expecting, Stream.serving, hcl, hph, c5, c6, c8]
      simp only [Stream.wantsTime, h1, h2, hf]

/-- The clock, in the words of the statement. -/
private theorem wantsTime_iff {lim : Limits} (st : Stream lim) :
    st.wantsTime = true ↔ st.started = true ∧ st.paused = false ∧ st.isClosed = false ∧
      (st.contents ≠ [] ∨ st.phase = .live ∧ st.primed = true) := by
  unfold Stream.wantsTime
  rw [Bool.or_eq_true, hasFrames_iff]
  unfold Stream.expecting Stream.serving
  cases st.started <;> cases st.paused <;> cases st.isClosed <;> simp

/-- The tick, in the words of the statement. -/
private theorem wantsTick_iff {lim : Limits} (st : Stream lim) :
    st.wantsTick = true ↔ st.started = true ∧ st.paused = false ∧ st.isClosed = false ∧
      (st.contents ≠ [] ∨ st.phase = .live ∧ st.primed = true ∧ st.dry = false) := by
  unfold Stream.wantsTick
  rw [Bool.or_eq_true, hasFrames_iff]
  unfold Stream.alert Stream.expecting Stream.serving
  cases st.started <;> cases st.paused <;> cases st.isClosed <;> simp [and_assoc]

/-- By `Stream.take_of_not_hasFrames` and `feed_unwanted`. -/
theorem audio_session_wakes_only_for_sound :
    LeanGtk.Spec.audio_session_wakes_only_for_sound := by
  intro lim s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [mem_waiting]
    simp only [hasFrames_iff]
  · unfold Session.needsClock
    rw [List.any_eq_true]
    simp only [wantsTime_iff]
  · unfold Session.needsTick
    rw [List.any_eq_true]
    simp only [wantsTick_iff]
  · intro k c hk r
    have hr : r = s.event (.take k c) := rfl
    rcases s.event_cases (.take k c) with ⟨x, h, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, hke, hc, h3⟩
    · cases h
    · rw [h3] at hr; rw [hr]; exact ⟨rfl, rfl, nofun⟩
    · have hf : e.stream.hasFrames = false := by
        cases hh : e.stream.hasFrames with
        | false => rfl
        | true => exact absurd (mem_waiting.mpr ⟨e, he, (Option.some.inj hke).symm, hh⟩) hk
      have hd : e.device (.take k c) =
          { stream := e.stream, fault := e.fault
            pcm := some (Pcm.empty e.stream.deviceSpec) } := by
        simp [Entry.device, Stream.take_of_not_hasFrames hf, drained]
      rw [h3] at hr
      rw [hr]
      refine ⟨apply_same s e he _ hc (by rw [hd]) (by rw [hd]), ?_, ?_⟩
      · show (e.device _).actions = _; rw [hd]
      · intro p hp
        replace hp : (e.device _).pcm = some p := hp
        rw [hd] at hp
        cases hp; rfl
  · intro hn k n r
    have hr : r = s.event (.demand k n) := rfl
    have hall : ∀ e ∈ s.entries, e.stream.wantsTick = false := by
      intro e he
      unfold Session.needsTick at hn
      simpa using List.any_eq_false.mp hn e he
    rcases s.event_cases (.demand k n) with ⟨x, h, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, hke, hc, h3⟩
    · cases h
    · rw [h3] at hr; rw [hr]; exact ⟨rfl, nofun, hn, rfl, rfl⟩
    · replace he : e ∈ s.entries := he
      obtain ⟨b1, b2, b3, b4, b6, b5⟩ := feed_unwanted (hall e he) n
      have key : (e.device (.demand k n)).actions = [] ∧
          (∀ p, (e.device (.demand k n)).pcm = some p → ∃ spec m, p = Pcm.silence spec m) ∧
          (e.device (.demand k n)).stream.wantsTick = false ∧
          (e.device (.demand k n)).stream.wantsTime = e.stream.wantsTime ∧
          (e.device (.demand k n)).stream.contents = e.stream.contents ∧
          (e.device (.demand k n)).stream.status = e.stream.status := by
        unfold Entry.device Stream.demand
        dsimp only
        by_cases hq : n ≤ lim.audioQueue
        · simp only [hq, ↓reduceIte]
          refine ⟨?_, ?_, b4, b6, b2, b3⟩
          · simp [drained, b5]
          · intro p hp; cases hp; exact b1
        · simp only [hq, ↓reduceIte]
          exact ⟨trivial, nofun, hall e he, trivial, trivial, trivial⟩
      obtain ⟨k1, k2, k3, k6, k4, k5⟩ := key
      rw [h3] at hr
      rw [hr]
      refine ⟨k1, k2, ?_, ?_, ?_⟩
      · unfold Session.needsTick
        rw [List.any_eq_false]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_setEntry hx
        split
        · simp only [k3]; nofun
        · rw [hall y hy]; nofun
      · show List.any (setEntry s.entries e.key _ _) _ = List.any s.entries _
        unfold setEntry
        rw [List.any_map]
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        refine exists_congr fun y => and_congr_right fun hy => ?_
        simp only [Function.comp]
        split
        · rename_i hky
          rw [eq_of_key s.wf.keys hy he hky, k6]
        · rfl
      · show (setEntry s.entries e.key _ _).map _ = _
        unfold setEntry
        rw [List.map_map]
        apply List.map_congr_left
        intro y hy
        simp only [Function.comp]
        split
        · rename_i hky
          rw [eq_of_key s.wf.keys hy he hky, k4, k5]
        · rfl

end LeanGtk.Proofs

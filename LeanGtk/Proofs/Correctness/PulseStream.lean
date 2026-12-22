import LeanGtk.Spec.Correctness.PulseStream

/-! # Proofs of `LeanGtk.Spec.Correctness.PulseStream` (Plan.md §4.15 M-7 (b)–(d), M-8, M-10) -/

namespace LeanGtk.Proofs
open Pulse Pulse.Wire Pulse.Playback
open Audio (StreamKey)
open LeanGtk.Spec.Parts

/-! ## The watcher and the record -/

private theorem granted_snoc (c : UInt32) (l : List Happened) (x : Happened) :
    granted c (l ++ [x]) = granted c l + granted c [x] := by
  simp [granted]

private theorem initial_snoc (c : UInt32) (l : List Happened) (x : Happened) :
    initialCredit c (l ++ [x]) = initialCredit c l + initialCredit c [x] := by
  simp [initialCredit]

private theorem soundOn_snoc (c : UInt32) (l : List Happened) (x : Happened) :
    (soundOn c (l ++ [x])).length = (soundOn c l).length + (soundOn c [x]).length := by
  simp [soundOn]

/-- What one thing does to what is known of one channel: it is given to a stream, or its stream
loses it, or its credit changes. -/
private theorem see_tenant (o : Observer) (x : Happened) (c : UInt32) :
    (∃ e r, x = .heard (.reply e (.created r)) ∧ r.channel = c ∧
      (o.see x).tenant c = some ⟨e.key, r.spec, r.credit.toNat⟩) ∨
    ((∀ e r, x = .heard (.reply e (.created r)) → r.channel ≠ c) ∧
      ((o.tenant c = none ∧ (o.see x).tenant c = none) ∨
      ∃ t, o.tenant c = some t ∧
        ((Ends c t.key x ∧ (o.see x).tenant c = none) ∨
          (¬ Ends c t.key x ∧ (o.see x).tenant c = some { t with
            credit := t.credit + granted c [x] - (soundOn c [x]).length })))) := by
  have same (h : (∀ e r, x = .heard (.reply e (.created r)) → r.channel ≠ c))
      (h1 : (o.see x).tenant c = o.tenant c) (h2 : ∀ k, ¬ Ends c k x) (h3 : granted c [x] = 0)
      (h4 : soundOn c [x] = []) : (∀ e r, x = .heard (.reply e (.created r)) → r.channel ≠ c) ∧
      ((o.tenant c = none ∧ (o.see x).tenant c = none) ∨
      ∃ t, o.tenant c = some t ∧
        ((Ends c t.key x ∧ (o.see x).tenant c = none) ∨
          (¬ Ends c t.key x ∧ (o.see x).tenant c = some { t with
            credit := t.credit + granted c [x] - (soundOn c [x]).length }))) := by
    refine ⟨h, ?_⟩
    rw [h1, h3, h4]
    cases ht : o.tenant c with
    | none => exact .inl ⟨rfl, rfl⟩
    | some t => exact .inr ⟨t, rfl, .inr ⟨h2 _, rfl⟩⟩
  cases x with
  | heard ev =>
    cases ev with
    | reply e b =>
      cases b with
      | created r =>
        by_cases hc : r.channel = c
        · exact .inl ⟨e, r, rfl, hc, by simp [Observer.see, Observer.set, hc]⟩
        · refine .inr (same (fun _ _ h => by cases h; exact hc) ?_ (fun _ => hc) rfl rfl)
          simp [Observer.see, Observer.set, Ne.symm hc]
      | _ => exact .inr (same (fun _ _ => nofun) rfl (fun _ => id) rfl rfl)
    | error e code =>
      refine .inr ⟨fun _ _ => nofun, ?_⟩
      have five : ServerError.noEntity = 5 := rfl
      by_cases h : code = 5
      · cases ht : o.tenant c with
        | none => left; simp [Observer.see, five, h, ht]
        | some t =>
          refine .inr ⟨t, rfl, ?_⟩
          by_cases hk : t.key = e.key
          · left; simp [Observer.see, five, h, ht, hk, Ends, Option.filter]
          · right
            simp [Observer.see, five, h, ht, hk, Ends, Option.filter, granted, soundOn,
              Ne.symm hk]
      · refine (same (fun _ _ => nofun) ?_ (fun _ h' => h h'.1) rfl rfl).2
        simp [Observer.see, five, h]
    | notice m =>
      cases m with
      | request c' n =>
        refine .inr ⟨fun _ _ => nofun, ?_⟩
        by_cases hc : c' = c
        · subst hc
          cases ht : o.tenant c' with
          | none => left; simp [Observer.see, Observer.set, ht]
          | some t =>
            exact .inr ⟨t, rfl, .inr ⟨id, by simp [Observer.see, Observer.set, ht, granted, soundOn]⟩⟩
        · refine (same (fun _ _ => nofun) ?_ (fun _ => id) (by simp [granted, hc]) rfl).2
          simp [Observer.see, Observer.set, Ne.symm hc]
      | killed c' =>
        refine .inr ⟨fun _ _ => nofun, ?_⟩
        by_cases hc : c' = c
        · subst hc
          cases ht : o.tenant c' with
          | none => left; simp [Observer.see, Observer.set]
          | some t => exact .inr ⟨t, rfl, .inl ⟨rfl, by simp [Observer.see, Observer.set]⟩⟩
        · refine (same (fun _ _ => nofun) ?_ (fun _ => hc) rfl rfl).2
          simp [Observer.see, Observer.set, Ne.symm hc]
      | _ => exact .inr (same (fun _ _ => nofun) rfl (fun _ => id) rfl rfl)
    | failed r =>
      refine .inr ⟨fun _ _ => nofun, ?_⟩
      cases ht : o.tenant c with
      | none => exact .inl ⟨rfl, rfl⟩
      | some t => exact .inr ⟨t, rfl, .inl ⟨trivial, rfl⟩⟩
    | _ => exact .inr (same (fun _ _ => nofun) rfl (fun _ => id) rfl rfl)
  | sent p =>
    refine .inr ⟨fun _ _ => nofun, ?_⟩
    cases p with
    | control tag r =>
      cases r with
      | delete c' =>
        by_cases hc : c' = c
        · subst hc
          cases ht : o.tenant c' with
          | none => left; simp [Observer.see, Observer.set]
          | some t => exact .inr ⟨t, rfl, .inl ⟨rfl, by simp [Observer.see, Observer.set]⟩⟩
        · refine (same (fun _ _ => nofun) ?_ (fun _ => hc) rfl rfl).2
          simp [Observer.see, Observer.set, Ne.symm hc]
      | _ => exact (same (fun _ _ => nofun) rfl (fun _ => id) rfl rfl).2
    | audio c' data =>
      by_cases hc : c' = c
      · subst hc
        cases ht : o.tenant c' with
        | none => left; simp [Observer.see, ht]
        | some t =>
          exact .inr ⟨t, rfl, .inr ⟨id, by simp [Observer.see, Observer.set, ht, granted, soundOn]⟩⟩
      · refine (same (fun _ _ => nofun) ?_ (fun _ => id) rfl (by simp [soundOn, hc])).2
        simp only [Observer.see]
        split
        · simp [Observer.set, Ne.symm hc]
        · rfl

private theorem snoc_eq {α : Type} {l b c : List α} {x y : α} (h : l ++ [x] = b ++ y :: c) :
    (c = [] ∧ l = b ∧ x = y) ∨ ∃ c', c = c' ++ [x] ∧ l = b ++ y :: c' := by
  rcases List.eq_nil_or_concat c with rfl | ⟨c', z, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact .inl ⟨rfl, h1, (List.cons.inj h2).1⟩
  · have h : l ++ [x] = (b ++ y :: c') ++ [z] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact .inr ⟨c', by simp [(List.cons.inj h2).1], h1⟩

/-- Being open, one step later. -/
private theorem openFor_snoc {l : List Happened} {x : Happened} {c : UInt32} {k : StreamKey}
    {r : CreatedStream} {since : List Happened} : OpenFor (l ++ [x]) c k r since ↔
      (since = [] ∧ ∃ e, x = .heard (.reply e (.created r)) ∧ e.key = k ∧ r.channel = c) ∨
      ∃ s, since = s ++ [x] ∧ OpenFor l c k r s ∧ ¬ Ends c k x := by
  constructor
  · rintro ⟨before, e, h, hk, hc, hs⟩
    rcases snoc_eq h with ⟨rfl, -, rfl⟩ | ⟨s, rfl, h'⟩
    · exact .inl ⟨rfl, e, rfl, hk, hc⟩
    · exact .inr ⟨s, rfl, ⟨before, e, h', hk, hc, fun y hy => hs y (List.mem_append_left _ hy)⟩,
        hs x (by simp)⟩
  · rintro (⟨rfl, e, rfl, hk, hc⟩ | ⟨s, rfl, ⟨before, e, rfl, hk, hc, hs⟩, hx⟩)
    · exact ⟨l, e, rfl, hk, hc, fun _ h => nomatch h⟩
    · refine ⟨before, e, by simp, hk, hc, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact hs y hy
      · rw [List.mem_singleton.mp hy]; exact hx

private theorem snoc_ind {P : List Happened → Prop} (nil : P [])
    (snoc : ∀ l x, P l → P (l ++ [x])) (l : List Happened) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x l ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- The watcher has a stream on a channel exactly when the record says that it is open. -/
private theorem tenant_iff (l : List Happened) (c : UInt32) (k : StreamKey) (spec : SampleSpec) :
    (∃ t, (Observer.watch l).tenant c = some t ∧ t.key = k ∧ t.spec = spec) ↔
      ∃ r since, OpenFor l c k r since ∧ r.spec = spec := by
  induction l using snoc_ind generalizing k spec with
  | nil =>
    constructor
    · rintro ⟨t, h, _⟩; cases h
    · rintro ⟨r, since, ⟨b, e, h, _⟩, _⟩; cases b <;> cases h
  | snoc l x ih =>
    rw [watch_snoc]
    rcases see_tenant (Observer.watch l) x c with ⟨e, r, rfl, hc, h⟩ | ⟨hn, h⟩
    · rw [h]
      constructor
      · rintro ⟨t, ht, rfl, rfl⟩
        cases ht
        exact ⟨r, [], openFor_snoc.mpr (.inl ⟨rfl, e, rfl, rfl, hc⟩), rfl⟩
      · rintro ⟨r', since, ho, rfl⟩
        rcases openFor_snoc.mp ho with ⟨rfl, e', h', rfl, _⟩ | ⟨s, _, _, hx⟩
        · cases h'; exact ⟨_, rfl, rfl, rfl⟩
        · exact absurd hc hx
    · have old : (∃ r since, OpenFor (l ++ [x]) c k r since ∧ r.spec = spec) ↔
          (∃ r since, OpenFor l c k r since ∧ r.spec = spec) ∧ ¬ Ends c k x := by
        constructor
        · rintro ⟨r, since, ho, hs⟩
          rcases openFor_snoc.mp ho with ⟨_, e, h', _, h''⟩ | ⟨s, rfl, ho, hx⟩
          · exact absurd h'' (hn e r h')
          · exact ⟨⟨r, s, ho, hs⟩, hx⟩
        · rintro ⟨⟨r, s, ho, hs⟩, hx⟩
          exact ⟨r, _, openFor_snoc.mpr (.inr ⟨s, rfl, ho, hx⟩), hs⟩
      rw [old, ← ih]
      rcases h with ⟨h1, h2⟩ | ⟨t, h1, ⟨hx, h2⟩ | ⟨hx, h2⟩⟩ <;> rw [h1, h2]
      · simp
      · constructor
        · rintro ⟨_, h, _⟩; cases h
        · rintro ⟨⟨_, h, rfl, _⟩, h'⟩; cases h; exact absurd hx h'
      · constructor
        · rintro ⟨_, h, rfl, rfl⟩; cases h; exact ⟨⟨t, rfl, rfl, rfl⟩, hx⟩
        · rintro ⟨⟨_, h, rfl, rfl⟩, h'⟩; cases h; exact ⟨_, rfl, rfl, rfl⟩

/-- Restates the agreement of the watcher with the record. -/
theorem pulse_stream_watcher : LeanGtk.Spec.pulse_stream_watcher := by
  refine ⟨tenant_iff, fun _ => rfl, fun l x k => ?_⟩
  rw [watch_snoc]
  have quiet (h1 : ∀ c d, x ≠ .sent (.audio c d))
      (h2 : (Observer.see (Observer.watch l) x).played = (Observer.watch l).played) :
      (¬ ∃ channel data reply since, x = .sent (.audio channel data) ∧
        OpenFor l channel k reply since) ∧
        ((Observer.watch l).see x).played k = (Observer.watch l).played k :=
    ⟨fun ⟨c, d, _, _, h, _⟩ => h1 c d h, by rw [h2]⟩
  have other (h1 : ∀ c d, x ≠ .sent (.audio c d)) :
      (Observer.see (Observer.watch l) x).played = (Observer.watch l).played := by
    unfold Observer.see
    split <;> first | rfl | (split <;> rfl) | (exact absurd rfl (h1 _ _))
  cases x with
  | heard ev => exact .inr (quiet (fun _ _ => nofun) (other fun _ _ => nofun))
  | sent p =>
    cases p with
    | control tag r => exact .inr (quiet (fun _ _ => nofun) (other fun _ _ => nofun))
    | audio c d =>
      cases ht : (Observer.watch l).tenant c with
      | none =>
        refine .inr ⟨?_, by simp [Observer.see, ht]⟩
        rintro ⟨_, _, r, since, h, ho⟩
        cases h
        obtain ⟨t, h, _⟩ := (tenant_iff l c k r.spec).mpr ⟨r, since, ho, rfl⟩
        rw [ht] at h; cases h
      | some t =>
        by_cases hk : t.key = k
        · obtain ⟨r, since, ho, _⟩ := (tenant_iff l c k t.spec).mp ⟨t, ht, hk, rfl⟩
          exact .inl ⟨c, d, r, since, rfl, ho, by simp [Observer.see, ht, hk]⟩
        · refine .inr ⟨?_, by simp [Observer.see, ht, Ne.symm hk]⟩
          rintro ⟨_, _, r, since, h, ho⟩
          cases h
          obtain ⟨t', h, h', _⟩ := (tenant_iff l c k r.spec).mpr ⟨r, since, ho, rfl⟩
          rw [ht] at h; cases h; exact hk h'

/-! ## Credit and lifetime -/

/-- What is known of a reached state. -/
private theorem reached {lim : Limits} {h : History lim} (r : Reached lim h) :
    Legal lim h.happened ∧ ∃ asked, Good (Observer.watch h.happened) h.hushed asked h.state := by
  obtain ⟨config, cookie, s, bytes, is, ok, rfl⟩ := r
  exact ⟨(History.good ok is).1, _, (History.good ok is).2⟩

/-- What comes before was allowed too. -/
private theorem legal_left {lim : Limits} {l m : List Happened} (h : Legal lim (l ++ m)) :
    Legal lim l := fun a p b e => h a p (b ++ m) (by rw [e]; simp)

/-- An allowed packet of sound is within the credit the watcher knows. -/
private theorem legal_sound {lim : Limits} {l : List Happened} {x : Happened} {c : UInt32}
    (h : Legal lim (l ++ [x])) : soundOn c [x] = [] ∨
      ∃ t, (Observer.watch l).tenant c = some t ∧ (soundOn c [x]).length ≤ t.credit := by
  cases x with
  | heard ev => exact .inl rfl
  | sent p =>
    cases p with
    | control tag r => exact .inl rfl
    | audio c' d =>
      by_cases hc : c' = c
      · subst hc
        obtain ⟨t, spec, h1, _, _, _, _, _, h2⟩ := h l _ [] rfl
        exact .inr ⟨t, h1, by simpa [soundOn] using h2⟩
      · exact .inl (by simp [soundOn, hc])

/-- The credit the watcher knows is what was granted and not used. -/
private theorem credit_since {lim : Limits} {l : List Happened} (hl : Legal lim l) (c : UInt32)
    (t : Tenant) (ht : (Observer.watch l).tenant c = some t) :
    ∃ r since, OpenFor l c t.key r since ∧ r.spec = t.spec ∧
      t.credit + (soundOn c since).length = r.credit.toNat + granted c since := by
  induction l using snoc_ind generalizing t with
  | nil => cases ht
  | snoc l x ih =>
    rw [watch_snoc] at ht
    rcases see_tenant (Observer.watch l) x c with ⟨e, r, rfl, hc, h⟩ | ⟨hn, h⟩
    · rw [h] at ht; cases ht
      exact ⟨r, [], openFor_snoc.mpr (.inl ⟨rfl, e, rfl, rfl, hc⟩), rfl, rfl⟩
    · rcases h with ⟨_, h2⟩ | ⟨u, h1, ⟨_, h2⟩ | ⟨hx, h2⟩⟩ <;> rw [h2] at ht <;> cases ht
      obtain ⟨r, since, ho, hs, he⟩ := ih (legal_left hl) u h1
      refine ⟨r, _, openFor_snoc.mpr (.inr ⟨since, rfl, ho, hx⟩), hs, ?_⟩
      rw [granted_snoc, soundOn_snoc]
      show u.credit + granted c [x] - (soundOn c [x]).length + _ = _
      rcases legal_sound (c := c) hl with h0 | ⟨u', h3, h4⟩
      · rw [h0]; simp only [List.length_nil]; omega
      · rw [h1] at h3; cases h3; omega

/-- Restates `History.good` for the credit. -/
theorem pulse_stream_credit : LeanGtk.Spec.pulse_stream_credit := by
  intro lim h r
  obtain ⟨hl, -⟩ := reached r
  constructor
  · intro before e reply during after eq new
    have eq' : h.happened = (before ++ .heard (.reply e (.created reply)) :: during) ++ after := by
      rw [eq]; simp
    rw [eq'] at hl
    replace hl := legal_left hl
    clear eq eq'
    suffices H : (soundOn reply.channel during).length ≤
        reply.credit.toNat + granted reply.channel during ∧
        ∀ t, (Observer.watch (before ++ .heard (.reply e (.created reply)) :: during)).tenant
          reply.channel = some t → t.credit + (soundOn reply.channel during).length =
            reply.credit.toNat + granted reply.channel during from H.1
    induction during using snoc_ind with
    | nil =>
      refine ⟨Nat.zero_le _, fun t ht => ?_⟩
      rw [watch_snoc] at ht
      simp only [Observer.see, Observer.set, ↓reduceIte] at ht
      cases ht; rfl
    | snoc l x ih =>
      have e1 : before ++ .heard (.reply e (.created reply)) :: (l ++ [x]) =
        (before ++ .heard (.reply e (.created reply)) :: l) ++ [x] := by simp
      rw [e1] at hl ⊢
      obtain ⟨i1, i2⟩ := ih (fun e' r' m => new e' r' (List.mem_append_left _ m)) (legal_left hl)
      rw [granted_snoc, soundOn_snoc, watch_snoc]
      have sound := legal_sound (c := reply.channel) hl
      constructor
      · rcases sound with h0 | ⟨t, h1, h2⟩
        · rw [h0]; simp only [List.length_nil]; omega
        · have := i2 t h1; omega
      · intro t ht
        rcases see_tenant (Observer.watch (before ++ .heard (.reply e (.created reply)) :: l)) x
          reply.channel with ⟨e', r', rfl, hc, _⟩ | ⟨-, h⟩
        · exact absurd hc (new e' r' (by simp))
        · rcases h with ⟨_, h2⟩ | ⟨u, h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> rw [h2] at ht <;> cases ht
          have := i2 u h1
          show u.credit + granted reply.channel [x] - (soundOn reply.channel [x]).length + _ = _
          rcases sound with h0 | ⟨u', h3, h4⟩
          · rw [h0]; simp only [List.length_nil]; omega
          · rw [h1] at h3; cases h3; omega
  · intro c
    generalize h.happened = l at hl
    suffices H : (soundOn c l).length + (((Observer.watch l).tenant c).elim 0 Tenant.credit) ≤
        initialCredit c l + granted c l by omega
    induction l using snoc_ind with
    | nil => exact Nat.zero_le _
    | snoc l x ih =>
      have ih := ih (legal_left hl)
      rw [granted_snoc, soundOn_snoc, initial_snoc, watch_snoc]
      have sound := legal_sound (c := c) hl
      rcases see_tenant (Observer.watch l) x c with ⟨e, r, rfl, hc, h2⟩ | ⟨-, h⟩
      · rw [h2]
        have e1 : initialCredit c [.heard (.reply e (.created r))] = r.credit.toNat := by
          simp [initialCredit, hc]
        have e2 : soundOn c [.heard (.reply e (.created r))] = [] := rfl
        rw [e1, e2]
        simp only [Option.elim, List.length_nil]
        omega
      · rcases h with ⟨h1, h2⟩ | ⟨u, h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> rw [h1] at ih sound <;> rw [h2] <;>
          simp only [Option.elim] at ih ⊢ <;> rcases sound with h0 | ⟨u', h3, h4⟩ <;>
          first
            | (simp only [h0, List.length_nil]; omega)
            | (cases h3; done)
            | (cases h3; omega)

/-- Restates `History.good` for one packet of sound. -/
theorem pulse_stream_writes_whole_frames : LeanGtk.Spec.pulse_stream_writes_whole_frames := by
  intro lim h r past c d after eq
  obtain ⟨hl, -⟩ := reached r
  obtain ⟨t, spec, h1, h2, h3, h4, h5, h6, h7⟩ := hl past _ after eq
  rw [eq] at hl
  obtain ⟨reply, since, ho, hs, he⟩ := credit_since (legal_left hl) c t h1
  exact ⟨t.key, reply, since, spec, ho, hs.trans h2, h3, h4, h5, h6, by omega⟩

/-- Restates `History.good` for every packet. -/
theorem pulse_stream_lifetime : LeanGtk.Spec.pulse_stream_lifetime := by
  intro lim h r past p after eq
  obtain ⟨hl, -⟩ := reached r
  have known (c : UInt32) (t : Tenant) (ht : (Observer.watch past).tenant c = some t) :
      ∃ reply since, OpenFor past c t.key reply since := by
    obtain ⟨reply, since, ho, _⟩ := (tenant_iff past c t.key t.spec).mp ⟨t, ht, rfl, rfl⟩
    exact ⟨reply, since, ho⟩
  have ok := hl past p after eq
  cases p with
  | control tag q =>
    rcases ok with ⟨s, rfl⟩ | ⟨c, t, hc, ht⟩
    · exact .inl ⟨tag, s, rfl⟩
    · obtain ⟨reply, since, ho⟩ := known c t ht
      exact .inr ⟨c, _, reply, since, ho, .inr ⟨tag, q, rfl, hc⟩⟩
  | audio c d =>
    obtain ⟨t, _, ht, _⟩ := ok
    obtain ⟨reply, since, ho⟩ := known c t ht
    exact .inr ⟨c, _, reply, since, ho, .inl ⟨d, rfl⟩⟩

/-! ## What is sent -/

/-- Restates `History.good` for the bytes. -/
theorem pulse_stream_sends_session_bytes : LeanGtk.Spec.pulse_stream_sends_session_bytes := by
  intro lim config cookie s bytes ok is
  obtain ⟨-, g⟩ := History.good ok is
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨sis, h1, h2, h3⟩ := g.past
    refine ⟨sis, h1, h2.trans ?_, h3⟩
    congr 1
  · unfold State.holds at hk
    split at hk
    · rename_i x hx
      obtain ⟨h1, rfl⟩ := find_some hx
      exact (g.mine x h1 (by simpa using hk)).1
    · cases hk

/-- Restates `State.fine_step`. -/
theorem pulse_stream_bytes_are_the_packets :
    LeanGtk.Spec.pulse_stream_bytes_are_the_packets := by
  intro lim h r i
  obtain ⟨hl, asked, g⟩ := reached r
  obtain ⟨f, k⟩ := State.fine_step hl g i
  refine ⟨f.bytes, ?_⟩
  rcases h.state.hello_step i k with e | ⟨b, e, _, e'⟩ | e
  · exact .inl e
  · exact .inr (.inl ⟨b, e, e'⟩)
  · exact .inr (.inr e)

/-! ## Every event has an outcome -/

/-- Restates `State.onward_step` and `State.step_over`. -/
theorem pulse_stream_total : LeanGtk.Spec.pulse_stream_total := by
  intro lim h r i
  obtain ⟨-, asked, g⟩ := reached r
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · rcases h.state.onward_step i with ⟨h1, h2, _⟩ | ⟨_, h2, h3, h4, h5⟩
    · exact .inl ⟨h1.trans ho, h2⟩
    · exact .inr ⟨h2, h5, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.state.step_over i ho (g.ended ho)
    exact ⟨h3, h4, h1, h2⟩

/-- Restates `State.takeIn_notice` for each message. -/
theorem pulse_stream_notices : LeanGtk.Spec.pulse_stream_notices := by
  intro lim s b m ho hm
  dsimp only
  have e := s.takeIn_notice b m ho hm
  have q := Step.quiet_notice { state := { s with client := (s.client.receive b).state }
                                heard := [.notice m], hello := (s.client.receive b).send
                                send := (s.client.receive b).send } m
  refine ⟨rfl, by rw [e]; exact q.2.1, ?_, ?_, ?_⟩
  · rw [e]
    cases m with
    | underflow c =>
      cases c with
      | none => rfl
      | some c =>
        simp only [Step.notice]
        repeat' split
        · rfl
        · rw [Step.tell_underflow]; rfl
        · rfl
    | killed c =>
      simp only [Step.notice]
      split
      · rw [Step.gone_eq _ _ rfl]; split <;> rfl
      · rfl
    | _ => simp only [Step.notice]; first | done | (split <;> rfl)
  · intro h
    rw [e]
    cases m with
    | underflow c =>
      cases c with
      | none => exact ⟨rfl, rfl⟩
      | some c => simp only [Step.notice, h c rfl, and_self]
    | request c n => simp only [Step.notice, h c rfl, and_self]
    | overflow c => simp only [Step.notice, h c rfl, and_self]
    | killed c => simp only [Step.notice, h c rfl, and_self]
    | suspended c on => simp only [Step.notice, h c rfl, and_self]
    | _ => exact ⟨rfl, rfl⟩
  · intro c x ch hx
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro n rfl; simp only [Step.notice, hx]; exact ⟨rfl, rfl⟩
    · rintro on rfl; simp only [Step.notice, hx]; exact ⟨rfl, rfl⟩
    · rintro rfl; simp only [Step.notice, hx, and_self]
    · rintro rfl
      simp only [Step.notice, hx]
      cases x.forsaken with
      | true => exact ⟨rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Step.tell_underflow]; exact ⟨rfl, rfl⟩
    · rintro rfl
      simp only [Step.notice, hx]
      rw [Step.gone_eq _ _ rfl]
      cases x.forsaken <;> exact ⟨rfl, rfl⟩

/-! ## What is sent when -/

/-- After any inputs the state is sound and nothing is due. -/
private theorem reached_sound {lim : Limits} {h : History lim} (r : Reached lim h) :
    State.Sound h.state ∧ ∀ x ∈ h.state.slots, ¬ h.state.Due x := by
  obtain ⟨config, cookie, s, bytes, inputs, ok, rfl⟩ := r
  exact History.sound ok inputs

/-- Too little is queued to begin: fewer frames than the latency target and than the queue can
hold, and more may come. -/
private theorem ample_false {lim : Limits} (st : Audio.Stream lim) (h : st.contents ≠ []) :
    ample st = false ↔ st.phase ≠ .draining ∧ st.contents.length < st.latency ∧
      st.contents.length < st.cap := by
  have e : st.contents.length = st.queue.queued := Audio.Queue.length_contents st.queue
  have := List.length_pos_iff.mpr h
  rw [e] at this ⊢
  unfold ample cushion
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact and_congr_right fun _ => by omega

/-- Nothing is due (`History.sound`), and each phase has its request outstanding
(`Slot.Owes`). -/
theorem pulse_stream_sends_what_it_can : LeanGtk.Spec.pulse_stream_sends_what_it_can := by
  intro lim h r x hx
  obtain ⟨g, rest⟩ := reached_sound r
  have ho := g.owed.slots x hx
  have hd := rest x hx
  unfold Slot.Owes at ho
  unfold State.Due at hd
  dsimp only
  split
  · rename_i hp
    rw [hp] at hd
    simpa only [not_or, Decidable.not_not, Bool.not_eq_true] using hd
  · rename_i hp
    rw [hp] at ho
    obtain ⟨e, he, hk⟩ := mem_of_owed (k := x.key) (by rw [ho.1]; exact Nat.one_pos)
    exact ⟨e, he, hk, ho.2 e he hk⟩
  · rename_i hp
    rw [hp] at ho
    exact ho
  · rename_i ch hp
    rw [hp] at hd ho
    simp only [not_or, not_and] at hd
    obtain ⟨h1, h2, h3⟩ := hd
    refine ⟨h1, fun hb => ?_, fun hb => ?_, fun hf hx e he hk hs => ?_⟩
    · have := ho.2.2
      rw [ite_eq_left hb] at this
      exact mem_of_owed (by rw [this.resolve_right fun h => h1 h.1]; exact Nat.one_pos)
    · obtain ⟨f1, f2, f3, f4⟩ := h2 hb
      refine ⟨by simpa using f1, Decidable.not_not.mp f2, by simpa using f3, ?_⟩
      cases he : x.ending with
      | no => rfl
      | drain => exact absurd he f4
      | now => exact absurd he h1
    · refine Decidable.or_iff_not_imp_left.mpr fun hb => ?_
      have hq := ((Audio.Session.hasFrames_iff e.stream).mp hs).2.2.2
      cases hh : ch.hold with
      | false => exact absurd ⟨e, he, hk, hs, Nat.le_of_not_lt hb, .inl hh⟩ (h3 hf hx)
      | true =>
        refine ⟨rfl, (ample_false e.stream hq).mp ?_⟩
        cases ha : ample e.stream with
        | false => rfl
        | true => exact absurd ⟨e, he, hk, hs, Nat.le_of_not_lt hb, .inr ha⟩ (h3 hf hx)

/-- `State.mem_waiting` and `Slot.waits_iff`. -/
theorem pulse_stream_waits : LeanGtk.Spec.pulse_stream_waits := by
  intro lim h _ key
  dsimp only
  refine ⟨?_, ?_, fun he => List.eq_nil_iff_forall_not_mem.mpr fun ⟨k, w⟩ hm => ?_⟩
  · rw [State.mem_waiting]
    constructor
    · rintro ⟨x, hx, rfl, hw⟩
      obtain ⟨ch, h1, h2, h3, e, he, hk, hf, h4, h5, h6⟩ := Slot.waits_iff.mp hw
      have hq := (Audio.Session.hasFrames_iff e.stream).mp hf
      exact ⟨x, ch, e, ⟨hx, rfl, h1, h2, h3, he, hk, hq⟩, h4, h5,
        (ample_false e.stream hq.2.2.2).mp h6⟩
    · rintro ⟨x, ch, e, ⟨hx, rfl, h1, h2, h3, he, hk, hq⟩, h4, h5, h6⟩
      exact ⟨x, hx, rfl, Slot.waits_iff.mpr ⟨ch, h1, h2, h3, e, he, hk,
        (Audio.Session.hasFrames_iff e.stream).mpr hq, h4, h5,
        (ample_false e.stream hq.2.2.2).mpr h6⟩⟩
  · rw [State.mem_waiting]
    constructor
    · rintro ⟨x, hx, rfl, hw⟩
      obtain ⟨ch, h1, h2, h3, e, he, hk, hf, h4⟩ := Slot.waits_iff.mp hw
      exact ⟨x, ch, e, ⟨hx, rfl, h1, h2, h3, he, hk,
        (Audio.Session.hasFrames_iff e.stream).mp hf⟩, h4⟩
    · rintro ⟨x, ch, e, ⟨hx, rfl, h1, h2, h3, he, hk, hq⟩, h4⟩
      exact ⟨x, hx, rfl, Slot.waits_iff.mpr ⟨ch, h1, h2, h3, e, he, hk,
        (Audio.Session.hasFrames_iff e.stream).mpr hq, h4⟩⟩
  · obtain ⟨x, _, _, hw⟩ := State.mem_waiting.mp hm
    obtain ⟨_, _, _, _, e, hs, _, hf, _⟩ := Slot.waits_iff.mp hw
    exact ((Audio.Session.hasFrames_iff e.stream).mp hf).2.2.2 (he e hs)

/-- `State.release_step`; the rest is `pulse_stream_sends_what_it_can` after the release. -/
theorem pulse_stream_release : LeanGtk.Spec.pulse_stream_release := by
  intro lim h r key
  obtain ⟨g, rest⟩ := reached_sound r
  have h1 := State.release_step g rest key
  refine ⟨h1, fun x hx hk ch hp hf hx' e he hke hs => Nat.lt_of_not_le fun hb => ?_⟩
  have hd := (State.sound_step g (.release key)).2 x hx
  unfold State.Due at hd
  rw [hp] at hd
  simp only [not_or, not_and] at hd
  have hd := hd.2.2 hf hx'
  refine h1 (State.mem_waiting.mpr ⟨x, hx, hk, Slot.waits_iff.mpr
    ⟨ch, hp, hf, hx', e, he, hke.trans hk.symm, hs, hb, ?_, ?_⟩⟩)
  · cases hh : ch.hold with
    | true => rfl
    | false => exact absurd ⟨e, he, hke.trans hk.symm, hs, hb, .inl hh⟩ hd
  · cases ha : ample e.stream with
    | false => rfl
    | true => exact absurd ⟨e, he, hke.trans hk.symm, hs, hb, .inr ha⟩ hd

/-- Each kind of input leaves nothing due, and then the table is served without a packet
(`State.step_rest`). -/
theorem pulse_stream_quiescent : LeanGtk.Spec.pulse_stream_quiescent := by
  intro lim h r i
  obtain ⟨g, rest⟩ := reached_sound r
  dsimp only
  refine ⟨State.step_rest, ?_, ?_, ?_, ?_⟩
  · rintro r rfl ha hw
    exact (State.step_rest (State.request_rest rest
      (fun x hx h => hw x.key (State.mem_waiting.mpr ⟨x, hx, rfl, h⟩)) ha)).2
  · rintro ev rfl
    exact (State.step_rest (State.silent_rest rest g ev)).2
  · rintro b rfl hb
    refine (State.step_rest ?_).2
    cases ho : h.state.over with
    | true =>
      have e : h.state.takeIn (.receive b) = { state := h.state } := by
        simp only [State.takeIn, ho, ↓reduceIte]
      rw [e]; exact rest
    | false =>
      refine State.notice_rest rest ho (fun hr => ?_) ?_
      · cases hs : h.state.client.phase.isReady with
        | true => rfl
        | false =>
          obtain ⟨i, hi⟩ := ready_event h.state.client b hs hr
          rcases hb with hb | ⟨m, hb, _⟩ <;> rw [hb] at hi <;> simp at hi
      · refine hb.imp_right fun ⟨m, hm, hc⟩ => ⟨m, hm, ?_⟩
        exact ((pulse_stream_notices lim h.state b m ho hm).2.2.2.1 hc).1
  · intro hs hi
    refine (State.step_rest fun x hx => ?_).2
    rw [State.no_streams hs hi] at hx; cases hx

/-- `State.ending_owed` and `State.settled_step`. -/
theorem pulse_stream_ends_are_answered : LeanGtk.Spec.pulse_stream_ends_are_answered := by
  intro lim h r key hk
  obtain ⟨g, rest⟩ := reached_sound r
  have held := (held_iff g.owed.keys).mp hk
  refine ⟨State.ending_owed g rest held, fun i => ?_⟩
  exact (State.settled_step g held i).imp_left (held_iff (State.sound_step g i).1.owed.keys).mpr

/-- The count of the invariant (`Owed.most`). -/
theorem pulse_stream_requests_bounded : LeanGtk.Spec.pulse_stream_requests_bounded := by
  intro lim h r key
  have := (reached_sound r).1.owed.most key
  unfold owed at this
  rwa [List.countP_eq_length_filter] at this

end LeanGtk.Proofs

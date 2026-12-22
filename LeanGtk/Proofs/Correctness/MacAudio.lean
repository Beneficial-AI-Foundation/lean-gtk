import LeanGtk.Spec.Correctness.MacAudio

/-! # Proofs of `LeanGtk.Spec.Correctness.MacAudio` (Plan.md §4.15 M-7, M-8, M-9, M-10) -/

namespace LeanGtk.Proofs

open LeanGtk.Audio LeanGtk.Audio.Mac LeanGtk.Audio.Session

variable {lim : Limits}

/-! ## Lines -/

private theorem find_key {st : State lim} {k : StreamKey} {l : Line} (h : st.find k = some l) :
    l.key = k := by simpa using List.find?_some h

private theorem find_drop (st : State lim) (k' k : StreamKey) :
    (st.drop k').find k = if k' = k then none else st.find k := by
  unfold State.find State.drop
  dsimp only
  rw [List.find?_filter]
  split
  · rename_i h; subst h
    rw [List.find?_eq_none]; intro l _; simp
  · rename_i h
    congr 1; funext l
    by_cases hl : l.key = k
    · simp [hl, Ne.symm h]
    · simp [hl]

private theorem find_update (st : State lim) (k' k : StreamKey) (f : Line → Line)
    (hc : ∀ l, l.key = k' → (f l).key = k') :
    (st.update k' f).find k = if k' = k then (st.find k).map f else st.find k := by
  unfold State.find State.update
  dsimp only
  generalize st.lines = ls
  induction ls with
  | nil => simp
  | cons x ls ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases hx : x.key = k'
    · have e1 : (if (x.key == k') = true then f x else x) = f x := by simp [hx]
      rw [e1, hc x hx, hx]
      by_cases h : k' = k
      · simp [h]
      · simp [h, beq_eq_false_iff_ne.mpr h]
    · have e1 : (if (x.key == k') = true then f x else x) = x := by simp [hx]
      rw [e1]
      by_cases h : k' = k
      · subst h; simp [beq_eq_false_iff_ne.mpr hx]
      · by_cases hy : x.key = k
        · simp [hy, h]
        · simp [h, beq_eq_false_iff_ne.mpr hy]

private theorem find_add (st : State lim) (l : Line) (k : StreamKey) :
    (st.add l).find k = (st.find k).or (if l.key = k then some l else none) := by
  unfold State.find State.add
  dsimp only
  rw [List.find?_append]
  congr 1
  by_cases h : l.key = k <;> simp [h]

private theorem find_gone (st : State lim) (ev : Event) (k : StreamKey) :
    (st.gone ev).find k = st.find k := rfl

/-! ## The session -/

/-- An event about one stream that moves no frame. -/
private def Plain (ev : Event) : Prop :=
  match ev with
  | .started _ | .failed _ _ | .closed _ | .underflow _ => True
  | _ => False

private theorem plain_pcm (s : Session lim) {ev : Event} (h : Plain ev) :
    (s.event ev).pcm = none := by
  rcases s.event_cases ev with ⟨_, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
  · cases h
  · rw [h3]
  · rw [h3]
    show (e.device ev).pcm = none
    have hf : ∀ r, (e.fail r).pcm = none := by intro r; unfold Entry.fail; split <;> rfl
    cases ev with
    | failed _ r => exact hf r
    | closed _ => exact hf _
    | take _ _ => cases h
    | demand _ _ => cases h
    | lost _ => cases h
    | _ => rfl

private theorem ends_mem (s : Session lim) {ev : Event} (h : Plain ev) (k : StreamKey) :
    .drain k ∉ (s.event ev).actions ∧ .close k ∉ (s.event ev).actions := by
  have hr : ∀ j (st : Stream lim), .drain k ∉ readyFor j st ∧ .close k ∉ readyFor j st := by
    intro j st; unfold readyFor; split <;> simp
  rcases s.event_cases ev with ⟨_, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
  · cases h
  · rw [h3]; exact ⟨nofun, nofun⟩
  · rw [h3]
    show .drain k ∉ (e.device ev).actions ∧ .close k ∉ (e.device ev).actions
    have hf : ∀ r, .drain k ∉ (e.fail r).actions ∧ .close k ∉ (e.fail r).actions := by
      intro r
      unfold Entry.fail
      split
      · exact ⟨nofun, nofun⟩
      · simp only [describe, List.mem_cons, List.mem_append, reduceCtorEq, false_or, hr,
          or_false]
        split <;> simp
    cases ev with
    | failed _ r => exact hf r
    | closed _ => exact hf _
    | started _ => exact hr _ _
    | underflow _ => exact ⟨nofun, nofun⟩
    | take _ _ => cases h
    | demand _ _ => cases h
    | lost _ => cases h

/-- A key that an event leaves waiting was waiting, or the device is told. -/
private theorem leaving_event (s : Session lim) (ev : Event) {k : StreamKey}
    (h : k ∈ (s.event ev).session.leaving) :
    k ∈ s.leaving ∨ .drain k ∈ (s.event ev).actions ∨ .close k ∈ (s.event ev).actions := by
  by_cases hk : k ∈ s.leaving
  · exact .inl hk
  · exact .inr ((s.told_step (.device ev) k).1 h hk)

private theorem leaving_plain (s : Session lim) {ev : Event} (hp : Plain ev) {k : StreamKey}
    (h : k ∈ (s.event ev).session.leaving) : k ∈ s.leaving := by
  rcases leaving_event s ev h with h | h | h
  · exact h
  · exact absurd h (ends_mem s hp k).1
  · exact absurd h (ends_mem s hp k).2

/-- The end of a device stream. -/
private def Ends (ev : Event) (k : StreamKey) : Prop := ev = .closed k ∨ ∃ r, ev = .failed k r

private theorem Ends.plain {ev : Event} {k : StreamKey} (h : Ends ev k) : Plain ev := by
  rcases h with rfl | ⟨_, rfl⟩ <;> trivial

private theorem not_leaving_event (s : Session lim) {ev : Event} {k : StreamKey}
    (h : Ends ev k) : k ∉ (s.event ev).session.leaving := by
  have hb : k ∉ (s.before ev).leaving := by
    rcases h with rfl | ⟨_, rfl⟩ <;>
    · intro h; have := (List.mem_filter.mp h).2; simp at this
  have hd : ∀ e : Entry lim, (e.device ev).stream.isClosed = e.stream.isClosed := by
    intro e; rcases h with rfl | ⟨r, rfl⟩ <;> exact isClosed_fail _ _
  intro hk
  rcases s.event_cases ev with ⟨_, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
  · rcases h with h | ⟨_, h⟩ <;> cases h
  · rw [h3] at hk; exact hb hk
  · rw [h3] at hk
    replace hk : k ∈ leavingAfter (s.before ev).leaving e (e.device ev).stream := hk
    unfold leavingAfter at hk
    rw [hd] at hk
    split at hk
    · rename_i h; exact absurd (h.1.symm.trans h.2) nofun
    · exact hb hk

/-- The answers of the silent device move no frame. -/
private theorem plain_answers (as : List Action) :
    ∀ ev ∈ as.filterMap Null.Device.answer, Plain ev := by
  intro ev h
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp h
  rcases (Null.Device.key_answer ha).2 with rfl | rfl <;> trivial

private theorem leaving_foldl (evs : List Event) (h : ∀ ev ∈ evs, Plain ev) (s : Session lim)
    {k : StreamKey} (hk : k ∈ (evs.foldl (fun s e => (s.event e).session) s).leaving) :
    k ∈ s.leaving := by
  induction evs generalizing s with
  | nil => exact hk
  | cons ev evs ih =>
    exact leaving_plain s (h ev List.mem_cons_self)
      (ih (fun e he => h e (List.mem_cons_of_mem _ he)) _ hk)

private theorem leaving_gone (st : State lim) {ev : Event} {k' k : StreamKey} (h : Ends ev k')
    (hk : k ∈ (st.gone ev).session.leaving) : k ∈ st.session.leaving ∧ k ≠ k' := by
  have h1 := leaving_foldl _ (plain_answers _) _ hk
  exact ⟨leaving_plain _ h.plain h1, fun e => not_leaving_event st.session h (e ▸ h1)⟩

/-! ## Every end is answered -/

/-- The key's stream is being drained on the device. -/
private def Drains (st : State lim) (k : StreamKey) : Prop :=
  ∃ l, st.find k = some l ∧ l.draining = true

/-- Every stream the session waits for is being drained, or is about to be ended. -/
private def Pending (st : State lim) (as : List Action) : Prop :=
  ∀ k ∈ st.session.leaving, Drains st k ∨ .drain k ∈ as ∨ .close k ∈ as

private theorem Pending.act {st : State lim} {a : Action} {as : List Action}
    (h : Pending st (a :: as)) (cs : List Command) : Pending (State.act (st, cs) a).1 as := by
  -- An action that is no end, and whose change keeps every drain.
  have keep : ∀ (st' : State lim), st'.session = st.session → (∀ k, Drains st k → Drains st' k) →
      (∀ k, a ≠ .drain k ∧ a ≠ .close k) → Pending st' as := by
    intro st' hs hd ha k hk
    rcases h k (hs ▸ hk) with h | h | h
    · exact .inl (hd k h)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm (ha k).1
      · exact .inr (.inl h)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm (ha k).2
      · exact .inr (.inr h)
  have upd : ∀ (k' : StreamKey) (f : Line → Line), (∀ l, (f l).key = l.key) →
      (∀ l, l.draining = true → (f l).draining = true) →
      ∀ k, Drains st k → Drains (st.update k' f) k := by
    intro k' f hf hd k ⟨l, hl, hl'⟩
    have := find_update st k' k f (fun l h => (hf l).trans h)
    by_cases e : k' = k
    · exact ⟨f l, by rw [this]; simp only [e, ↓reduceIte, hl, Option.map_some], hd l hl'⟩
    · exact ⟨l, by rw [this]; simp only [e, ↓reduceIte, hl], hl'⟩
  -- The end of one stream, answered at once.
  have ends : ∀ (st' : State lim) (k' : StreamKey), st'.session = st.session →
      (∀ k, k ≠ k' → Drains st k → Drains st' k) → (a = .drain k' ∨ a = .close k') →
      Pending (st'.gone (.closed k')) as := by
    intro st' k' hs hd ha k hk
    obtain ⟨h1, h2⟩ := leaving_gone st' (.inl rfl) hk
    rw [hs] at h1
    have hne : ∀ b, (b = .drain k ∨ b = .close k) → b ≠ a := by
      rintro b (rfl | rfl) e <;> rcases ha with rfl | rfl <;> cases e <;> exact h2 rfl
    rcases h k h1 with h | h | h
    · exact .inl (hd k h2 h)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h (hne _ (.inl rfl))
      · exact .inr (.inl h)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h (hne _ (.inr rfl))
      · exact .inr (.inr h)
  unfold State.act
  split
  · exact keep _ rfl (upd _ _ (fun _ => rfl) fun _ h => h) (by simp)
  · exact keep _ rfl (upd _ _ (fun _ => rfl) fun _ h => h) (by simp)
  · exact keep _ rfl (upd _ _ (fun _ => rfl) fun _ h => h) (by simp)
  · rename_i k' l hl
    have hl : st.find k' = some l := hl
    have hu := upd k' Line.drain (fun _ => rfl) (fun _ _ => rfl)
    intro k hk
    by_cases e : k = k'
    · subst e
      refine .inl ⟨l.drain, ?_, rfl⟩
      show (st.update k Line.drain).find k = _
      rw [find_update st k k Line.drain (fun l h => h)]
      simp [hl]
    · rcases h k hk with h | h | h
      · exact .inl (hu k h)
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact absurd rfl e
        · exact .inr (.inl h)
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · exact .inr (.inr h)
  · refine ends _ _ rfl ?_ (.inr rfl)
    rintro k hk ⟨l, hl, hd⟩
    exact ⟨l, by rw [find_drop]; simp [Ne.symm hk, hl], hd⟩
  · exact ends _ _ rfl (fun _ _ h => h) (.inl rfl)
  · exact ends _ _ rfl (fun _ _ h => h) (.inr rfl)
  · rename_i a _ x' hn1 hn2 hn3 hn4 hn5 hn6 hn7
    refine keep _ rfl (fun _ h => h) fun k => ⟨fun e => ?_, fun e => ?_⟩
    · cases hf : st.find a.key with
      | none => exact hn6 k e hf
      | some l => exact hn4 k l e hf
    · cases hf : st.find a.key with
      | none => exact hn7 k e hf
      | some l => exact hn5 k l e hf

private theorem Pending.acts {st : State lim} {as : List Action} (h : Pending st as)
    (cs : List Command) : Pending (st.acts cs as).1 [] := by
  unfold State.acts
  induction as generalizing st cs with
  | nil => exact h
  | cons a as ih => exact ih (h.act cs) _

/-- A change of one line that keeps its drain. -/
private theorem drains_update {st : State lim} {k' : StreamKey} {f : Line → Line}
    (hc : ∀ l, l.key = k' → (f l).key = k')
    (hd : ∀ l, st.find k' = some l → l.draining = true → (f l).draining = true) {k : StreamKey}
    (h : Drains st k) : Drains (st.update k' f) k := by
  obtain ⟨l, hl, hl'⟩ := h
  have := find_update st k' k f hc
  by_cases e : k' = k
  · exact ⟨f l, by rw [this]; simp only [e, ↓reduceIte, hl, Option.map_some], hd l (e ▸ hl) hl'⟩
  · exact ⟨l, by rw [this]; simp only [e, ↓reduceIte, hl], hl'⟩

/-- The end of a stream ends what is pending for it. -/
private theorem Pending.gone {st : State lim} {as : List Action} (h : Pending st as)
    {k' : StreamKey} (ha : ∀ a ∈ as, a.key = k') {ev : Event} (he : Ends ev k') :
    Pending ((st.drop k').gone ev) [] := by
  intro k hk
  obtain ⟨h1, h2⟩ := leaving_gone (st.drop k') he hk
  rcases h k h1 with ⟨l, hl, hd⟩ | h | h
  · refine .inl ⟨l, ?_, hd⟩
    rw [find_gone, find_drop]; simp [Ne.symm h2, hl]
  · exact absurd (ha _ h) h2
  · exact absurd (ha _ h) h2

/-- What an event leaves pending is in its actions. -/
private theorem Pending.event {st : State lim} (h : Pending st []) (ev : Event) :
    Pending { st with session := (st.session.event ev).session }
      (st.session.event ev).actions := by
  intro k hk
  rcases leaving_event st.session ev hk with h1 | h1
  · rcases h k h1 with h2 | h2 | h2
    · exact .inl h2
    · cases h2
    · cases h2
  · exact .inr h1

private theorem Pending.plain {st : State lim} (h : Pending st []) {ev : Event} (hp : Plain ev) :
    Pending { st with session := (st.session.event ev).session } [] := by
  intro k hk
  exact h k (leaving_plain _ hp hk)

private theorem Pending.request {st : State lim} (h : Pending st []) (q : Request) :
    Pending (st.request q).state [] := by
  have h1 : Pending { st with session := (st.session.handle q).session }
      (st.session.handle q).actions := by
    intro k hk
    by_cases hold : k ∈ st.session.leaving
    · rcases h k hold with h2 | h2 | h2
      · exact .inl h2
      · cases h2
      · cases h2
    · exact .inr ((st.session.told_step (.request q) k).1 hk hold)
  unfold State.request
  dsimp only
  split
  · rename_i k' _ spec latency _ rest hacts
    rw [hacts] at h1
    have h2 : Pending { st with session := (st.session.handle q).session } rest := by
      intro k hk
      rcases h1 k hk with h | h | h
      · exact .inl h
      · exact .inr (.inl (by simpa using h))
      · exact .inr (.inr (by simpa using h))
    split
    · refine Pending.acts (st := State.add _ _) ?_ _
      intro k hk
      rcases h2 k hk with ⟨l, hl, hd⟩ | h
      · exact .inl ⟨l, by rw [find_add, hl]; rfl, hd⟩
      · exact .inr h
    · exact h2.acts _
  · exact h1.acts _

private theorem key_take (s : Session lim) (k : StreamKey) (c : Nat) :
    ∀ a ∈ (s.event (.take k c)).actions, a.key = k :=
  Null.key_actions_event s rfl

private theorem Pending.feed {st : State lim} (h : Pending st []) {l : Line}
    (hl : st.find l.key = some l) (r : Report) : Pending (st.feed l r).state [] := by
  unfold State.feed
  dsimp only
  generalize hs : (if l.underruns < r.underruns then
    (st.session.event (.underflow l.key)).session else st.session) = s
  have h1 : Pending { st with session := s } [] := by
    rw [← hs]
    split
    · exact h.plain (ev := .underflow l.key) trivial
    · exact h
  have h2 := h1.event (.take l.key (r.room * l.spec.frameBytes))
  dsimp only at h2
  split
  · exact h2.gone (key_take _ _ _) (.inr ⟨_, rfl⟩)
  · split
    · refine Pending.acts ?_ _
      intro k hk
      rcases h2 k hk with h | h
      · refine .inl (drains_update (f := fun _ => l.fill r _ _) (fun _ _ => rfl) ?_ h)
        intro l' hl' hd
        have : l = l' := Option.some.inj (hl.symm.trans hl')
        exact this ▸ hd
      · exact .inr h
    · exact h2.gone (key_take _ _ _) (.inr ⟨_, rfl⟩)

private theorem Pending.status {st : State lim} (h : Pending st []) (k : StreamKey)
    (b : ByteArray) : Pending (st.status k b).state [] := by
  unfold State.status
  split
  · exact h
  · rename_i l hl
    have hk := find_key hl
    subst hk
    split
    · exact h.gone nofun (.inr ⟨_, rfl⟩)
    · split
      · split
        · rename_i r _ _ hd
          unfold State.drainOn
          split
          · exact h.gone nofun (.inl rfl)
          · intro k hk
            rcases h k hk with h | h
            · exact .inl (drains_update (f := fun _ => l.draw _) (fun _ _ => rfl)
                (fun _ _ _ => hd) h)
            · exact .inr h
        · exact h.feed hl _
      · exact h.gone nofun (.inr ⟨_, rfl⟩)

private theorem Pending.demand {x : State lim × List Command} (h : Pending x.1 []) (ev : Event) :
    Pending (State.demand x ev).1 [] := by
  unfold State.demand
  split
  · split
    · exact (h.event _).acts _
    · exact h
  · exact h

private theorem find_wait (st : State lim) (g : Null.Device) (d : Nat) (k : StreamKey) :
    ({ st with silent := g, lines := st.lines.map fun l => { l with wait := l.wait - d } } :
      State lim).find k = (st.find k).map fun l => { l with wait := l.wait - d } := by
  unfold State.find
  dsimp only
  rw [List.find?_map]
  rfl

private theorem Pending.advance {st : State lim} (h : Pending st []) (d : Nat) :
    Pending (st.advance d).state [] := by
  unfold State.advance
  dsimp only
  generalize st.silent.demands _ _ _ = evs
  have h0 : Pending ({ st with
      silent := st.silent.advance st.wantsTime d
      lines := st.lines.map fun l => { l with wait := l.wait - d } } : State lim) [] := by
    intro k hk
    rcases h k hk with ⟨l, hl, hd⟩ | h
    · exact .inl ⟨{ l with wait := l.wait - d }, by rw [find_wait, hl]; rfl, hd⟩
    · exact .inr h
  generalize ({ st with silent := _, lines := _ } : State lim) = st' at h0
  suffices ∀ x : State lim × List Command, Pending x.1 [] →
      Pending (evs.foldl State.demand x).1 [] from this (st', []) h0
  induction evs with
  | nil => exact fun _ h => h
  | cons ev evs ih => exact fun x h => ih _ (h.demand ev)

private theorem Pending.step {st : State lim} (h : Pending st []) (i : Audio.Mac.Input) :
    Pending (st.step i).state [] := by
  cases i with
  | request q => exact h.request q
  | opened k e =>
    unfold State.step State.opened
    dsimp only
    split
    · exact h
    · exact h.gone nofun (.inr ⟨_, rfl⟩)
    · exact (h.event _).acts _
  | status k b => exact h.status k b
  | wrote k n =>
    unfold State.step State.wrote
    dsimp only
    split
    · exact h
    · split
      · exact h
      · exact h.gone nofun (.inr ⟨_, rfl⟩)
  | failed k r =>
    unfold State.step State.failed
    dsimp only
    split
    · exact h
    · exact h.gone nofun (.inr ⟨_, rfl⟩)
  | advance d => exact h.advance d

/-- A look that a drain survives costs patience. -/
private theorem patience_draw {l : Line} {r : Report} (ha : l.Accepts r) (hv : r.Valid)
    (h : ¬ (r.finished = r.written ∨ (r.finished ≤ l.finished ∧ maxStalls ≤ l.stalls))) :
    (l.draw r).patience < l.patience := by
  have h1 : r.written = l.written := ha.1
  have h2 := hv.finished_le
  have h3 := hv.taken_le
  have h4 : l.finished ≤ r.finished := by
    unfold Line.finished
    cases hl : l.last with
    | none => exact Nat.zero_le _
    | some old => exact (ha.2.2.2 old hl).2.2.2.2.1
  have e1 : (l.draw r).finished = r.finished := rfl
  have e2 : (l.draw r).written = l.written := rfl
  have e3 : (l.draw r).stalls = if l.finished < r.finished then 0 else l.stalls + 1 := rfl
  unfold Line.patience
  rw [e1, e2, e3]
  unfold maxStalls at h ⊢
  split <;> omega

private theorem drain_look {st : State lim} {k : StreamKey} {l : Line} (hl : st.find k = some l)
    (hd : l.draining = true) (b : ByteArray) :
    let after := (st.step (.status k b)).state
    (after.find k = none ∧ k ∉ after.session.leaving) ∨
      ∃ l', after.find k = some l' ∧ l'.draining = true ∧ l'.patience < l.patience := by
  have out : ∀ ev, Ends ev k → ((st.drop k).gone ev).find k = none ∧
      k ∉ ((st.drop k).gone ev).session.leaving := fun ev he =>
    ⟨by rw [find_gone, find_drop]; simp, fun h => (leaving_gone (st.drop k) he h).2 rfl⟩
  have hk := find_key hl
  dsimp only [State.step]
  unfold State.status
  simp only [hl]
  split
  · exact .inl (out _ (.inr ⟨_, rfl⟩))
  · rename_i r hr
    by_cases ha : l.Accepts r
    · simp only [ha, ↓reduceIte, hd, State.drainOn]
      split
      · rw [← hk] at out ⊢; exact .inl (out _ (.inl rfl))
      · rename_i hn
        refine .inr ⟨l.draw r, ?_, hd, patience_draw ha (Report.decode_ok hr).2 hn⟩
        have := find_update st l.key k (fun _ => l.draw r) (fun _ _ => rfl)
        rw [this]; simp only [hk, ↓reduceIte, hl, Option.map_some]
    · simp only [ha, ↓reduceIte]
      exact .inl (out _ (.inr ⟨_, rfl⟩))

private theorem history_append (h : Audio.Mac.History lim) (is : List Audio.Mac.Input)
    (i : Audio.Mac.Input) : h.run (is ++ [i]) = (h.run is).step i := by
  simp [Audio.Mac.History.run, List.foldl_append]

private theorem pending_run (output : Option DeviceFormat) (is : List Audio.Mac.Input) :
    Pending (Audio.Mac.History.run { state := .start lim output } is).state [] := by
  unfold Audio.Mac.History.run
  have h0 : Pending ({ state := .start lim output } : Audio.Mac.History lim).state [] := nofun
  generalize ({ state := .start lim output } : Audio.Mac.History lim) = h at h0
  induction is generalizing h with
  | nil => exact h0
  | cons i is ih => exact ih _ (h0.step i)

/-- The invariant is `Pending`: the session tells the device of every end (`told_step`). -/
theorem audio_mac_every_end_is_answered : LeanGtk.Spec.audio_mac_every_end_is_answered := by
  refine ⟨?_, ?_⟩
  · intro lim output inputs st k hk
    have h := pending_run output inputs k hk
    simp only [List.not_mem_nil, or_false] at h
    refine ⟨h, ?_⟩
    obtain ⟨l, hl, hd⟩ := h
    have hm : l ∈ st.lines.filter st.wantsLook :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hl, by simp [State.wantsLook, hd]⟩
    unfold State.nextTick
    rw [List.isSome_min?_iff]
    intro h
    have := (List.append_eq_nil_iff.mp h).1
    rw [List.map_eq_nil_iff.mp this] at hm
    cases hm
  · intro lim st k l hl hd
    refine ⟨drain_look hl hd, ?_⟩
    intro reason
    simp only [State.step, State.failed, hl]
    exact ⟨by show ((st.drop k).gone _).find k = none; rw [find_gone, find_drop]; simp,
      fun h => (leaving_gone (st.drop k) (.inr ⟨_, rfl⟩) h).2 rfl⟩

/-! ## Commands -/

/-- An action that gives no command. -/
private def Mild (a : Action) : Prop :=
  match a with
  | .ready _ | .drain _ => True
  | _ => False

private theorem mild_ready (k : StreamKey) (st : Stream lim) : ∀ a ∈ readyFor k st, Mild a := by
  unfold readyFor; split
  · intro a ha; rw [List.mem_singleton.mp ha]; trivial
  · nofun

private theorem mild_drained (e : Entry lim) (st : Stream lim) : ∀ a ∈ drained e st, Mild a := by
  unfold drained; split
  · intro a ha; rw [List.mem_singleton.mp ha]; trivial
  · nofun

/-- Fetching frames, or a start, never asks for more than a look or a drain. -/
private theorem mild_event (s : Session lim) {ev : Event}
    (h : (∃ k, ev = .started k) ∨ (∃ k c, ev = .take k c) ∨ ∃ k n, ev = .demand k n) :
    ∀ a ∈ (s.event ev).actions, Mild a := by
  rcases s.event_cases ev with ⟨_, rfl, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
  · simp at h
  · rw [h3]; nofun
  · rw [h3]
    show ∀ a ∈ (e.device ev).actions, Mild a
    rcases h with ⟨k, rfl⟩ | ⟨k, c, rfl⟩ | ⟨k, n, rfl⟩
    · exact mild_ready _ _
    · exact mild_drained _ _
    · unfold Entry.device
      dsimp only
      split
      · exact mild_drained _ _
      · nofun

private theorem act_mild {x : State lim × List Command} {a : Action} (h : Mild a) :
    (State.act x a).2 = x.2 ∧ ∀ k l, x.1.find k = some l →
      ∃ l', (State.act x a).1.find k = some l' ∧ l'.last = l.last := by
  have upd : ∀ (k' : StreamKey) (f : Line → Line), (∀ l, (f l).key = l.key) →
      (∀ l, (f l).last = l.last) → ∀ k l, x.1.find k = some l →
      ∃ l', (x.1.update k' f).find k = some l' ∧ l'.last = l.last := by
    intro k' f hf hd k l hl
    have := find_update x.1 k' k f (fun l h => (hf l).trans h)
    by_cases e : k' = k
    · exact ⟨f l, by rw [this]; simp only [e, ↓reduceIte, hl, Option.map_some], hd l⟩
    · exact ⟨l, by rw [this]; simp only [e, ↓reduceIte, hl], rfl⟩
  unfold State.act
  split
  · cases h
  · cases h
  · exact ⟨rfl, upd _ _ (fun _ => rfl) fun _ => rfl⟩
  · exact ⟨rfl, upd _ _ (fun _ => rfl) fun _ => rfl⟩
  · cases h
  · exact ⟨rfl, fun k l hl => ⟨l, hl, rfl⟩⟩
  · cases h
  · exact ⟨rfl, fun k l hl => ⟨l, hl, rfl⟩⟩

private theorem acts_mild (as : List Action) (h : ∀ a ∈ as, Mild a) (st : State lim)
    (cs : List Command) : (st.acts cs as).2 = cs ∧ ∀ k l, st.find k = some l →
      ∃ l', (st.acts cs as).1.find k = some l' ∧ l'.last = l.last := by
  unfold State.acts
  suffices ∀ x : State lim × List Command, (as.foldl State.act x).2 = x.2 ∧
      ∀ k l, x.1.find k = some l → ∃ l', (as.foldl State.act x).1.find k = some l' ∧
        l'.last = l.last from this (st, cs)
  induction as with
  | nil => exact fun x => ⟨rfl, fun k l hl => ⟨l, hl, rfl⟩⟩
  | cons a as ih =>
    intro x
    obtain ⟨h1, h2⟩ := act_mild (x := x) (h a List.mem_cons_self)
    obtain ⟨h3, h4⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (State.act x a)
    refine ⟨h3.trans h1, fun k l hl => ?_⟩
    obtain ⟨l1, a1, a2⟩ := h2 k l hl
    obtain ⟨l2, b1, b2⟩ := h4 k l1 a1
    exact ⟨l2, b1, b2.trans a2⟩

/-- A command that writes nothing. -/
private def Dry (c : Command) : Prop := ∀ k b, c ≠ .write k b

private theorem act_dry (x : State lim × List Command) (a : Action)
    (h : ∀ c ∈ x.2, Dry c) : ∀ c ∈ (State.act x a).2, Dry c := by
  unfold State.act
  split <;> try exact h
  all_goals
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · rw [List.mem_singleton.mp hc]; intro _ _; nofun

private theorem acts_dry (st : State lim) (cs : List Command) (as : List Action)
    (h : ∀ c ∈ cs, Dry c) : ∀ c ∈ (st.acts cs as).2, Dry c := by
  unfold State.acts
  suffices ∀ x : State lim × List Command, (∀ c ∈ x.2, Dry c) →
      ∀ c ∈ (as.foldl State.act x).2, Dry c from this (st, cs) h
  induction as with
  | nil => exact fun _ h => h
  | cons a as ih => exact fun x h => ih _ (act_dry x a h)

/-- What a take gives: at most the credit, in whole frames. -/
private theorem take_pcm (s : Session lim) {k : StreamKey} {c : Nat} {p : Pcm}
    (h : (s.event (.take k c)).pcm = some p) :
    p.bytes.size ≤ c ∧ p.bytes.size % p.spec.frameBytes = 0 := by
  rcases s.event_cases (.take k c) with ⟨_, h1, _⟩ | ⟨_, _, _, h3⟩ | ⟨e, he, _, hc, h3⟩
  · cases h1
  · rw [h3] at h; cases h
  · rw [h3] at h
    have : (e.stream.take c).1 = p := Option.some.inj h
    rw [← this]
    refine ⟨e.stream.size_take_le c, ?_⟩
    rw [Stream.spec_take]
    exact e.stream.whole_take c

/-- The commands of `feed`: one write that fits, nothing, or the end of the stream. -/
private theorem feed_commands (st : State lim) (l : Line) (r : Report) :
    (st.feed l r).commands = [.close l.key] ∨ (st.feed l r).commands = [] ∨
      ∃ b, (st.feed l r).commands = [.write l.key b] ∧ 0 < b.size ∧
        b.size % l.spec.frameBytes = 0 ∧ b.size ≤ r.room * l.spec.frameBytes := by
  unfold State.feed
  dsimp only
  generalize (if l.underruns < r.underruns then
    (st.session.event (.underflow l.key)).session else st.session) = s
  split
  · exact .inl rfl
  · rename_i p hp
    split
    · rename_i hs
      dsimp only
      rw [(acts_mild _ (mild_event s (.inr (.inl ⟨_, _, rfl⟩))) _ _).1]
      split
      · exact .inr (.inl rfl)
      · rename_i hf
        obtain ⟨h1, h2⟩ := take_pcm s hp
        refine .inr (.inr ⟨p.bytes, rfl, ?_, hs ▸ h2, h1⟩)
        apply Nat.pos_of_ne_zero
        intro h0
        apply hf
        unfold Pcm.frames Spec.framesOfBytes
        rw [h0, Nat.zero_div]
    · exact .inl rfl

/-- The commands of `status`. -/
private theorem status_commands (st : State lim) (k : StreamKey) (b : ByteArray) :
    (st.status k b).commands = [.close k] ∨ (st.status k b).commands = [] ∨
      ∃ d r l, (st.status k b).commands = [.write k d] ∧ Report.decode b = .ok r ∧
        st.find k = some l ∧ 0 < d.size ∧ d.size % l.spec.frameBytes = 0 ∧
        d.size ≤ r.room * l.spec.frameBytes := by
  unfold State.status
  split
  · exact .inr (.inl rfl)
  · rename_i l hl
    have hk := find_key hl
    subst hk
    split
    · exact .inl rfl
    · rename_i r hr
      split
      · split
        · unfold State.drainOn
          split
          · exact .inl rfl
          · exact .inr (.inl rfl)
        · rcases feed_commands st l r with h | h | ⟨d, h⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨d, r, l, h.1, hr, hl, h.2⟩)
      · exact .inl rfl

private theorem demand_commands (x : State lim × List Command) (ev : Event) :
    (State.demand x ev).2 = x.2 := by
  unfold State.demand
  split
  · split
    · exact (acts_mild _ (mild_event _ (.inr (.inr ⟨_, _, rfl⟩))) _ _).1
    · rfl
  · rfl

private theorem demands_commands (evs : List Event) (x : State lim × List Command) :
    (evs.foldl State.demand x).2 = x.2 := by
  induction evs generalizing x with
  | nil => rfl
  | cons ev evs ih => exact (ih _).trans (demand_commands x ev)

private theorem advance_commands (st : State lim) (d : Nat) :
    ∀ c ∈ (st.advance d).commands, ∃ k, c = .status k := by
  unfold State.advance
  dsimp only
  rw [demands_commands, List.nil_append]
  intro c hc
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨_, rfl⟩

private theorem opened_commands (st : State lim) (k : StreamKey) (e : Option String) :
    (st.opened k e).commands = [] := by
  unfold State.opened
  split
  · rfl
  · rfl
  · exact (acts_mild _ (mild_event _ (.inl ⟨_, rfl⟩)) _ _).1

private theorem request_dry (st : State lim) (q : Request) :
    ∀ c ∈ (st.request q).commands, Dry c := by
  unfold State.request
  dsimp only
  split
  · split
    · refine acts_dry _ _ _ ?_
      intro c hc; rw [List.mem_singleton.mp hc]; intro _ _; nofun
    · exact acts_dry _ _ _ nofun
  · exact acts_dry _ _ _ nofun

private theorem wrote_commands (st : State lim) (k : StreamKey) (n : Nat) :
    (st.wrote k n).commands = [] ∨ (st.wrote k n).commands = [.close k] := by
  unfold State.wrote
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

private theorem failed_commands (st : State lim) (k : StreamKey) (r : String) :
    (st.failed k r).commands = [] ∨ (st.failed k r).commands = [.close k] := by
  unfold State.failed
  split
  · exact .inl rfl
  · exact .inr rfl

/-- Only `feed` writes (`feed_commands`), and a take gives at most its credit. -/
theorem audio_mac_writes_fit_the_ring : LeanGtk.Spec.audio_mac_writes_fit_the_ring := by
  intro lim st i
  have dry : (∀ c ∈ (st.step i).commands, Dry c) →
      ((st.step i).commands.filter fun c => c matches .write _ _).length ≤ 1 ∧
      ∀ k b, .write k b ∈ (st.step i).commands →
        ∃ bytes r l, i = .status k bytes ∧ Report.decode bytes = .ok r ∧ st.find k = some l ∧
          0 < b.size ∧ b.size % l.spec.frameBytes = 0 ∧
          b.size ≤ (r.capacity - (r.written - r.taken)) * l.spec.frameBytes := by
    intro h
    refine ⟨?_, fun k b hb => absurd rfl (h _ hb k b)⟩
    rw [List.filter_eq_nil_iff.mpr]
    · exact Nat.zero_le _
    · intro c hc
      cases c with
      | write k b => exact absurd rfl (h _ hc k b)
      | _ => simp
  have one : ∀ k, (st.step i).commands = [] ∨ (st.step i).commands = [.close k] →
      ∀ c ∈ (st.step i).commands, Dry c := by
    rintro k (h | h) <;> rw [h]
    · nofun
    · intro c hc; rw [List.mem_singleton.mp hc]; intro _ _; nofun
  cases i with
  | request q => exact dry (request_dry st q)
  | opened k e => exact dry (one k (.inl (opened_commands st k e)))
  | wrote k n => exact dry (one k (wrote_commands st k n))
  | failed k r => exact dry (one k (failed_commands st k r))
  | advance d =>
    refine dry fun c hc => ?_
    obtain ⟨k, rfl⟩ := advance_commands st d c hc
    intro _ _; nofun
  | status k bytes =>
    rcases status_commands st k bytes with h | h | ⟨d, r, l, h, h1, h2, h3⟩
    · exact dry (one k (.inr h))
    · exact dry (one k (.inl h))
    · replace h : (st.step (.status k bytes)).commands = [.write k d] := h
      rw [h]
      refine ⟨by simp, ?_⟩
      intro k' b hb
      have := List.mem_singleton.mp hb
      cases this
      exact ⟨bytes, r, l, rfl, h1, h2, h3⟩

/-- By the commands of each reply. -/
theorem audio_mac_replies_come_to_an_end : LeanGtk.Spec.audio_mac_replies_come_to_an_end := by
  refine ⟨fun c => by cases c <;> simp [Command.rank], ?_⟩
  intro lim st c i ha c' hc'
  have one : ∀ k, 1 < c.rank → ((st.step i).commands = [] ∨ (st.step i).commands = [.close k]) →
      c'.rank < c.rank := by
    rintro k h1 (h | h) <;> rw [h] at hc'
    · cases hc'
    · rw [List.mem_singleton.mp hc']; exact h1
  cases i with
  | request q => cases c <;> cases ha
  | advance d => cases c <;> cases ha
  | opened k e =>
    refine one k ?_ (.inl (opened_commands st k e))
    cases c <;> simp_all [Command.Answers, Command.rank]
  | wrote k n =>
    refine one k ?_ (wrote_commands st k n)
    cases c <;> simp_all [Command.Answers, Command.rank]
  | failed k r =>
    refine one k ?_ (failed_commands st k r)
    cases c <;> simp_all [Command.Answers, Command.rank]
  | status k b =>
    have hr : c.rank = 3 := by cases c <;> simp_all [Command.Answers, Command.rank]
    rw [hr]
    replace hc' : c' ∈ (st.status k b).commands := hc'
    rcases status_commands st k b with h | h | ⟨d, _, _, h, _⟩ <;> rw [h] at hc'
    · rw [List.mem_singleton.mp hc']; exact (by simp [Command.rank])
    · cases hc'
    · rw [List.mem_singleton.mp hc']; exact (by simp [Command.rank])

/-! ## The status -/

/-- By `Report.decode_ok`, and since only `drainOn` and `feed` keep the line. -/
theorem audio_mac_status_is_checked : LeanGtk.Spec.audio_mac_status_is_checked := by
  have hmax : maxCount < 2 ^ 62 := by decide
  refine ⟨?_, ?_⟩
  · intro b r h
    obtain ⟨h1, v⟩ := Report.decode_ok h
    exact ⟨h1, v.capacity_pos, v.capacity_le, v.finished_le, v.taken_le, v.flushed_le, v.fits,
      Nat.lt_of_le_of_lt v.written_le hmax, Nat.lt_of_le_of_lt v.underruns_le hmax,
      Nat.lt_of_le_of_lt v.silence_le hmax⟩
  · intro lim st k b l hl
    have hk := find_key hl
    subst hk
    have out : ∀ (st' : State lim) ev, ((st'.drop l.key).gone ev).find l.key = none := by
      intro st' ev; rw [find_gone, find_drop]; simp
    dsimp only [State.step]
    unfold State.status
    simp only [hl]
    split
    · exact .inl ⟨out _ _, rfl⟩
    · rename_i r hr
      by_cases ha : l.Accepts r
      · have good : ∀ l' (st' : State lim), st'.find l.key = some l' → l'.last = some r →
            ∃ r' l'', Report.decode b = .ok r' ∧ st'.find l.key = some l'' ∧
              l''.last = some r' ∧ r'.error = 0 ∧ r'.written = l.written ∧ r'.capacity ≤ l.ring ∧
              ∀ old, l.last = some old →
                r'.capacity = old.capacity ∧ old.written ≤ r'.written ∧ old.taken ≤ r'.taken ∧
                  old.flushed ≤ r'.flushed ∧ old.finished ≤ r'.finished ∧
                  old.underruns ≤ r'.underruns ∧ old.silence ≤ r'.silence :=
          fun l' _ h1 h2 => ⟨r, l', hr, h1, h2, ha.2.2.1, ha.1, ha.2.1, ha.2.2.2⟩
        have upd : ∀ (st' : State lim) (l' : Line), st'.find l.key = some l → l'.key = l.key →
            (st'.update l.key fun _ => l').find l.key = some l' := by
          intro st' l' h1 h2
          rw [find_update st' l.key l.key _ (fun _ _ => h2)]
          simp only [↓reduceIte, h1, Option.map_some]
        simp only [ha, ↓reduceIte]
        split
        · unfold State.drainOn
          split
          · exact .inl ⟨out _ _, rfl⟩
          · exact .inr (good _ _ (upd st (l.draw r) hl rfl) rfl)
        · unfold State.feed
          dsimp only
          generalize (if l.underruns < r.underruns then
            (st.session.event (.underflow l.key)).session else st.session) = s
          split
          · exact .inl ⟨out _ _, rfl⟩
          · split
            · obtain ⟨l', a1, a2⟩ := (acts_mild _ (mild_event s (.inr (.inl ⟨_, _, rfl⟩))) _ _).2
                _ _ (upd { st with session := (s.event (.take l.key
                  (r.room * l.spec.frameBytes))).session } (l.fill r _ _) hl rfl)
              exact .inr (good _ _ a1 a2)
            · exact .inl ⟨out _ _, rfl⟩
      · simp only [ha, ↓reduceIte]
        exact .inl ⟨out _ _, rfl⟩

/-! ## Rest -/

/-- Without a stream that wants time there is no line to look at and no demand. -/
theorem audio_mac_rests_when_nothing_plays : LeanGtk.Spec.audio_mac_rests_when_nothing_plays := by
  intro lim st h hd
  have hw : st.wantsTime = fun _ => false := by
    funext k; unfold State.wantsTime
    rw [Null.Rig.wants_of_not_needsClock h, Bool.false_and]
  have looks : ∀ (st' : State lim) (l : Line), st'.session = st.session →
      l.draining = false → st'.wantsLook l = false := by
    intro st' l hs hl
    unfold State.wantsLook
    rw [hs, hl, Bool.false_or]
    split
    · rename_i e he
      have := List.any_eq_false.mp h e (findKey_some he).1
      cases h1 : e.stream.hasFrames <;> cases h2 : e.stream.expecting <;>
        simp_all [Stream.wantsTime]
    · rfl
  have hdem : ∀ d, st.silent.demands lim.audioQueue st.wantsTime d = [] := by
    intro d
    unfold Null.Device.demands
    rw [List.filterMap_eq_nil_iff]
    intro l _; simp [Null.Device.demandOf, hw]
  constructor
  · unfold State.nextTick Null.Device.nextTick
    rw [List.filter_eq_nil_iff.mpr (fun l hl => by simp [looks st l rfl (hd l hl)]), hw]
    simp
  · intro d
    dsimp only [State.step]
    unfold State.advance
    dsimp only
    rw [hdem]
    refine ⟨?_, rfl, ?_⟩
    · dsimp only [List.foldl_nil]
      rw [List.nil_append, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro l hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      have := looks ({ st with
        silent := st.silent.advance st.wantsTime d
        lines := st.lines.map fun l => { l with wait := l.wait - d } } : State lim)
        { x with wait := x.wait - d } rfl (hd x hx)
      simp [this]
    · show st.silent.advance st.wantsTime d = st.silent
      rw [hw]
      unfold Null.Device.advance
      simp

/-! ## What is written (M-8) -/

private theorem written_append (k : StreamKey) (as bs : List Command) :
    written k (as ++ bs) = written k as ++ written k bs := List.flatMap_append

private theorem written_dry (k : StreamKey) (cs : List Command) (h : ∀ c ∈ cs, Dry c) :
    written k cs = [] := by
  unfold written
  rw [List.flatMap_eq_nil_iff]
  intro c hc
  cases c with
  | write k' b => exact absurd rfl (h _ hc k' b)
  | _ => rfl

/-- The session of the machine is what the inputs `given` lead to, their requests are `asked`,
and `w`, the bytes written for each key, are the first that this session handed out, or all of
them for a stream with a line. -/
private def Good (output : Option DeviceFormat) (asked : List Request) (st : State lim)
    (w : StreamKey → List UInt8) : Prop :=
  ∃ given : List Audio.Input,
    let t := Session.History.run { session := .empty lim output } given
    t.session = st.session ∧ given.filterMap Audio.Input.request? = asked ∧
      ∀ k, w k <+: t.sent k ∧
        ((st.find k).isSome = true → k < st.session.nextKey ∧ w k = t.sent k)

/-- The bytes a step hands out for a key. -/
private def out (s : Session lim) (i : Audio.Input) (k : StreamKey) : List UInt8 :=
  if i.key? = some k then bytesOf (s.step i).pcm else []

/-- One input of the session: for each key its bytes are written, or there are none, or the
stream has no line any more. A new line is for a new key. -/
private theorem Good.input {output : Option DeviceFormat} {asked : List Request}
    {st st' : State lim} {w w' : StreamKey → List UInt8} (g : Good output asked st w)
    (i : Audio.Input) (hs : st'.session = (st.session.step i).session)
    (hw : ∀ k, (w' k = w k ∧ (out st.session i k = [] ∨ st'.find k = none)) ∨
      ((st.find k).isSome = true ∧ w' k = w k ++ out st.session i k))
    (hf : ∀ k, (st'.find k).isSome = true → (st.find k).isSome = true ∨
      (k = st.session.nextKey ∧ k < st'.session.nextKey)) :
    Good output (asked ++ i.request?.toList) st' w' := by
  obtain ⟨given, h1, h2, h3⟩ := g
  refine ⟨given ++ [i], ?_⟩
  have e : Session.History.run { session := .empty lim output } (given ++ [i]) =
      (Session.History.run { session := .empty lim output } given).step i := by
    simp [Session.History.run, List.foldl_append]
  have tr := Session.History.traced (lim := lim) output given
  dsimp only
  rw [e]
  generalize Session.History.run { session := .empty lim output } given = t at h1 h3 tr
  have hsent : ∀ k, (t.step i).sent k = t.sent k ++ out st.session i k := by
    intro k; rw [← h1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, ← h1]; rfl
  · rw [List.filterMap_append, h2]
    cases i <;> rfl
  · intro k
    obtain ⟨a1, a2⟩ := h3 k
    rw [hsent]
    refine ⟨?_, ?_⟩
    · rcases hw k with ⟨b, _⟩ | ⟨b1, b2⟩
      · rw [b]; exact a1.trans (List.prefix_append _ _)
      · rw [b2, (a2 b1).2]; exact List.prefix_rfl
    · intro hk
      have he : w k = t.sent k := by
        rcases hf k hk with h | ⟨h, _⟩
        · exact (a2 h).2
        · have h0 := (tr.fresh k (by rw [h1, h]; exact Nat.le_refl _)).2
          rw [h0] at a1 ⊢
          exact List.prefix_nil.mp a1
      refine ⟨?_, ?_⟩
      · rcases hf k hk with h | ⟨_, h⟩
        · rw [hs]
          exact Nat.lt_of_lt_of_le (a2 h).1 (st.session.step_nextKey i)
        · exact h
      · rcases hw k with ⟨b1, b2⟩ | ⟨_, b⟩
        · rcases b2 with b2 | b2
          · rw [b1, b2, he, List.append_nil]
          · rw [b2] at hk; cases hk
        · rw [b, he]

/-- Losing lines changes nothing. -/
private theorem Good.lines {output : Option DeviceFormat} {asked : List Request}
    {st st' : State lim} {w : StreamKey → List UInt8} (g : Good output asked st w)
    (hs : st'.session = st.session)
    (hf : ∀ k, (st'.find k).isSome = true → (st.find k).isSome = true) :
    Good output asked st' w := by
  obtain ⟨given, h1, h2, h3⟩ := g
  exact ⟨given, h1.trans hs.symm, h2, fun k => ⟨(h3 k).1, fun h => hs ▸ (h3 k).2 (hf k h)⟩⟩

private theorem Good.plain {output : Option DeviceFormat} {asked : List Request}
    {st : State lim} {w : StreamKey → List UInt8} (g : Good output asked st w) {ev : Event}
    (hp : Plain ev) :
    Good output asked { st with session := (st.session.event ev).session } w := by
  have := g.input (st' := { st with session := (st.session.event ev).session }) (w' := w)
    (.device ev) rfl (fun k => .inl ⟨rfl, .inl (by
      unfold out
      split
      · show bytesOf (st.session.event ev).pcm = []
        rw [plain_pcm _ hp]; rfl
      · rfl)⟩) (fun k h => .inl h)
  simpa [Audio.Input.request?] using this

private theorem Good.gone {output : Option DeviceFormat} {asked : List Request}
    {st : State lim} {w : StreamKey → List UInt8} (g : Good output asked st w) {ev : Event}
    (hp : Plain ev) : Good output asked (st.gone ev) w := by
  have h1 := g.plain hp
  have h2 := plain_answers (st.session.event ev).actions
  unfold State.gone
  dsimp only
  generalize (st.session.event ev).actions.filterMap Null.Device.answer = evs at h2
  generalize (st.session.event ev).session = s at h1
  have h3 : Good output asked { st with
      session := evs.foldl (fun s e => (s.event e).session) s } w := by
    induction evs generalizing s with
    | nil => exact h1
    | cons ev evs ih =>
      exact ih (fun e he => h2 e (List.mem_cons_of_mem _ he)) _
        (h1.plain (h2 ev List.mem_cons_self))
  exact h3.lines rfl (fun _ h => h)

private theorem isSome_update (st : State lim) (k' k : StreamKey) (f : Line → Line)
    (hc : ∀ l, l.key = k' → (f l).key = k') :
    ((st.update k' f).find k).isSome = (st.find k).isSome := by
  rw [find_update st k' k f hc]; split <;> simp

private theorem isSome_set {st : State lim} {l l' : Line} {k : StreamKey} (hk : l'.key = l.key)
    (h : ((st.update l.key fun _ => l').find k).isSome = true) : (st.find k).isSome = true := by
  rwa [isSome_update st l.key k _ fun _ _ => hk] at h

private theorem isSome_drop {st : State lim} {k' k : StreamKey}
    (h : ((st.drop k').find k).isSome = true) : (st.find k).isSome = true := by
  rw [find_drop] at h; split at h
  · cases h
  · exact h

private theorem Good.act {output : Option DeviceFormat} {asked : List Request}
    {x : State lim × List Command} {w : StreamKey → List UInt8} (g : Good output asked x.1 w)
    (a : Action) : Good output asked (State.act x a).1 w := by
  have upd : ∀ (k' : StreamKey) (f : Line → Line), (∀ l, (f l).key = l.key) →
      Good output asked (x.1.update k' f) w := fun k' f hf =>
    g.lines rfl fun k h => by rwa [isSome_update _ _ _ _ fun l h => (hf l).trans h] at h
  unfold State.act
  split
  · exact upd _ _ fun _ => rfl
  · exact upd _ _ fun _ => rfl
  · exact upd _ _ fun _ => rfl
  · exact upd _ _ fun _ => rfl
  · exact (g.lines (st' := x.1.drop _) rfl fun _ => isSome_drop).gone trivial
  · exact (g.lines (st' := { x.1 with silent := _ }) rfl fun _ h => h).gone trivial
  · exact (g.lines (st' := { x.1 with silent := _ }) rfl fun _ h => h).gone trivial
  · exact g

private theorem Good.acts {output : Option DeviceFormat} {asked : List Request}
    {st : State lim} {w : StreamKey → List UInt8} (g : Good output asked st w)
    (cs : List Command) (as : List Action) : Good output asked (st.acts cs as).1 w := by
  unfold State.acts
  suffices ∀ x : State lim × List Command, Good output asked x.1 w →
      Good output asked (as.foldl State.act x).1 w from this (st, cs) g
  induction as with
  | nil => exact fun _ h => h
  | cons a as ih => exact fun x h => ih _ (h.act a)

private theorem Good.ended {output : Option DeviceFormat} {asked : List Request}
    {st : State lim} {w : StreamKey → List UInt8} (g : Good output asked st w)
    (k : StreamKey) {ev : Event} (hp : Plain ev) :
    Good output asked ((st.drop k).gone ev) w :=
  (g.lines (st' := st.drop k) rfl fun _ => isSome_drop).gone hp

private theorem Good.request {output : Option DeviceFormat} {asked : List Request}
    {st : State lim} {w : StreamKey → List UInt8} (g : Good output asked st w) (q : Request) :
    Good output (asked ++ [q]) (st.request q).state w := by
  have hout : ∀ k, out st.session (.request q) k = [] := fun k => by simp [out, Input.key?]
  have base : Good output (asked ++ [q])
      { st with session := (st.session.handle q).session } w :=
    g.input (.request q) rfl (fun k => .inl ⟨rfl, .inl (hout k)⟩) (fun _ h => .inl h)
  unfold State.request
  dsimp only
  split
  · split
    · rename_i k' _ spec latency _ rest _ hk
      refine Good.acts (st := State.add _ _) ?_ _ _
      refine g.input (.request q) rfl (fun k => .inl ⟨rfl, .inl (hout k)⟩) ?_
      intro k h
      rw [find_add] at h
      cases hs : st.find k with
      | some l => exact .inl rfl
      | none =>
        have hs' : ({ st with session := (st.session.handle q).session } : State lim).find k =
          none := hs
        rw [hs'] at h
        by_cases e : k' = k
        · subst e; exact .inr hk
        · simp [e] at h
    · exact base.acts _ _
  · exact base.acts _ _

private theorem Good.feed {output : Option DeviceFormat} {asked : List Request}
    {st : State lim} {cs : List Command} (g : Good output asked st (written · cs)) {l : Line}
    (hl : st.find l.key = some l) (r : Report) :
    Good output asked (st.feed l r).state (written · (cs ++ (st.feed l r).commands)) := by
  have closed : ∀ k, written k (cs ++ [.close l.key]) = written k cs := by
    intro k; rw [written_append]; exact List.append_nil _
  unfold State.feed
  dsimp only
  generalize hs : (if l.underruns < r.underruns then
    (st.session.event (.underflow l.key)).session else st.session) = s
  have h1 : Good output asked { st with session := s } (written · cs) := by
    rw [← hs]
    split
    · exact g.plain (ev := .underflow l.key) trivial
    · exact g
  generalize hev : Event.take l.key (r.room * l.spec.frameBytes) = ev
  have hkey : ev.key? = some l.key := by rw [← hev]; rfl
  have hout : ∀ k, out s (.device ev) k =
      if k = l.key then bytesOf (s.event ev).pcm else [] := by
    intro k
    unfold out
    show (if ev.key? = some k then _ else _) = _
    rw [hkey]
    by_cases e : k = l.key
    · subst e; simp only [↓reduceIte]; rfl
    · have e' : ¬ some l.key = some k := fun h => e (Option.some.inj h).symm
      simp only [e, e', ↓reduceIte]
  -- The stream fails: what it was given is not written.
  have failed : ∀ reason, Good output asked
      ((({ st with session := (s.event ev).session } : State lim).drop l.key).gone
        (.failed l.key reason)) (written · (cs ++ [.close l.key])) := by
    intro reason
    have h2 := h1.input (st' := ({ st with session := (s.event ev).session } : State lim).drop
        l.key) (w' := (written · cs)) (.device ev) rfl (fun k => .inl ⟨rfl, by
        rw [hout]
        by_cases e : k = l.key
        · subst e; exact .inr (by rw [find_drop]; simp)
        · exact .inl (by simp only [e, ↓reduceIte])⟩) (fun _ h => .inl (isSome_drop h))
    simp only [Audio.Input.request?, Option.toList_none, List.append_nil] at h2
    simp only [closed]
    exact h2.gone trivial
  split
  · exact failed _
  · rename_i p hp
    split
    · dsimp only
      rw [(acts_mild _ (by rw [← hev]; exact mild_event s (.inr (.inl ⟨_, _, rfl⟩))) _ _).1]
      refine Good.acts ?_ _ _
      have hb : ∀ k, written k (if p.frames = 0 then [] else [.write l.key p.bytes]) =
          out s (.device ev) k := by
        intro k
        rw [hout, hp]
        have hz : p.frames = 0 → p.bytes.data.toList = [] := by
          intro h0
          have h2 : p.bytes.size = 0 := by
            have h3 : p.bytes.size % p.spec.frameBytes = 0 := p.whole
            have h4 : p.bytes.size / p.spec.frameBytes = 0 := h0
            have := Nat.div_add_mod p.bytes.size p.spec.frameBytes
            rw [h3, h4] at this
            simpa using this.symm
          exact List.length_eq_zero_iff.mp (by simpa using h2)
        by_cases h0 : p.frames = 0
        · simp only [h0, ↓reduceIte, bytesOf, hz h0]; split <;> rfl
        · simp only [h0, ↓reduceIte, bytesOf, written, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, eq_comm]
      have h2 := h1.input
        (st' := ({ st with session := (s.event ev).session } : State lim).update l.key
          fun _ => l.fill r p.frames ((s.event ev).session.waiting.contains l.key))
        (w' := (written · (cs ++ if p.frames = 0 then [] else [.write l.key p.bytes])))
        (.device ev) rfl (fun k => by
          dsimp only
          rw [written_append, hb]
          by_cases e : k = l.key
          · subst e
            exact .inr ⟨by show (st.find l.key).isSome = true; rw [hl]; rfl, rfl⟩
          · have : out s (.device ev) k = [] := by rw [hout]; simp only [e, ↓reduceIte]
            exact .inl ⟨by rw [this, List.append_nil], .inl this⟩)
        (fun k h => .inl (isSome_set (st := { st with session := (s.event ev).session })
          (l' := l.fill r _ _) rfl h))
      simpa only [Audio.Input.request?, Option.toList_none, List.append_nil] using h2
    · exact failed _

private theorem Good.demand {output : Option DeviceFormat} {asked : List Request}
    {x : State lim × List Command} {w : StreamKey → List UInt8} (g : Good output asked x.1 w)
    (ev : Event) : Good output asked (State.demand x ev).1 w := by
  unfold State.demand
  split
  · rename_i k' n
    split
    · rename_i hn
      refine Good.acts ?_ _ _
      have := g.input
        (st' := { x.1 with session := (x.1.session.event (.demand k' n)).session }) (w' := w)
        (.device (.demand k' n)) rfl (fun k => .inl ⟨rfl, by
          by_cases e : k' = k
          · subst e; exact .inr (Option.isNone_iff_eq_none.mp hn)
          · exact .inl (by
              have e' : ¬ some k' = some k := fun h => e (Option.some.inj h)
              simp [out, Audio.Input.key?, Event.key?, e])⟩) (fun _ h => .inl h)
      simpa only [Audio.Input.request?, Option.toList_none, List.append_nil] using this
    · exact g
  · exact g

private theorem Good.step {output : Option DeviceFormat} {asked : List Request}
    {st : State lim} {cs : List Command} (g : Good output asked st (written · cs))
    (i : Audio.Mac.Input) :
    Good output (asked ++ (Audio.Mac.Input.request? i).toList) (st.step i).state
      (written · (cs ++ (st.step i).commands)) := by
  have dry : (∀ c ∈ (st.step i).commands, Dry c) →
      (fun k => written k (cs ++ (st.step i).commands)) = (written · cs) := by
    intro h; funext k; rw [written_append, written_dry k _ h, List.append_nil]
  have close : ∀ k, ∀ c ∈ [Command.close k], Dry c := by
    intro k c hc; rw [List.mem_singleton.mp hc]; intro _ _; nofun
  have one : ∀ k, (st.step i).commands = [] ∨ (st.step i).commands = [.close k] →
      ∀ c ∈ (st.step i).commands, Dry c := by
    rintro k (h | h) <;> rw [h]
    · nofun
    · exact close k
  cases i with
  | request q => rw [dry (request_dry st q)]; exact g.request q
  | opened k e =>
    rw [dry (one k (.inl (opened_commands st k e)))]
    simp only [Audio.Mac.Input.request?, Option.toList_none, List.append_nil]
    dsimp only [State.step]
    unfold State.opened
    split
    · exact g
    · exact g.ended k trivial
    · exact (g.plain (ev := .started k) trivial).acts _ _
  | wrote k n =>
    rw [dry (one k (wrote_commands st k n))]
    simp only [Audio.Mac.Input.request?, Option.toList_none, List.append_nil]
    dsimp only [State.step]
    unfold State.wrote
    split
    · exact g
    · split
      · exact g
      · exact g.ended k trivial
  | failed k r =>
    rw [dry (one k (failed_commands st k r))]
    simp only [Audio.Mac.Input.request?, Option.toList_none, List.append_nil]
    dsimp only [State.step]
    unfold State.failed
    split
    · exact g
    · exact g.ended k trivial
  | advance d =>
    rw [dry fun c hc => by
      obtain ⟨k, rfl⟩ := advance_commands st d c hc
      intro _ _; nofun]
    simp only [Audio.Mac.Input.request?, Option.toList_none, List.append_nil]
    dsimp only [State.step]
    unfold State.advance
    dsimp only
    generalize st.silent.demands _ _ _ = evs
    have h0 := g.lines (st' := { st with
        silent := st.silent.advance st.wantsTime d
        lines := st.lines.map fun l => { l with wait := l.wait - d } }) rfl
      (fun k h => by rw [find_wait] at h; simpa using h)
    suffices ∀ x : State lim × List Command, Good output asked x.1 (written · cs) →
        Good output asked (evs.foldl State.demand x).1 (written · cs) from this (_, []) h0
    induction evs with
    | nil => exact fun _ h => h
    | cons ev evs ih => exact fun x h => ih _ (h.demand ev)
  | status k b =>
    simp only [Audio.Mac.Input.request?, Option.toList_none, List.append_nil]
    have ended : ∀ ev, Plain ev →
        Good output asked ((st.drop k).gone ev) (written · (cs ++ [.close k])) := by
      intro ev hp
      have : (fun j => written j (cs ++ [Command.close k])) = (written · cs) := by
        funext j; rw [written_append, written_dry j _ (close k), List.append_nil]
      rw [this]; exact g.ended k hp
    dsimp only [State.step]
    unfold State.status
    split
    · simpa using g
    · rename_i l hl
      have hk := find_key hl
      subst hk
      split
      · exact ended _ trivial
      · split
        · split
          · unfold State.drainOn
            split
            · exact ended _ trivial
            · simp only [List.append_nil]
              exact g.lines rfl fun k h => isSome_set (l' := l.draw _) rfl h
          · exact g.feed hl _
        · exact ended _ trivial

/-- The invariant is `Good`: `feed` writes what one take gives, a failure takes the line away,
and only lines are fed; the freshness of the keys is `Session.History.Traced`. -/
theorem audio_mac_writes_what_the_session_sent :
    LeanGtk.Spec.audio_mac_writes_what_the_session_sent := by
  intro lim output inputs h
  have h0 : Good output [] ({ state := .start lim output } : Audio.Mac.History lim).state
      (written · []) := by
    refine ⟨[], rfl, rfl, fun k => ⟨List.prefix_rfl, fun h => ?_⟩⟩
    cases h
  have key : ∀ (is : List Audio.Mac.Input) (asked : List Request) (h : Audio.Mac.History lim),
      Good output asked h.state (written · h.commands) →
      Good output (asked ++ is.filterMap Audio.Mac.Input.request?) (h.run is).state
        (written · (h.run is).commands) := by
    intro is
    induction is with
    | nil => intro asked h g; simpa [Audio.Mac.History.run] using g
    | cons i is ih =>
      intro asked h g
      have := ih _ (h.step i) (g.step i)
      rw [List.append_assoc] at this
      have e : (i :: is).filterMap Audio.Mac.Input.request? =
          (Audio.Mac.Input.request? i).toList ++ is.filterMap Audio.Mac.Input.request? := by
        rw [List.filterMap_cons]; cases Audio.Mac.Input.request? i <;> rfl
      rw [e]; exact this
  obtain ⟨given, h1, h2, h3⟩ := key inputs [] _ h0
  exact ⟨given, h1, by simpa using h2, fun k => ⟨(h3 k).1, fun hk => ((h3 k).2 hk).2⟩⟩

end LeanGtk.Proofs

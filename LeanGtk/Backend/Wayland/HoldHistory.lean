import LeanGtk.Backend.Wayland.History

/-! # Keys around a question, in every run of the Wayland backend (Plan.md §4.10 B-6, B-7, §4.11 C-1, C-5)

`Authentication.Hold` says which keys the program may get. Here every call of the backend uses it: what the
runtime reports as handled, and what ends the time in which keys are kept away. -/

namespace LeanGtk.Wayland.Backend.History
open LeanGtk.Backend
open Authentication (Hold)

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {cfg : Config μ lim}
  {s t : State σ μ ε ρ lim} {out : Output μ ε} {startTime : Instant} {calls : List (Call μ ρ)}

/-- This call says how the effect ended. -/
def Call.Ends (id : EffectId) (op : Call μ ρ) : Prop :=
  op = .step (.acknowledge id) ∨ ∃ r, op = .step (.effectDone id r)

/-- Every call hands over keys as `Hold` says. -/
theorem Call.handed {op : Call μ ρ} (ok : op.invoke s = .ok (t,out)) :
    Handed (op.rested s) s.Heard op.Ends t out := by
  cases op with
  | step input =>
    exact (step_handed ok).mono (fun _ => id) fun _ h =>
      h.imp (congrArg Call.step) fun ⟨r,h⟩ => ⟨r,congrArg Call.step h⟩
  | keymap bytes => exact (keymap_handed ok).mono (fun _ => id) fun _ => False.elim
  | served => exact (served_handed ok).mono (fun _ => id) fun _ => False.elim
  | pasted result => exact (pasted_handed ok).mono (fun _ => id) fun _ => False.elim
  | repeated now => exact (repeated_handed ok).mono (fun _ => False.elim) fun _ => False.elim
  | denied source => exact (denied_handed ok).mono (fun _ => id) fun _ => False.elim

/-- The callbacks are those of the program in every run. -/
theorem Execution.configured (run : Execution p cfg mode startTime calls (.ok (s,out))) : Configured mode p s := by
  rcases run.record with ⟨discovery,absent,_⟩ | ⟨_,_,_,_,recorded⟩
  · rcases discovery.arrival.1 with wait | launch
    · exact wait.1.configured
    · obtain ⟨_,_,_,_,_,running,_⟩ := launch.running
      exact running.configured
  · exact recorded.ready.running.configured

/-- The keys and texts among the validated events are among those that went in. -/
private theorem validated_typed (stream : Validator.State) (raw : List RawEvent) :
    ∀ e ∈ (Validator.run lim stream raw).events, Hold.typed e.raw = true → e.raw ∈ raw := by
  have fixed (r : RawEvent) : Hold.typed (r.clamp lim) = true → r.clamp lim = r := by
    cases r with
    | window w => cases w <;> simp [RawEvent.clamp,Hold.typed]
    | _ => simp [RawEvent.clamp,Hold.typed]
  have repaired (s : Validator.State) : ∀ e ∈ Validator.repairs lim s, Hold.typed e.raw = false := by
    intro e mem
    simp only [Validator.repairs,Validator.cancelPinch,Validator.repair,List.mem_append,List.mem_map] at mem
    rcases mem with (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | last
    · rfl
    · rfl
    · split at last <;> simp at last
      subst e; rfl
  have one (s : Validator.State) (r : RawEvent) :
      ∀ e ∈ (Validator.step lim s r).events, Hold.typed e.raw = true → e.raw = r := by
    intro e mem key
    unfold Validator.step at mem
    dsimp only at mem
    split at mem
    · rcases List.mem_append.mp mem with mem | mem
      · rw [repaired s e mem] at key; cases key
      · cases List.mem_singleton.mp mem; exact fixed r key
    split at mem
    · cases List.mem_singleton.mp mem; exact fixed r key
    · cases r with
      | magnify m =>
        exfalso
        simp only [RawEvent.clamp,Validator.State.refuse] at mem
        split at mem
        · simp only [Validator.cancelPinch,List.mem_append,List.mem_map,List.mem_singleton] at mem
          rcases mem with ⟨_,_,rfl⟩ | rfl <;> cases key
        · cases mem
      | window w => cases w <;> simp [RawEvent.clamp,Validator.State.refuse] at mem
      | _ => simp [RawEvent.clamp,Validator.State.refuse] at mem
  induction raw generalizing stream with
  | nil => intro e mem; simp [Validator.run_nil] at mem
  | cons r raw ih =>
    intro e mem key
    rw [Validator.run_cons] at mem
    rcases List.mem_append.mp mem with mem | mem
    · rw [one _ _ e mem key]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ e mem key)

/-- What the validator makes up has no modifiers. -/
private theorem repairs_bare (s : Validator.State) : ∀ e ∈ Validator.repairs lim s, Hold.Bare e.raw := by
  intro e mem
  simp only [Validator.repairs,Validator.cancelPinch,Validator.repair,List.mem_append,List.mem_map] at mem
  rcases mem with (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | last
  · trivial
  · rfl
  · split at last <;> simp at last
    subst e; rfl

/-- The validator adds no modifier. -/
private theorem validated_bare {raw : List RawEvent} (all : ∀ e ∈ raw, Hold.Bare e) : ∀ (stream : Validator.State),
    ∀ e ∈ (Validator.run lim stream raw).events, Hold.Bare e.raw := by
  have fixed (r : RawEvent) (h : Hold.Bare r) : Hold.Bare (r.clamp lim) := by
    cases r with
    | window w => cases w <;> trivial
    | _ => first | exact h | trivial
  have pinched (s : Validator.State) : ∀ e ∈ Validator.cancelPinch lim s, Hold.Bare e.raw := by
    intro e mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    trivial
  have one (s : Validator.State) (r : RawEvent) (h : Hold.Bare r) :
      ∀ e ∈ (Validator.step lim s r).events, Hold.Bare e.raw := by
    intro e mem
    unfold Validator.step at mem
    dsimp only at mem
    split at mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact repairs_bare s e mem
      · cases List.mem_singleton.mp mem; exact fixed r h
    split at mem
    · cases List.mem_singleton.mp mem; exact fixed r h
    · generalize eq : r.clamp lim = c at mem
      cases c with
      | magnify m =>
        simp only [Validator.State.refuse] at mem
        split at mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact pinched s e mem
          · cases List.mem_singleton.mp mem; trivial
        · cases mem
      | _ => cases mem
  induction raw with
  | nil => intro stream e mem; simp [Validator.run_nil] at mem
  | cons r raw ih =>
    intro stream e mem
    rw [Validator.run_cons] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact one _ _ (all _ (.head _)) e mem
    · exact ih (fun e mem => all e (.tail _ mem)) _ e mem

/-- What the runtime reports as handled in a turn. The program sees a key or a text as `Hold.shown` says. -/
theorem given_typed {heard ends keys} {result : Runtime.State σ μ lim × HostOutput μ ε}
    (h : Given s heard ends keys result) (conf : Configured mode p s) :
    ∀ e ∈ result.2.events, Hold.typed e.raw = true →
      ∃ o now, e.raw = s.keys.shown o ∧ heard ⟨o,false⟩ ∧ (s.keys.event lim now o).2 = true := by
  have grouped (rt : Runtime.State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε)) :
      (group mode p rt raw cs).2.events = History.events rt raw := by
    have h := group_actions mode p rt raw cs
    exact h.2.1
  have events (rt : Runtime.State σ μ lim) (i : HostInput μ ρ) (cs : List (Cmd μ ε)) : (Runtime.stepWith mode p rt i cs).2.events = Runtime.History.inputEvents rt i := by
    have h := Runtime.History.step_actions mode p rt i cs
    exact h.2.1
  intro e mem key
  cases h with
  | launch rc =>
    exfalso
    rw [conf.1] at mem
    change e ∈ (Runtime.stepWith mode p (Runtime.History.seed rc p.init.1) (.pump : HostInput μ ρ) p.init.2).2.events at mem
    rw [events] at mem
    cases mem
  | plain rt i plain =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    cases i with
    | native raw =>
      have := validated_typed _ _ e mem key
      obtain ⟨w,eq⟩ := plain raw rfl
      rw [List.mem_singleton.mp this,eq] at key
      cases key
    | _ => cases mem
  | answer rt i id now kind _ =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    rcases kind with rfl | ⟨_,rfl⟩ <;> cases mem
  | group rt raw now all =>
    rw [conf.2.1,grouped] at mem
    unfold History.events at mem
    split at mem
    · have := cancellation_synthetic rt e (by unfold History.events; rw [ite_eq_left (by rfl)]; exact mem)
      simp only [Validator.repairs,Validator.cancelPinch,Validator.repair,List.mem_append,List.mem_map] at mem
      rcases mem with (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | last
      · cases key
      · cases key
      · split at last <;> simp at last
        subst e; cases key
    · obtain ⟨k,o,from_,eq⟩ := Hold.mem_seen (validated_typed _ _ e mem key)
      rw [eq,Hold.shown_typed,(all _ from_).1] at key; cases key
  | passes rt raw now here pass =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    have := List.mem_singleton.mp (validated_typed _ _ e mem key)
    exact ⟨raw,now,this,here,pass⟩
  | kept rt raw now _ _ =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    cases mem

/-- While keys are kept away no event that the runtime reports as handled tells a modifier. -/
theorem given_bare {heard ends keys} {result : Runtime.State σ μ lim × HostOutput μ ε}
    (h : Given s heard ends keys result) (conf : Configured mode p s)
    (kept : (∀ e, ¬ heard e) ∨ s.keys.holding = true ∧ keys.holding = true) : ∀ e ∈ result.2.events, Hold.Bare e.raw := by
  have events (rt : Runtime.State σ μ lim) (i : HostInput μ ρ) (cs : List (Cmd μ ε)) :
      (Runtime.stepWith mode p rt i cs).2.events = Runtime.History.inputEvents rt i :=
    (Runtime.History.step_actions mode p rt i cs).2.1
  have grouped (rt : Runtime.State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε)) :
      (group mode p rt raw cs).2.events = History.events rt raw := (group_actions mode p rt raw cs).2.1
  intro e mem
  cases h with
  | launch rc =>
    rw [conf.1] at mem
    change e ∈ (Runtime.stepWith mode p (Runtime.History.seed rc p.init.1) (.pump : HostInput μ ρ) p.init.2).2.events at mem
    rw [events] at mem
    cases mem
  | plain rt i plain =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    cases i with
    | native raw =>
      obtain ⟨w,rfl⟩ := plain raw rfl
      refine validated_bare (fun e here => ?_) _ e mem
      rw [List.mem_singleton.mp here]; trivial
    | _ => cases mem
  | answer rt i id now kind _ =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    rcases kind with rfl | ⟨_,rfl⟩ <;> cases mem
  | group rt raw now all =>
    rw [conf.2.1] at mem
    rw [grouped] at mem
    unfold History.events at mem
    split at mem
    · exact repairs_bare _ e mem
    · refine validated_bare ?_ _ e mem
      rcases kept with none_ | ⟨_,after⟩
      · intro e here
        obtain ⟨_,o,from_,_⟩ := Hold.mem_seen here
        exact (none_ _ (all o from_).2).elim
      · exact Hold.seen_bare after
  | passes rt raw now from_ pass =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    refine validated_bare (fun e here => ?_) _ e mem
    rw [List.mem_singleton.mp here]
    exact Hold.shown_bare (kept.resolve_left fun none_ => none_ _ from_).1 raw
  | kept rt raw now _ _ =>
    rw [conf.2.2] at mem
    dsimp only at mem
    rw [events] at mem
    cases mem

/-- The keys after a turn of the program, from those that it began with. -/
theorem given_run {heard ends keys} {result : Runtime.State σ μ lim × HostOutput μ ε}
    (h : Given s heard ends keys result) : ∃ xs, keys = s.keys.run lim xs := by
  cases h with
  | launch _ | plain _ _ _ => exact ⟨[],rfl⟩
  | answer _ _ id now _ _ => exact ⟨[.answered id now],rfl⟩
  | group _ raw now _ => exact ⟨raw.map (.event now),Hold.events_run ..⟩
  | passes _ e now _ _ | kept _ e now _ _ => exact ⟨[.event now e],rfl⟩

/-- What a turn of the program does with keys that were kept away. -/
theorem given_ends {heard ends keys} {result : Runtime.State σ μ lim × HostOutput μ ε}
    (h : Given s heard ends keys result) (before : s.keys.holding = true) (after : keys.holding = false) :
    s.keys.questions = [] ∧
      ∃ e p b, heard e ∧ e.synthetic = false ∧ e.raw = .pointer p ∧ p.action = .down b := by
  have single {e now} (here : heard ⟨e,false⟩) (after : (s.keys.event lim now e).1.holding = false) :
      s.keys.questions = [] ∧
        ∃ e p b, heard e ∧ e.synthetic = false ∧ e.raw = .pointer p ∧ p.action = .down b := by
    obtain ⟨free,⟨_,p,b,eq,down⟩ | ⟨_,_,eq,_⟩⟩ := Hold.step_ends (i := .event now e) before after
    · cases eq; exact ⟨free,_,p,b,here,rfl,rfl,down⟩
    · cases eq
  cases h with
  | launch _ | plain _ _ _ => exact absurd (before.symm.trans after) (by decide)
  | answer _ _ id now _ _ =>
    obtain ⟨_,⟨_,_,_,eq,_⟩ | ⟨_,_,eq,_⟩⟩ := Hold.step_ends (lim := lim) (i := .answered id now) before after <;> cases eq
  | group _ raw now all =>
    obtain ⟨free,e,mem,p,b,rfl,down⟩ := Hold.events_end before after
    exact ⟨free,_,p,b,(all _ mem).2,rfl,rfl,down⟩
  | passes _ e now here _ | kept _ e now here _ => exact single here after

/-- A question that waits leaves only with the end of its effect. -/
theorem given_questions {heard ends keys} {result : Runtime.State σ μ lim × HostOutput μ ε}
    (h : Given s heard ends keys result) {id : EffectId} (here : id ∈ s.keys.questions) :
    id ∈ keys.questions ∨ ends id := by
  cases h with
  | launch _ | plain _ _ _ => exact .inl here
  | answer _ _ other now _ ends =>
    by_cases same : other = id
    · subst same; exact .inr ends
    · exact .inl (Hold.step_questions (lim := lim) (i := .answered other now) here fun _ eq => by cases eq; exact same rfl)
  | group _ raw now _ =>
    have all : ∀ (raw : List RawEvent) (k : Hold), (k.events lim now raw).questions = k.questions := by
      intro raw
      induction raw with
      | nil => exact fun _ => rfl
      | cons e raw ih => exact fun k => (ih _).trans (Hold.event_questions ..)
    exact .inl (by rw [all]; exact here)
  | passes _ e now _ _ | kept _ e now _ _ => exact .inl (by rw [Hold.event_questions]; exact here)

/-- What any calls make of this state. Unlike `Execution` it names the state that it begins with. -/
inductive Reached (s : State σ μ ε ρ lim) : State σ μ ε ρ lim → Prop where
  | refl : Reached s s
  | call {t u : State σ μ ε ρ lim} {op : Call μ ρ} {out : Output μ ε} (before : Reached s t)
      (ok : op.invoke t = .ok (u,out)) : Reached s u

/-- One call continues a run of `Hold`. -/
theorem Call.keys {op : Call μ ρ} (ok : op.invoke s = .ok (t,out)) : ∃ xs, t.keys = s.keys.run lim xs := by
  have rested : ∃ ys, (op.rested s).keys = s.keys.run lim ys := by
    cases op with
    | repeated now =>
      rcases quieted_keys s now with eq | ⟨e,_,eq⟩
      · exact ⟨[.rest (s.time now)],eq⟩
      · exact ⟨[.rest (s.time now),.event (s.time now) e],(congrArg Prod.fst eq).symm⟩
    | _ => exact ⟨[],rfl⟩
  obtain ⟨ys,eq⟩ := rested
  obtain ⟨_,⟨_,same⟩ | ⟨keys,result,given,_,next⟩⟩ := Call.handed ok
  · exact ⟨ys,same.trans eq⟩
  · obtain ⟨zs,more⟩ := given_run given
    refine ⟨ys ++ zs ++ [.asked (questions (op.rested s).asks result.2.records) result.1.host.clock.now],?_⟩
    rw [next,more,eq]
    simp [Hold.run,Hold.step]

/-- The keys are those of a run of `Hold` from the beginning that `start` was given. -/
theorem Reached.keys {asks : ε → Bool} {held : Bool} (begun : Backend.start p cfg mode startTime asks held = .ok (s,out))
    (h : Reached s t) : ∃ xs, t.keys = (Hold.start held).run lim xs := by
  induction h with
  | refl => exact ⟨[],(start_keys begun).2⟩
  | call _ ok ih =>
    obtain ⟨xs,eq⟩ := ih
    obtain ⟨ys,more⟩ := Call.keys ok
    exact ⟨xs ++ ys,by rw [more,eq]; simp [Hold.run]⟩

/-- In every run the keys are those of a run of `Hold`, from one of its two beginnings. -/
theorem Execution.keys (run : Execution p cfg mode startTime calls (.ok (s,out))) :
    ∃ held xs, s.keys = (Hold.start held).run lim xs := by
  generalize heq : (Except.ok (s,out) : Result _) = result at run
  induction run generalizing s out with
  | start ok => cases heq; exact ⟨_,[],(start_keys ok).2⟩
  | @next _ previous op _ _ ok ih =>
    obtain ⟨u,o⟩ := previous
    cases heq
    obtain ⟨held,xs,eq⟩ := ih rfl
    obtain ⟨ys,more⟩ := Call.keys ok
    exact ⟨held,xs ++ ys,by rw [more,eq]; simp [Hold.run]⟩

/-- Keys that were kept away pass again only after one of these. -/
theorem Call.ends {op : Call μ ρ} (ok : op.invoke s = .ok (t,out)) (before : s.keys.holding = true)
    (after : t.keys.holding = false) : s.keys.questions = [] ∧
      ((∃ e p b, s.Heard e ∧ e.synthetic = false ∧ e.raw = .pointer p ∧ p.action = .down b) ∨
        ∃ now since, op = .repeated now ∧ s.keys.focused = true ∧ s.keys.since = some since ∧
          since + lim.promptQuiet ≤ s.time now) := by
  by_cases still : (op.rested s).keys.holding = true
  · have same : (op.rested s).keys.questions = s.keys.questions := by
      cases op with
      | repeated now => exact (quieted_same s now).1
      | _ => rfl
    obtain ⟨_,⟨_,eq⟩ | ⟨keys,_,given,_,next⟩⟩ := Call.handed ok
    · rw [eq,still] at after; cases after
    have quiet : keys.holding = false := by
      rw [next] at after
      unfold Hold.asked at after
      split at after
      · exact after
      · cases after
    obtain ⟨free,press⟩ := given_ends given still quiet
    exact ⟨same.symm.trans free,.inl press⟩
  · cases op with
    | repeated now =>
      obtain ⟨free,⟨_,_,_,eq,_⟩ | ⟨_,since,eq,focus,hit,le⟩⟩ :=
        Hold.step_ends (lim := lim) (i := .rest (s.time now)) before
          ((quieted_same s now).2.symm.trans (Bool.eq_false_iff.mpr still))
      · cases eq
      · cases eq; exact ⟨free,.inr ⟨now,since,rfl,focus,hit,le⟩⟩
    | _ => exact absurd before still

/-- While keys are kept away the repeat of a held key gives the program no turn at all, not even one with the time. -/
theorem repeated_silent {now : Instant} (ok : Backend.repeated s now = .ok (t,out))
    (busy : (s.keys.rest lim (s.time now)).holding = true) : out.outputs = #[] := by
  rcases repeated_passes ok with none_ | ⟨u,e,made,mem,pass⟩
  · exact none_
  obtain ⟨added,eq,all⟩ := session_repeat made
  have rep := all e (by rw [eq] at mem; simpa [Session.clear] using mem)
  obtain ⟨k,raw,up,_⟩ := Hold.pass_holding busy rep.typed.1 pass
  rw [rep.typed.2 k raw] at up
  cases up

/-- What a call reports as handled, and its questions. -/
theorem Call.keeps {op : Call μ ρ} (conf : Configured mode p s) (ok : op.invoke s = .ok (t,out)) :
    t.asks = s.asks ∧
    (∀ host ∈ out.outputs, ∀ e ∈ host.events, Hold.typed e.raw = true →
      ∃ o now, e.raw = s.keys.shown o ∧ (s.keys.event lim now o).2 = true) ∧
    (s.keys.holding = true → (s.keys.questions ≠ [] ∨ ∀ e, s.Heard e → Hold.pressed e.raw = false) →
      ∀ host ∈ out.outputs, ∀ e ∈ host.events, Hold.Bare e.raw) ∧
    (∀ host ∈ out.outputs, ∀ id ∈ questions s.asks host.records,
      t.keys.holding = true ∧ id ∈ t.keys.questions) ∧
    ∀ id ∈ s.keys.questions, id ∈ t.keys.questions ∨ op.Ends id := by
  have same : (op.rested s).asks = s.asks ∧ Configured mode p (op.rested s) ∧
      (op.rested s).keys.questions = s.keys.questions := by
    cases op with
    | repeated now => exact ⟨rfl,conf,(quieted_same s now).1⟩
    | _ => exact ⟨rfl,conf,rfl⟩
  obtain ⟨asks,⟨none_,eq⟩ | ⟨keys,result,given,shown,next⟩⟩ := Call.handed ok
  · refine ⟨asks.trans same.1,?_,fun _ _ => ?_,?_,fun id here => .inl (by rw [eq,same.2.2]; exact here)⟩ <;>
      (intro host mem; rw [none_] at mem; simp at mem)
  refine ⟨asks.trans same.1,?_,?_,?_,?_⟩
  · intro host mem e here key
    rw [shown,Array.mem_singleton] at mem
    subst mem
    cases op with
    | repeated now =>
      obtain ⟨_,⟨none_,_⟩ | ⟨_,other,given,only,_⟩⟩ := repeated_handed ok
      · rw [none_] at shown; simp at shown
      · have eq : result.2.events = other.2.events := by
          have := congrArg (·.toList.map HostOutput.events) (shown.symm.trans only)
          simpa [passed] using this
        obtain ⟨_,_,_,no,_⟩ := given_typed given conf e (eq ▸ here) key
        exact no.elim
    | _ =>
      obtain ⟨o,now,eq,_,pass⟩ := given_typed given same.2.1 e here key
      exact ⟨o,now,eq,pass⟩
  · intro before quiet host mem e here
    rw [shown,Array.mem_singleton] at mem
    subst mem
    have kept : keys.holding = true ∨ (op.rested s).keys.holding = false := by
      cases after : keys.holding with
      | true => exact .inl rfl
      | false =>
        refine .inr (Bool.eq_false_iff.mpr fun still => ?_)
        obtain ⟨free,v,q,b,heard,_,eq,down⟩ := given_ends given still after
        rcases quiet with open_ | none_
        · exact open_ (same.2.2.symm.trans free)
        · have := none_ v heard
          rw [eq] at this
          simp [Hold.pressed,down] at this
    cases op with
    | repeated now =>
      obtain ⟨_,⟨none_,_⟩ | ⟨_,other,given,only,_⟩⟩ := repeated_handed ok
      · rw [none_] at shown; simp at shown
      · have eq : result.2.events = other.2.events := by
          have := congrArg (·.toList.map HostOutput.events) (shown.symm.trans only)
          simpa [passed] using this
        exact given_bare given conf (.inl fun _ no => no) e (eq ▸ here)
    | _ => exact given_bare given same.2.1 (.inr ⟨before,kept.resolve_right fun off => by cases before.symm.trans off⟩) e here
  · intro host mem id here
    rw [shown,Array.mem_singleton] at mem
    subst mem
    rw [← same.1] at here
    have here : id ∈ questions (op.rested s).asks result.2.records := here
    have some_ : questions (op.rested s).asks result.2.records ≠ [] := List.ne_nil_of_mem here
    rw [next]
    refine ⟨Hold.asked_holds some_,?_⟩
    unfold Hold.asked
    rw [ite_eq_right (by simpa using some_)]
    exact List.mem_append_right _ here
  · intro id here
    rw [← same.2.2] at here
    refine (given_questions given here).imp (fun here => ?_) fun h => h
    rw [next]
    exact Hold.step_questions (lim := lim) (i := .asked _ _) here (fun _ eq => by cases eq)

/-! ## The turns that follow from what has arrived -/

/-- The state and the outputs after so many turns without new input. It stops when nothing is left to do. An error, if the window
has exited or a frame waits for its descriptor. Only for statements: the driver makes the turns one by one. -/
noncomputable def pumped (s : State σ μ ε ρ lim) : Nat → Result (State σ μ ε ρ lim × List (LeanGtk.Backend.Output μ ε))
  | 0 => .ok (s,[])
  | n+1 => match pumped s n with
    | .error why => .error why
    | .ok (t,outs) => if t.settled then .ok (t,outs) else (Backend.step t .pump).map fun x => (x.1,outs ++ [x.2])

/-- The outputs are the same, and the states but for the events that still wait. -/
theorem pumped_hidden (s : State σ μ ε ρ lim) (fs : List Event)
    (h : ∀ n a b, pumped s n = .ok a → pumped (s.withQueue fs) n = .ok b → Hidden a.1 (queue b.1)) (n : Nat) :
    (pumped s n).map (fun a => (a.1.withQueue [],a.2)) = (pumped (s.withQueue fs) n).map (fun b => (b.1.withQueue [],b.2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := h n
    unfold pumped
    revert ih h
    cases pumped s n with
    | error _ => cases pumped (s.withQueue fs) n with
      | error _ => intro ih _; cases ih; rfl
      | ok _ => intro ih; cases ih
    | ok a => cases pumped (s.withQueue fs) n with
      | error _ => intro ih; cases ih
      | ok b =>
        intro ih h
        have hidden := h a b rfl rfl
        obtain ⟨t,outs⟩ := a
        obtain ⟨u,outs'⟩ := b
        have both := Except.ok.inj ih
        have outs_ : outs = outs' := congrArg Prod.snd both
        have same := withQueue_queue (congrArg Prod.fst both)
        subst outs_
        dsimp only at hidden same ⊢
        generalize queue u = gs at hidden same
        subst same
        rw [← settled_hidden hidden]
        split
        · rfl
        · have next := pump_hidden t hidden
          unfold unqueued at next
          revert next
          cases Backend.step t .pump with
          | error _ => cases Backend.step (t.withQueue gs) .pump with
            | error _ => intro next; cases next; rfl
            | ok _ => intro next; cases next
          | ok x => cases Backend.step (t.withQueue gs) .pump with
            | error _ => intro next; cases next
            | ok y =>
              intro next
              have eq : (x.1.withQueue [],x.2) = (y.1.withQueue [],y.2) := Except.ok.inj next
              have one : x.1.withQueue [] = y.1.withQueue [] := (Prod.mk.inj eq).1
              have two : x.2 = y.2 := (Prod.mk.inj eq).2
              show Except.ok (x.1.withQueue [],outs ++ [x.2]) = Except.ok (y.1.withQueue [],outs ++ [y.2])
              rw [one,two]

end LeanGtk.Wayland.Backend.History

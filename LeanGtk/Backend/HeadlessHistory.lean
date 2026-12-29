import LeanGtk.Backend.Headless
import LeanGtk.App.SingleHistory
import LeanGtk.App.HistoryFresh

/-! # Scripted window histories (review/PLAN.md §3c)

The caller can supply virtual inputs, change clipboard contents and choose
a mode per call. Per-call fragments describe those calls independently.
Fixed-mode scripts also project directly to the corresponding initialized
runtime runs. No observation of a physical keyboard is implied.
-/

namespace LeanGtk.Headless

variable {σ μ ε ρ : Type} {lim : Limits}
  {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ}

open Runtime.History

/-- Steps after the first budget use the actual continuation and retry suffix. -/
inductive Tail (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    Runtime.State σ μ lim × HostOutput μ ε → List (Entry σ μ ε ρ lim) →
    Runtime.State σ μ lim × HostOutput μ ε → Prop where
  | stop {pair} : Tail p mode pair [] pair
  | more {s last i next out entries final}
      (pending : Runtime.continuation s last = some i)
      (step : Runtime.stepWith mode p s i last.retryCommands = (next,out))
      (rest : Tail p mode (next,out) entries final) :
      Tail p mode (s,last) (⟨s,i,last.retryCommands,next,out⟩ :: entries) final

variable {first final : Runtime.State σ μ lim × HostOutput μ ε}
  {pre entries : List (Entry σ μ ε ρ lim)}

/-- Each continuation adds one production runtime transition. -/
theorem Tail.run (h : Tail p mode first entries final)
    (prior : Run p cfg mode p.init.1 p.init.2 first.1 first.2 pre) :
    Run p cfg mode p.init.1 p.init.2 final.1 final.2 (pre ++ entries) := by
  induction h generalizing pre with
  | stop => simpa using prior
  | more pending step _ ih =>
    simpa only [List.append_assoc,List.singleton_append] using ih (prior.step (.inr pending) step)

/-- Action replay across this fragment also works when the script chose
a different mode on an earlier call. -/
theorem Tail.aligned {actions : List Activation.Trace.Action} (h : Tail p mode first entries final)
    (prior : Aligned first.1 actions) :
    Aligned final.1 (actions ++ entries.flatMap Entry.actions) := by
  induction h generalizing actions with
  | stop => simpa using prior
  | more _ step _ ih =>
    simpa only [List.flatMap_cons,Entry.actions,List.append_assoc] using ih (prior.step step)

/-- The exact transcript of these budgets, retaining every front. -/
def transcript (entries : List (Entry σ μ ε ρ lim)) :=
  entries.map fun e => observe e.result e.output

/-- Commands update the simulated clipboard in receipt order. -/
def writes (entries : List (Entry σ μ ε ρ lim)) (text : Option String) :=
  entries.foldl (fun old e => clipboardAfter old e.output.records) text

/-- Whether the end has come after these budgets: the exit code is out, or it had come before. -/
def closed (entries : List (Entry σ μ ε ρ lim)) (over : Bool) : Bool :=
  entries.foldl (fun old e => old || e.output.exit.isSome) over

/-- A successful return with everything that it keeps within the limits, or the exact exhausted prefix with a
further continuation still pending, or a budget that the limits refuse. The last two return no machine. -/
def Ended (fuel : Nat) (steps : Array (Step μ ε)) (text : Option String) (over : Bool)
    (tail : List (Entry σ μ ε ρ lim)) (final : Runtime.State σ μ lim × HostOutput μ ε)
    (result : Result (Machine σ μ ε lim)) : Prop :=
  tail.length ≤ fuel ∧
    ((Runtime.continuation (ρ := ρ) final.1 final.2 = none ∧
      result = .ok ⟨final.1,final.2.retryCommands,steps ++ (transcript tail).toArray,writes tail text,
        closed tail over⟩ ∧ (closed tail over = false → Runtime.Fits final.1 final.2.retryCommands [])) ∨
     (tail.length = fuel ∧ (Runtime.continuation (ρ := ρ) final.1 final.2).isSome = true ∧
       result = .error (exhausted lim)) ∨
     (closed tail over = false ∧
       ∃ e, Runtime.allow final.1 final.2 = .error e ∧ result = .error e))

theorem drain_history (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (first : Runtime.State σ μ lim × HostOutput μ ε) (steps : Array (Step μ ε))
    (text : Option String) (over : Bool) (fuel : Nat) :
    ∃ tail final, Tail p mode first tail final ∧
      Ended fuel steps text (over || first.2.exit.isSome) tail final
        (drain mode p fuel first steps text over) := by
  induction fuel generalizing first steps text over with
  | zero =>
    rw [drain]
    cases asked : Runtime.permit over first.1 first.2 with
    | error e =>
      obtain ⟨more,rfl,failed⟩ := Runtime.permit_error asked
      exact ⟨[],first,.stop,Nat.le_refl _,.inr (.inr ⟨by simp [closed,more],e,failed,rfl⟩)⟩
    | ok =>
      cases eq : Runtime.continuation (ρ := ρ) first.1 first.2 with
      | none =>
        refine ⟨[],first,.stop,Nat.le_refl _,.inl ⟨eq,by simp [transcript,writes,closed],fun live => ?_⟩⟩
        simp only [closed,List.foldl_nil,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at live
        exact (Runtime.permit_fits asked live.2 live.1).drained
      | some event => exact ⟨[],first,.stop,Nat.le_refl _,.inr (.inl ⟨rfl,by rw [eq]; rfl,rfl⟩)⟩
  | succ n ih =>
    rw [drain]
    cases asked : Runtime.permit over first.1 first.2 with
    | error e =>
      obtain ⟨more,rfl,failed⟩ := Runtime.permit_error asked
      exact ⟨[],first,.stop,Nat.zero_le _,.inr (.inr ⟨by simp [closed,more],e,failed,rfl⟩)⟩
    | ok =>
      cases eq : Runtime.continuation (ρ := ρ) first.1 first.2 with
      | none =>
        refine ⟨[],first,.stop,Nat.zero_le _,.inl ⟨eq,by simp [transcript,writes,closed],fun live => ?_⟩⟩
        simp only [closed,List.foldl_nil,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at live
        exact (Runtime.permit_fits asked live.2 live.1).drained
      | some event =>
        let next := Runtime.stepWith mode p first.1 event first.2.retryCommands
        obtain ⟨tail,final,h,bound,done | fail | refused⟩ := ih next (steps.push (observe next.1 next.2))
          (clipboardAfter text next.2.records) (over || first.2.exit.isSome)
        · refine ⟨⟨first.1,event,first.2.retryCommands,next.1,next.2⟩ :: tail,final,.more eq rfl h,
            Nat.succ_le_succ bound,.inl ⟨done.1,?_,done.2.2⟩⟩
          refine done.2.1.trans ?_
          simp [transcript,writes,closed,-Array.append_singleton,Array.push_eq_append,Array.append_assoc]
        · exact ⟨_ :: tail,final,.more eq rfl h,Nat.succ_le_succ bound,
            .inr (.inl ⟨congrArg Nat.succ fail.1,fail.2⟩)⟩
        · exact ⟨⟨first.1,event,first.2.retryCommands,next.1,next.2⟩ :: tail,final,.more eq rfl h,
            Nat.succ_le_succ bound,.inr (.inr refused)⟩

/-- An actual returned machine with a transcript ending at this call.
The caller may replace virtual clipboard contents before the next call. -/
def Ready (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε lim) (entries : List (Entry σ μ ε ρ lim)) : Prop :=
  ∃ last pre visible, Run p cfg mode p.init.1 p.init.2 m.state last entries ∧
    Runtime.continuation (ρ := ρ) m.state last = none ∧ m.pending = last.retryCommands ∧
    entries = pre ++ visible ∧ m.steps.toList = transcript visible

/-- This per-call result includes exhaustion and permits a fresh choice of
mode. Aligned.step followed by Tail.aligned extends the incoming history. -/
theorem send_fragment (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε lim) (i : HostInput μ ρ) :
    let next := Runtime.stepWith mode p m.state i m.pending
    ∃ tail final, Tail p mode next tail final ∧
      Ended lim.eventQueue #[observe next.1 next.2] (clipboardAfter m.clipboard next.2.records)
        (m.ended || i.lost || next.2.exit.isSome) tail final (send p m i mode) := by
  rw [send_eq]
  exact drain_history ..

/-- Scripts may switch mode between calls without invalidating ledger replay. -/
theorem send_aligned {m next : Machine σ μ ε lim} {actions : List Activation.Trace.Action}
    {i : HostInput μ ρ} (prior : Aligned m.state actions) (ok : send p m i mode = .ok next) :
    ∃ tail last, Aligned next.state (actions ++
      stepActions m.state i (Runtime.stepWith mode p m.state i m.pending).2.published ++
      tail.flatMap (Entry.actions (σ := σ) (ε := ε) (ρ := ρ) (lim := lim))) ∧
      Tail p mode (Runtime.stepWith mode p m.state i m.pending) tail
        (next.state,last) ∧ Runtime.continuation (ρ := ρ) next.state last = none := by
  obtain ⟨tail,final,h,_,⟨idle,done,_⟩ | ⟨_,_,bad⟩ | ⟨_,_,_,bad⟩⟩ := send_fragment p mode m i
  · rw [ok] at done
    cases done
    exact ⟨tail,final.2,h.aligned (prior.step (cs := m.pending) rfl),h,idle⟩
  all_goals
    rw [ok] at bad
    contradiction

private theorem round_ok {head : Entry σ μ ε ρ lim} {m : Machine σ μ ε lim}
    {text : Option String} {over : Bool} (initial : Run p cfg mode p.init.1 p.init.2 head.result head.output
      (pre ++ [head])) (ok : roundFrom mode p (head.result,head.output) text over = .ok m) :
    ∃ batch, Ready p cfg mode m (pre ++ batch) ∧ m.steps.toList = transcript batch ∧
      m.clipboard = writes batch text := by
  obtain ⟨tail,final,h,_,⟨idle,done,_⟩ | ⟨_,_,bad⟩ | ⟨_,_,_,bad⟩⟩ := drain_history p mode
    (head.result,head.output) #[observe head.result head.output]
    (clipboardAfter text head.output.records) over lim.eventQueue
  · unfold roundFrom at ok
    rw [ok] at done
    cases done
    have run := h.run initial
    rw [List.append_assoc,List.singleton_append] at run
    have steps : (#[observe head.result head.output] ++ (transcript tail).toArray).toList =
        transcript (head :: tail) := by simp [transcript]
    exact ⟨head :: tail,⟨final.2,pre,_,run,idle,rfl,rfl,steps⟩,steps,rfl⟩
  all_goals
    unfold roundFrom at ok
    rw [ok] at bad
    contradiction

/-- A machine that a round returns keeps no more than the limits allow, until the end. -/
theorem round_fits {text : Option String} {over : Bool} {m : Machine σ μ ε lim}
    (ok : roundFrom mode p first text over = .ok m) (live : m.ended = false) :
    Runtime.Fits m.state m.pending [] := by
  unfold roundFrom at ok
  obtain ⟨tail,final,_,_,⟨_,done,fits⟩ | ⟨_,_,bad⟩ | ⟨_,_,_,bad⟩⟩ := drain_history p mode first
    #[observe first.1 first.2] (clipboardAfter text first.2.records) over lim.eventQueue
  · rw [ok] at done
    cases done
    exact fits live
  all_goals
    rw [ok] at bad
    contradiction

/-- Single-window initialization uses the program's real model and commands. -/
theorem headless_history {m : Machine σ μ ε lim} (ok : start p cfg mode = .ok m) :
    ∃ entries, Ready p cfg mode m entries ∧ m.steps.toList = transcript entries ∧
      m.clipboard = writes entries none := by
  rw [start_eq] at ok
  let first := Runtime.startWith mode p cfg
  exact round_ok (pre := []) (head := ⟨seed cfg p.init.1,.pump,p.init.2,first.1,first.2⟩)
    (Run.startWith p cfg mode rfl) ok

/-- The next external input follows the previous fully settled call. -/
theorem send_history {m next : Machine σ μ ε lim} {i : HostInput μ ρ}
    (ready : Ready p cfg mode m entries) (ok : send p m i mode = .ok next) :
    ∃ batch, Ready p cfg mode next (entries ++ batch) ∧ next.steps.toList = transcript batch ∧
      next.clipboard = writes batch m.clipboard := by
  obtain ⟨last,_,_,prior,idle,retry,_⟩ := ready
  rw [send_eq] at ok
  let first := Runtime.stepWith mode p m.state i m.pending
  exact round_ok (head := ⟨m.state,i,m.pending,first.1,first.2⟩) (by
    unfold first
    rw [retry]
    exact prior.step (.inl idle) rfl) ok


/-- Why a round fails. Exhaustion follows exactly the permitted continuations and leaves a
real pending continuation. The other reason is a budget that the limits refuse. Applies to both start_eq
and send_eq. -/
theorem exhausted_history {text : Option String} {over : Bool} {err : Error}
    (failed : roundFrom mode p first text over = .error err) :
    ∃ tail final, Tail p mode first tail final ∧
      (err = exhausted lim ∧ tail.length = lim.eventQueue ∧
          (Runtime.continuation (ρ := ρ) final.1 final.2).isSome = true ∨
        tail.length ≤ lim.eventQueue ∧ Runtime.allow final.1 final.2 = .error err) := by
  unfold roundFrom at failed
  obtain ⟨tail,final,h,size,⟨_,done,_⟩ | ⟨count,pending,bad⟩ | ⟨_,e,refused,bad⟩⟩ :=
    drain_history p mode first #[observe first.1 first.2]
      (clipboardAfter text first.2.records) over lim.eventQueue
  · rw [failed] at done
    contradiction
  · rw [failed] at bad
    exact ⟨tail,final,h,.inl ⟨Except.error.inj bad,count,pending⟩⟩
  · rw [failed] at bad
    cases bad
    exact ⟨tail,final,h,.inr ⟨size,refused⟩⟩

/-- An absent paste leaves the script unchanged. A present paste appends
the steps generated by precisely the ticket and virtual text in paste?. -/
theorem answer_history {m next : Machine σ μ ε lim} (ready : Ready p cfg mode m entries)
    (ok : answer p m mode = .ok next) :
    ∃ batch, Ready p cfg mode next (entries ++ batch) ∧
      next.steps.toList = m.steps.toList ++ transcript batch ∧
      next.clipboard = writes batch m.clipboard := by
  simp only [answer,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i input _
    split at ok <;> try contradiction
    rename_i returned sent
    cases ok
    obtain ⟨batch,⟨last,_,_,run,idle,retry,_⟩,steps,clip⟩ := send_history ready sent
    obtain ⟨_,pre,visible,_,_,_,order,initial⟩ := ready
    have samples : (m.steps ++ returned.steps).toList = m.steps.toList ++ transcript batch := by
      simp [steps]
    refine ⟨batch,⟨last,pre,visible ++ batch,run,idle,retry,by rw [order,List.append_assoc],?_⟩,
      samples,clip⟩
    simpa [transcript,initial] using samples
  · cases ok
    exact ⟨[],by simpa using ready,by simp [transcript],rfl⟩

/-- A screen transition has the same history as its actual subscription input. -/
theorem fullScreen_history {m next : Machine σ μ ε lim} {on : Bool}
    (ready : Ready p cfg mode m entries) (ok : fullScreen p m on mode = .ok next) :
    ∃ batch, Ready p cfg mode next (entries ++ batch) ∧ next.steps.toList = transcript batch ∧
      next.clipboard = writes batch m.clipboard :=
  send_history (i := m.state.fullScreenInput on) ready ok

/-- A fixed-mode script uses only the public calls. The machine is never
edited between calls. An error ends the script, since every extension takes
a successful machine from its prefix. -/
inductive Calls (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) :
    Result (Machine σ μ ε lim) → Prop where
  | start : Calls p cfg mode (Headless.start p cfg mode)
  | send {m} : Calls p cfg mode (.ok m) → (i : HostInput μ ρ) →
      Calls p cfg mode (Headless.send p m i mode)
  | answer {m} : Calls p cfg mode (.ok m) → Calls p cfg mode (Headless.answer p m mode)
  | fullScreen {m} : Calls p cfg mode (.ok m) → (on : Bool) →
      Calls p cfg mode (Headless.fullScreen p m on mode)

/-- On failure the first budget ran and exactly the continuation allowance
was spent. There is no returned machine or externally installed clipboard. -/
def Exhaustion (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (err : Error) : Prop :=
  err = exhausted lim ∧ ∃ (first : Runtime.State σ μ lim × HostOutput μ ε), ∃ pre tail final,
    Run p cfg mode p.init.1 p.init.2 first.1 first.2 pre ∧
    Tail p mode first tail final ∧ tail.length = lim.eventQueue ∧
    Run p cfg mode p.init.1 p.init.2 final.1 final.2 (pre ++ tail) ∧
    (Runtime.continuation (ρ := ρ) final.1 final.2).isSome = true

/-- On this failure the limits refused the turn of the last budget. No machine is returned, and the caller
still has the one from before. -/
def Refusal (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (err : Error) : Prop :=
  ∃ (first : Runtime.State σ μ lim × HostOutput μ ε), ∃ pre tail final,
    Run p cfg mode p.init.1 p.init.2 first.1 first.2 pre ∧
    Tail p mode first tail final ∧ tail.length ≤ lim.eventQueue ∧
    Run p cfg mode p.init.1 p.init.2 final.1 final.2 (pre ++ tail) ∧
    Runtime.allow final.1 final.2 = .error err

private theorem ran_out {text : Option String} {over : Bool} {err : Error}
    (prior : Run p cfg mode p.init.1 p.init.2 first.1 first.2 pre)
    (bad : roundFrom mode p first text over = .error err) :
    Exhaustion p cfg mode err ∨ Refusal p cfg mode err := by
  obtain ⟨tail,final,path,⟨reason,n,busy⟩ | ⟨n,refused⟩⟩ := exhausted_history bad
  · exact .inl ⟨reason,first,pre,tail,final,prior,path,n,path.run prior,busy⟩
  · exact .inr ⟨first,pre,tail,final,prior,path,n,path.run prior,refused⟩

private theorem send_error {m : Machine σ μ ε lim} {i : HostInput μ ρ} {err : Error}
    (ready : Ready p cfg mode m entries) (bad : send p m i mode = .error err) :
    Exhaustion p cfg mode err ∨ Refusal p cfg mode err := by
  obtain ⟨last,_,_,run,idle,retry,_⟩ := ready
  rw [send_eq,retry] at bad
  exact ran_out (run.step (.inl idle) rfl) bad

private theorem clip_append {m next : Machine σ μ ε lim} {batch : List (Entry σ μ ε ρ lim)}
    (prior : m.clipboard = writes entries none)
    (step : next.clipboard = writes batch m.clipboard) :
    next.clipboard = writes (entries ++ batch) none := by
  rw [step,prior]
  exact List.foldl_append.symm

/-- All settled results, including an answer that adds no steps, keep
the exact initialized history and the clipboard fold over all budgets. -/
theorem Calls.history {result : Result (Machine σ μ ε lim)} (calls : Calls p cfg mode result) :
    match (generalizing := false) result with
    | .ok m => ∃ entries, Ready p cfg mode m entries ∧ m.clipboard = writes entries none
    | .error err => Exhaustion p cfg mode err ∨ Refusal p cfg mode err := by
  induction calls with
  | start =>
    cases h : Headless.start p cfg mode with
    | ok m =>
      obtain ⟨es,ready,_,clip⟩ := headless_history h
      exact ⟨es,ready,clip⟩
    | error err =>
      rw [start_eq] at h
      exact ran_out (Run.startWith p cfg mode rfl) h
  | @send m _ i ih =>
    obtain ⟨es,ready,clip⟩ := ih
    cases h : Headless.send p m i mode with
    | ok next =>
      obtain ⟨batch,ok,_,step⟩ := send_history ready h
      exact ⟨_,ok,clip_append clip step⟩
    | error err => exact send_error ready h
  | @fullScreen m _ on ih =>
    obtain ⟨es,ready,clip⟩ := ih
    cases h : Headless.fullScreen p m on mode with
    | ok next =>
      obtain ⟨batch,ok,_,step⟩ := fullScreen_history ready h
      exact ⟨_,ok,clip_append clip step⟩
    | error err => exact send_error (i := m.state.fullScreenInput on) ready h
  | @answer m _ ih =>
    obtain ⟨es,ready,clip⟩ := ih
    cases h : Headless.answer p m mode with
    | ok next =>
      obtain ⟨batch,ok,_,step⟩ := answer_history ready h
      exact ⟨_,ok,clip_append clip step⟩
    | error err =>
      simp only [Headless.answer,bind,Except.bind,pure,Except.pure] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i _ sent
      cases h
      exact send_error ready sent

private theorem send_fits {m next : Machine σ μ ε lim} {i : HostInput μ ρ}
    (ok : send p m i mode = .ok next) (live : next.ended = false) :
    Runtime.Fits next.state next.pending [] := round_fits ((send_eq ..).symm.trans ok) live

/-- Every machine that a script gets keeps no more than the limits allow, until the end. -/
theorem Calls.fits {result : Result (Machine σ μ ε lim)} (calls : Calls p cfg mode result) :
    ∀ m, result = .ok m → m.ended = false → Runtime.Fits m.state m.pending [] := by
  induction calls with
  | start => intro m ok live; exact round_fits ((start_eq ..).symm.trans ok) live
  | send _ i _ => intro m ok live; exact send_fits ok live
  | fullScreen _ on _ => intro m ok live; exact send_fits ok live
  | answer _ ih =>
    intro m ok live
    simp only [Headless.answer,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · split at ok <;> try contradiction
      rename_i sent
      cases ok
      have fits := send_fits sent live
      exact fits
    · exact ih _ ok live

/-- Neither rejected commands nor field paste tickets count as writes. -/
def NoWrite (records : List (Commands.Receipt μ ε)) : Prop :=
  ∀ r ∈ records, ∀ token text, r.request ≠ .privileged token (.clipboardWrite text)

private theorem last_record (records : List (Commands.Receipt μ ε)) (old : Option String) :
    (clipboardAfter old records = old ∧ NoWrite records) ∨
    ∃ before r after token text, records = before ++ r :: after ∧
      r.request = .privileged token (.clipboardWrite text) ∧
      clipboardAfter old records = some text ∧ NoWrite after := by
  induction records generalizing old with
  | nil => exact .inl ⟨rfl,by simp [NoWrite]⟩
  | cons r rs ih =>
    have reduce : clipboardAfter old (r :: rs) = clipboardAfter (clipboardAfter old [r]) rs := rfl
    rw [reduce]
    rcases ih (clipboardAfter old [r]) with ⟨same,tail⟩ | ⟨pre,d,post,t,x,pos,req,res,last⟩
    · rw [same]
      by_cases hit : ∃ t x, r.request = .privileged t (.clipboardWrite x)
      · obtain ⟨t,x,req⟩ := hit
        exact .inr ⟨[],r,rs,t,x,rfl,req,by simp [clipboardAfter,req],tail⟩
      · left
        constructor
        · simp only [clipboardAfter,List.foldl_cons,List.foldl_nil]
          split
          · rename_i t x req
            exact False.elim (hit ⟨t,x,req⟩)
          · rfl
        · intro d mem t x req
          rcases List.mem_cons.mp mem with rfl | mem
          · exact hit ⟨t,x,req⟩
          · exact tail d mem t x req
    · exact .inr ⟨r :: pre,d,post,t,x,by rw [pos]; rfl,req,res,last⟩

private theorem last_budget (es : List (Entry σ μ ε ρ lim)) (old : Option String) :
    (writes es old = old ∧ ∀ e ∈ es, NoWrite e.output.records) ∨
    ∃ pre e post before r after token text, es = pre ++ e :: post ∧
      e.output.records = before ++ r :: after ∧ r.request = .privileged token (.clipboardWrite text) ∧
      writes es old = some text ∧ NoWrite after ∧ ∀ d ∈ post, NoWrite d.output.records := by
  induction es generalizing old with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons e es ih =>
    have reduce : writes (e :: es) old = writes es (clipboardAfter old e.output.records) := rfl
    rw [reduce]
    rcases ih (clipboardAfter old e.output.records) with
      ⟨same,tail⟩ | ⟨pre,d,post,l,r,h,t,x,pos,split,req,res,last⟩
    · rw [same]
      rcases last_record e.output.records old with ⟨eq,none⟩ | ⟨l,r,h,t,x,split,req,res,last⟩
      · exact .inl ⟨eq,by simp only [List.forall_mem_cons]; exact ⟨none,tail⟩⟩
      · exact .inr ⟨[],e,es,l,r,h,t,x,rfl,split,req,res,last,tail⟩
    · exact .inr ⟨e :: pre,d,post,l,r,h,t,x,by rw [pos]; rfl,split,req,res,last⟩

/-- Find the last write by occurrence, even when the same payload was
written more than once or later steps contain only refusals. -/
theorem last_write {text : String} (observed : writes entries none = some text) :
    ∃ pre e post before r after token, entries = pre ++ e :: post ∧
      e.output.records = before ++ r :: after ∧ r.request = .privileged token (.clipboardWrite text) ∧
      NoWrite after ∧ ∀ d ∈ post, NoWrite d.output.records := by
  rcases last_budget entries none with
    ⟨eq,_⟩ | ⟨pre,e,post,l,r,h,t,x,pos,split,req,res,last⟩
  · rw [eq] at observed
    contradiction
  cases Option.some.inj (res.symm.trans observed)
  exact ⟨pre,e,post,l,r,h,t,pos,split,req,last⟩

end LeanGtk.Headless

namespace LeanGtk.Headless.Multi
open Windows.History

variable {σ μ ε ρ : Type} {lim : Limits}
  {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ}
  {a b : Windows.Machine σ μ ε ρ lim} {pre entries : List (Entry σ μ ε ρ lim)}

/-- Only a busy machine can cause another resume. -/
inductive Tail (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    Windows.Machine σ μ ε ρ lim → List (Entry σ μ ε ρ lim) → Windows.Machine σ μ ε ρ lim → Prop where
  | stop {a : _} : Tail p mode a [] a
  | more {a next out rest b : _}
      (busy : a.busy = true) (step : Windows.resume p a mode = (next,out))
      (tail : Tail p mode next rest b) :
      Tail p mode a (⟨some a,.resume out,next⟩ :: rest) b

theorem Tail.run (h : Tail p mode a entries b) (prior : Run none p cfg mode false a pre) :
    Run none p cfg mode false b (pre ++ entries) := by
  induction h generalizing pre with
  | stop => simpa using prior
  | more _ step _ ih =>
    simpa only [List.append_assoc,List.singleton_append] using ih (prior.resume step)

/-- Per-call growth keeps the actual mode and does not require previous
calls to have used that mode. Each delta includes the exact ledger update. -/
inductive Deltas (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) :
    Windows.Machine σ μ ε ρ lim → List (Entry σ μ ε ρ lim) → Windows.Machine σ μ ε ρ lim → Prop where
  | empty {a : _} : Deltas p cfg mode a [] a
  | more {a b : _} {e : Entry σ μ ε ρ lim} {rest : _} (step : Growth a e.result (e.contribution none mode p cfg false))
      (tail : Deltas p cfg mode e.result rest b) : Deltas p cfg mode a (e :: rest) b

theorem Tail.growth (cfg : Runtime.Config μ lim) (h : Tail p mode a entries b)
    (born : Born a.state) : Deltas p cfg mode a entries b := by
  induction h with
  | stop => exact .empty
  | @more m _ _ _ _ _ step _ ih =>
    have g := resume_growth none mode p m born
    change Growth m (Windows.resume p m mode).1 _ at g
    rw [step] at g
    exact .more g (ih g.born)

/-- Headless retains exactly the samples corresponding to real reports. -/
def transcript (entries : List (Entry σ μ ε ρ lim)) :=
  entries.filterMap fun e => e.report?.map (observe e.result)

/-- The virtual clipboard is shared across windows in receipt order. -/
def writes (entries : List (Entry σ μ ε ρ lim)) (text : Option String) :=
  entries.foldl (fun old e => match e.report? with
    | none => old
    | some out => clipboardAfter old (out.records.toList.map (·.2))) text

/-- The output of the last budget, `out` before the first one. -/
def latest (out : Windows.Output μ ε) (entries : List (Entry σ μ ε ρ lim)) : Windows.Output μ ε :=
  entries.foldl (fun old e => e.report?.getD old) out

/-- Whether the end has come after these budgets: the exit code is out, or it had come before. -/
def closed (entries : List (Entry σ μ ε ρ lim)) (over : Bool) : Bool :=
  entries.foldl (fun old e => old || (e.report?.bind (·.exit)).isSome) over

/-- As `Headless.Ended`, for the machine of all windows. -/
def Ended (fuel : Nat) (steps : Array (Sample μ ε)) (text : Option String) (over : Bool)
    (out : Windows.Output μ ε) (tail : List (Entry σ μ ε ρ lim)) (final : Windows.Machine σ μ ε ρ lim)
    (result : Result (Round σ μ ε ρ lim)) : Prop :=
  tail.length ≤ fuel ∧
    ((final.busy = false ∧
      result = .ok ⟨final,steps ++ (transcript tail).toArray,writes tail text,closed tail over⟩ ∧
      (closed tail over = false → final.Fits)) ∨
     (tail.length = fuel ∧ final.busy = true ∧ result = .error (exhausted lim)) ∨
     (closed tail over = false ∧ ∃ e, final.allow (latest out tail) = .error e ∧ result = .error e))

theorem drain_history (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (first : Windows.Machine σ μ ε ρ lim × Windows.Output μ ε) (steps : Array (Sample μ ε))
    (text : Option String) (over : Bool) (fuel : Nat) :
    ∃ tail final, Tail p mode first.1 tail final ∧
      Ended fuel steps text (over || first.2.exit.isSome) first.2 tail final
        (drain mode p fuel first steps text over) := by
  have stop (fuel) {result : Result (Round σ μ ε ρ lim)} (busy : first.1.busy = false)
      (asked : first.1.permit over first.2 = .ok ())
      (same : result = .ok ⟨first.1,steps,text,over || first.2.exit.isSome⟩) :
      Ended (ρ := ρ) fuel steps text (over || first.2.exit.isSome) first.2 [] first.1 result := by
    refine ⟨Nat.zero_le _,.inl ⟨busy,by simpa [transcript,writes,closed] using same,fun live => ?_⟩⟩
    simp only [closed,List.foldl_nil,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at live
    exact Windows.Machine.permit_fits asked live.2 live.1
  induction fuel generalizing first steps text over with
  | zero =>
    rw [drain]
    cases asked : first.1.permit over first.2 with
    | error e =>
      obtain ⟨more,rfl,failed⟩ := Windows.Machine.permit_error asked
      exact ⟨[],first.1,.stop,Nat.le_refl _,.inr (.inr ⟨by simp [closed,more],e,failed,rfl⟩)⟩
    | ok =>
      cases busy : first.1.busy with
      | false => exact ⟨[],first.1,.stop,stop _ busy asked rfl⟩
      | true => exact ⟨[],first.1,.stop,Nat.le_refl _,.inr (.inl ⟨rfl,busy,rfl⟩)⟩
  | succ n ih =>
    rw [drain]
    cases asked : first.1.permit over first.2 with
    | error e =>
      obtain ⟨more,rfl,failed⟩ := Windows.Machine.permit_error asked
      exact ⟨[],first.1,.stop,Nat.zero_le _,.inr (.inr ⟨by simp [closed,more],e,failed,rfl⟩)⟩
    | ok =>
      cases busy : first.1.busy with
      | false => exact ⟨[],first.1,.stop,stop _ busy asked rfl⟩
      | true =>
        let next := Windows.resume p first.1 mode
        obtain ⟨tail,final,h,bound,done | fail | refused⟩ := ih next (steps.push (observe next.1 next.2))
          (clipboardAfter text (next.2.records.toList.map (·.2))) (over || first.2.exit.isSome)
          (fun _ _ busy asked same => by
            refine ⟨Nat.zero_le _,.inl ⟨busy,by simpa [transcript,writes,closed] using same,fun live => ?_⟩⟩
            simp only [closed,List.foldl_nil,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,
              Option.isNone_iff_eq_none] at live
            exact Windows.Machine.permit_fits asked live.2 (by simp [live.1]))
        · refine ⟨⟨some first.1,.resume next.2,next.1⟩ :: tail,final,.more busy rfl h,
            Nat.succ_le_succ bound,.inl ⟨done.1,?_,done.2.2⟩⟩
          refine done.2.1.trans ?_
          simp [transcript,writes,closed,Entry.report?,-Array.append_singleton,Array.push_eq_append,
            Array.append_assoc]
        · exact ⟨_ :: tail,final,.more busy rfl h,Nat.succ_le_succ bound,
            .inr (.inl ⟨congrArg Nat.succ fail.1,fail.2⟩)⟩
        · exact ⟨⟨some first.1,.resume next.2,next.1⟩ :: tail,final,.more busy rfl h,
            Nat.succ_le_succ bound,.inr (.inr refused)⟩


/-- The exact external script in order. Startup and resumes are internal. -/
def inputs (entries : List (Entry σ μ ε ρ lim)) :=
  entries.filterMap fun e => match e.stage with
    | .step i _ => some i
    | _ => none

theorem Tail.internal (h : Tail p mode a entries b) : inputs entries = [] := by
  induction h with
  | stop => rfl
  | more _ _ _ ih => exact ih

variable {r next : Round σ μ ε ρ lim} {i : Windows.Input μ ρ} {out : Windows.Output μ ε}

/-- Transcript extension of an initialized history, preserving every
external input and virtual clipboard change. -/
def Recorded (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (pre : List (Entry σ μ ε ρ lim)) (prior : Array (Sample μ ε)) (text : Option String)
    (script : List (Windows.Input μ ρ)) (r : Round σ μ ε ρ lim) : Prop :=
  ∃ batch, Run none p cfg mode false r.machine (pre ++ batch) ∧ r.machine.busy = false ∧
    inputs batch = script ∧ r.steps.toList = prior.toList ++ transcript batch ∧
    r.clipboard = writes batch text

private theorem round_ok {head : Entry σ μ ε ρ lim} {text : Option String} {over : Bool}
    (initial : Run none p cfg mode false head.result (pre ++ [head]))
    (report : head.report? = some out) (ok : roundFrom mode p (head.result,out) text over = .ok r) :
    Recorded p cfg mode pre #[] text (inputs [head]) r := by
  obtain ⟨tail,final,h,_,⟨idle,done,_⟩ | ⟨_,_,bad⟩ | ⟨_,_,_,bad⟩⟩ := drain_history p mode (head.result,out)
    #[observe head.result out] (clipboardAfter text (out.records.toList.map (·.2))) over lim.eventQueue
  · unfold roundFrom at ok
    rw [ok] at done
    cases done
    have run := h.run initial
    rw [List.append_assoc,List.singleton_append] at run
    refine ⟨head :: tail,run,idle,?_,?_,?_⟩
    · have ih := h.internal
      unfold inputs at ih ⊢
      simp only [List.filterMap_cons,ih,List.filterMap_nil]
    · simp [transcript,report]
    · simp [writes,report]
  all_goals
    unfold roundFrom at ok
    rw [ok] at bad
    contradiction

/-- A machine that a round returns keeps no more than the limits allow, until the end. -/
theorem round_fits {first : Windows.Machine σ μ ε ρ lim × Windows.Output μ ε} {text : Option String}
    {over : Bool} (ok : roundFrom mode p first text over = .ok r) (live : r.ended = false) :
    r.machine.Fits := by
  unfold roundFrom at ok
  obtain ⟨tail,final,_,_,⟨_,done,fits⟩ | ⟨_,_,bad⟩ | ⟨_,_,_,bad⟩⟩ := drain_history p mode first
    #[observe first.1 first.2] (clipboardAfter text (first.2.records.toList.map (·.2))) over lim.eventQueue
  · rw [ok] at done
    cases done
    exact fits live
  all_goals
    rw [ok] at bad
    contradiction

/-- The headless window runtime uses ordinary admission without serializing
clipboard receipts. Failed startup has no initialized machine. -/
theorem headless_history (ok : start p cfg mode = .ok r) :
    Recorded p cfg mode [] #[] none [] r := by
  rw [start_eq] at ok
  cases first : Windows.start p cfg mode with
  | error e => rw [first] at ok; contradiction
  | ok pair =>
    rw [first] at ok
    exact round_ok (head := ⟨none,.start pair.2,pair.1⟩) (.start first) rfl ok

/-- A successful send records the new input exactly once. -/
theorem send_history (prior : Run none p cfg mode false r.machine entries)
    (ok : send p r i mode = .ok next) :
    Recorded p cfg mode entries #[] r.clipboard [i] next := by
  rw [send_eq] at ok
  cases first : Windows.step p r.machine i mode with
  | error e => rw [first] at ok; contradiction
  | ok pair =>
    rw [first] at ok
    exact round_ok (head := ⟨some r.machine,.step i pair.2,pair.1⟩) (prior.step first) rfl ok

/-- A call in an arbitrary new mode records exact ledger changes from its
incoming state. This extension also exposes exhaustion and refusal. -/
theorem send_fragment (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (cfg : Runtime.Config μ lim)
    (r : Round σ μ ε ρ lim) (i : Windows.Input μ ρ) (born : Born r.machine.state) :
    (∃ err, Windows.step p r.machine i mode = .error err ∧ send p r i mode = .error err) ∨
    ∃ machine out tail final, Windows.step p r.machine i mode = .ok (machine,out) ∧
      Tail p mode machine tail final ∧
      Deltas p cfg mode r.machine (⟨some r.machine,.step i out,machine⟩ :: tail) final ∧
      Ended lim.eventQueue #[observe machine out]
        (clipboardAfter r.clipboard (out.records.toList.map (·.2)))
        (r.ended || i.lost || out.exit.isSome) out tail final (send p r i mode) := by
  rw [send_eq]
  cases first : Windows.step p r.machine i mode with
  | error err => exact .inl ⟨err,rfl,rfl⟩
  | ok pair =>
    obtain ⟨tail,final,h,done⟩ := drain_history p mode pair #[observe pair.1 pair.2]
      (clipboardAfter r.clipboard (pair.2.records.toList.map (·.2))) (r.ended || i.lost) lim.eventQueue
    have g := step_growth (profile := none) (p := p) (mode := mode) (i := i) cfg false born first
    exact .inr ⟨_,_,tail,final,rfl,h,.more g (h.growth cfg g.born),done⟩

/-- If a real first budget was produced, exhaustion can fail the
round, with a busy machine as the witness of additional pending work. So can a budget that the limits
refuse. -/
theorem exhausted_history {text : Option String} {over : Bool} {err : Error}
    (failed : roundFrom mode p (a,out) text over = .error err) :
    ∃ tail final, Tail p mode a tail final ∧
      (err = exhausted lim ∧ tail.length = lim.eventQueue ∧ final.busy = true ∨
        tail.length ≤ lim.eventQueue ∧ final.allow (latest out tail) = .error err) := by
  unfold roundFrom at failed
  obtain ⟨tail,final,h,size,⟨_,done,_⟩ | ⟨count,pending,bad⟩ | ⟨_,e,refused,bad⟩⟩ :=
    drain_history p mode (a,out) #[observe a out] (clipboardAfter text (out.records.toList.map (·.2)))
      over lim.eventQueue
  · rw [failed] at done
    contradiction
  · rw [failed] at bad
    exact ⟨tail,final,h,.inl ⟨Except.error.inj bad,count,pending⟩⟩
  · rw [failed] at bad
    cases bad
    exact ⟨tail,final,h,.inr ⟨size,refused⟩⟩


/-- A round of scripted inputs. Send observes only the incoming machine
and clipboard. Each resulting transcript appends to the previous one. -/
def follow (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (r : Round σ μ ε ρ lim) :
    List (Windows.Input μ ρ) → Result (Round σ μ ε ρ lim)
  | [] => .ok r
  | i :: rest => do
    let next ← send p r i mode
    follow mode p {next with steps := r.steps ++ next.steps} rest

theorem answer_eq (p : Program σ μ ε ρ) (r : Round σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    answer p r mode = follow mode p r r.pastes := by
  unfold answer
  dsimp only
  generalize r.pastes = script
  induction script generalizing r with
  | nil => rfl
  | cons i rest ih =>
    rw [List.forIn_cons,follow]
    simp only [bind,Except.bind,pure,Except.pure]
    cases first : send p r i mode with
    | error => rfl
    | ok next => exact ih _

/-- Fullscreen dispatch fixes the live owner and the list of messages
before sending the first one. The host starts a fresh transcript. -/
theorem fullScreen_eq {key : WindowKey} {on : Bool} {o : WindowRoster.Owner}
    {w : Windows.WindowState μ lim} (owner : r.machine.state.roster.owner? key = some o)
    (stored : r.machine.state.windows[o]? = some w) :
    fullScreen p r key on mode =
      follow mode p {r with steps := #[]} ((Route.fullScreen w.subscriptions on).map (.service o)) := by
  simp only [fullScreen,owner,stored]
  generalize Route.fullScreen w.subscriptions on = messages
  generalize ({r with steps := #[]} : Round σ μ ε ρ lim) = initial
  induction messages generalizing initial with
  | nil => rfl
  | cons msg rest ih =>
    rw [List.forIn_cons,List.map_cons,follow]
    simp only [bind,Except.bind,pure,Except.pure]
    cases sent : send p initial (.service o msg) mode with
    | error => rfl
    | ok next => exact ih _

theorem replay_eq (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (script : List (Windows.Input μ ρ)) (mode : Runtime.Mode μ) :
    replay p cfg script mode = (start p cfg mode >>= fun first => follow mode p first script) := by
  simp only [replay,bind,Except.bind,pure,Except.pure]
  cases init : start p cfg mode with
  | error => rfl
  | ok r =>
    dsimp only
    suffices aux : ∀ (round : Round σ μ ε ρ lim) steps,
        (do
          let mut current := round
          let mut history := steps
          for input in script do
            current ← send p current input mode
            history := history ++ current.steps
          return {current with steps := history}) = follow mode p {round with steps} script from
      aux r r.steps
    induction script with
    | nil => intro _ _; rfl
    | cons i rest ih =>
      intro round steps
      dsimp only
      rw [List.forIn_cons,follow]
      simp only [bind,Except.bind,pure,Except.pure]
      have same : send p {round with steps} i mode = send p round i mode := rfl
      rw [same]
      cases sent : send p round i mode with
      | error => rfl
      | ok next => exact ih _ _


theorem follow_history {script : List (Windows.Input μ ρ)}
    (prior : Run none p cfg mode false r.machine entries) (idle : r.machine.busy = false)
    (ok : follow mode p r script = .ok next) :
    Recorded p cfg mode entries r.steps r.clipboard script next := by
  induction script generalizing r entries with
  | nil =>
    cases ok
    exact ⟨[],by simpa using prior,idle,rfl,by simp [transcript],rfl⟩
  | cons i rest ih =>
    rw [follow] at ok
    cases sent : send p r i mode with
    | error e => rw [sent] at ok; contradiction
    | ok current =>
      rw [sent] at ok
      obtain ⟨one,run,busy,first,steps,written⟩ := send_history prior sent
      obtain ⟨later,final,done,more,st,clip⟩ :=
        ih (r := {current with steps := r.steps ++ current.steps}) run busy ok
      refine ⟨one ++ later,by rwa [← List.append_assoc],done,?_,?_,?_⟩
      · unfold inputs at first more ⊢
        rw [List.filterMap_append,first,more]; rfl
      · simp only [List.nil_append] at steps
        simp only [Array.toList_append,steps,List.append_assoc] at st
        simpa only [transcript,List.filterMap_append] using st
      · simp only [written] at clip
        simpa only [writes,List.foldl_append] using clip

theorem answer_history (prior : Run none p cfg mode false r.machine entries)
    (idle : r.machine.busy = false) (ok : answer p r mode = .ok next) :
    Recorded p cfg mode entries r.steps r.clipboard r.pastes next :=
  follow_history prior idle ((answer_eq ..).symm.trans ok)

theorem fullScreen_history {key : WindowKey} {on : Bool}
    (prior : Run none p cfg mode false r.machine entries)
    (idle : r.machine.busy = false) (ok : fullScreen p r key on mode = .ok next) :
    ∃ o w, r.machine.state.roster.owner? key = some o ∧ r.machine.state.windows[o]? = some w ∧
      Recorded p cfg mode entries #[] r.clipboard
        ((Route.fullScreen w.subscriptions on).map (.service o)) next := by
  cases owner : r.machine.state.roster.owner? key with
  | none => simp [fullScreen,owner,throw,throwThe,MonadExceptOf.throw] at ok
  | some o =>
    cases stored : r.machine.state.windows[o]? with
    | none => simp [fullScreen,owner,stored,throw,throwThe,MonadExceptOf.throw] at ok
    | some w =>
      exact ⟨o,w,rfl,stored,follow_history (r := {r with steps := #[]}) prior idle
        ((fullScreen_eq (p := p) (mode := mode) (on := on) owner stored).symm.trans ok)⟩

theorem replay_history {script : List (Windows.Input μ ρ)}
    (ok : replay p cfg script mode = .ok next) :
    Recorded p cfg mode [] #[] none script next := by
  rw [replay_eq] at ok
  cases init : start p cfg mode with
  | error err => rw [init] at ok; contradiction
  | ok r =>
    rw [init] at ok
    obtain ⟨batch,prior,idle,empty,steps,clip⟩ := headless_history init
    obtain ⟨later,run,busy,all,done,written⟩ :=
      follow_history (r := r) (script := script) prior idle ok
    refine ⟨batch ++ later,by simpa using run,busy,?_,?_,?_⟩
    · unfold inputs at empty all ⊢
      rw [List.filterMap_append,empty,all,List.nil_append]
    · rw [done,steps,List.append_assoc]
      simp only [transcript,List.filterMap_append]
    · rw [written,clip]
      simp only [writes,List.foldl_append]


theorem Deltas.append {c : Windows.Machine σ μ ε ρ lim} (h : Deltas p cfg mode a pre b)
    (g : Deltas p cfg mode b entries c) : Deltas p cfg mode a (pre ++ entries) c := by
  induction h with
  | empty => exact g
  | more step _ ih => exact .more step (ih g)

theorem Deltas.born (h : Deltas p cfg mode a pre b) (init : Born a.state) : Born b.state := by
  induction h with
  | empty => exact init
  | more step _ ih => exact ih step.born

/-- Paste and fullscreen batches can run under a different mode from
their incoming history. Only the generation invariant is needed. -/
theorem follow_deltas {script : List (Windows.Input μ ρ)} (cfg : Runtime.Config μ lim)
    (born : Born r.machine.state) (ok : follow mode p r script = .ok next) :
    ∃ batch, Deltas p cfg mode r.machine batch next.machine ∧ inputs batch = script := by
  induction script generalizing r with
  | nil => cases ok; exact ⟨[],.empty,rfl⟩
  | cons i rest ih =>
    rw [follow] at ok
    cases sent : send p r i mode with
    | error e => rw [sent] at ok; contradiction
    | ok current =>
      rw [sent] at ok
      obtain ⟨_,_,err⟩ | ⟨m,o,tail,final,_,t,g,_,⟨_,done,_⟩ | ⟨_,_,err⟩ | ⟨_,_,_,err⟩⟩ :=
        send_fragment p mode cfg r i born
      · rw [sent] at err; contradiction
      · rw [sent] at done
        have eq : current.machine = final := congrArg Round.machine (Except.ok.inj done)
        rw [← eq] at g
        obtain ⟨later,delta,all⟩ := ih (r := {current with steps := r.steps ++ current.steps})
          (g.born born) ok
        refine ⟨_,g.append delta,?_⟩
        have internal := t.internal
        unfold inputs at all internal ⊢
        rw [List.filterMap_append,List.filterMap_cons,internal,all]
        rfl
      · rw [sent] at err; contradiction
      · rw [sent] at err; contradiction

/-- A failed batch stops on the first failing call. -/
theorem follow_failed {script : List (Windows.Input μ ρ)} {err : Error}
    (failed : follow mode p r script = .error err) :
    ∃ front i rest current, script = front ++ i :: rest ∧
      follow mode p r front = .ok current ∧ send p current i mode = .error err := by
  induction script generalizing r with
  | nil => contradiction
  | cons i rest ih =>
    rw [follow] at failed
    cases sent : send p r i mode with
    | error e =>
      rw [sent] at failed
      cases failed
      exact ⟨[],i,rest,r,rfl,rfl,sent⟩
    | ok current =>
      rw [sent] at failed
      obtain ⟨front,j,last,mid,eq,path,bad⟩ :=
        ih (r := {current with steps := r.steps ++ current.steps}) failed
      exact ⟨i :: front,j,last,mid,by rw [eq]; rfl,by rw [follow,sent]; exact path,bad⟩

/-- Distinguish an input rejected before a budget from an exhausted
sequence of successful budgets and from a budget that the limits refuse, even if their error values
coincide. -/
theorem send_failed {err : Error} (prior : Run none p cfg mode false r.machine entries)
    (failed : send p r i mode = .error err) :
    (Windows.step p r.machine i mode = .error err ∧
      Run none p cfg mode false r.machine (entries ++ [⟨some r.machine,.rejected (.input i err),r.machine⟩])) ∨
    ∃ m o tail final, Windows.step p r.machine i mode = .ok (m,o) ∧
      Tail p mode m tail final ∧
      Run none p cfg mode false final (entries ++ (⟨some r.machine,.step i o,m⟩ :: tail)) ∧
      (err = exhausted lim ∧ tail.length = lim.eventQueue ∧ final.busy = true ∨
        tail.length ≤ lim.eventQueue ∧ final.allow (latest o tail) = .error err) := by
  rw [send_eq] at failed
  cases first : Windows.step p r.machine i mode with
  | error e =>
    rw [first] at failed
    cases failed
    exact .inl ⟨rfl,prior.rejected (.input first)⟩
  | ok pair =>
    rw [first] at failed
    obtain ⟨tail,final,t,why⟩ :=
      exhausted_history (a := pair.1) (out := pair.2) (text := r.clipboard) (p := p) (mode := mode) failed
    exact .inr ⟨_,_,tail,final,rfl,t,by simpa using t.run (prior.step first),why⟩

/-- A script for several windows that uses only the public calls, as `Headless.Calls`. The mode may change
from call to call. -/
inductive Calls (p : Program σ μ ε ρ) : Result (Round σ μ ε ρ lim) → Prop where
  | start (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) : Calls p (Multi.start p cfg mode)
  | replay (cfg : Runtime.Config μ lim) (script : List (Windows.Input μ ρ)) (mode : Runtime.Mode μ) :
      Calls p (Multi.replay p cfg script mode)
  | send {a : Round σ μ ε ρ lim} : Calls p (.ok a) → (i : Windows.Input μ ρ) → (mode : Runtime.Mode μ) →
      Calls p (Multi.send p a i mode)
  | answer {a : Round σ μ ε ρ lim} : Calls p (.ok a) → (mode : Runtime.Mode μ) → Calls p (Multi.answer p a mode)
  | fullScreen {a : Round σ μ ε ρ lim} : Calls p (.ok a) → (key : WindowKey) → (on : Bool) → (mode : Runtime.Mode μ) →
      Calls p (Multi.fullScreen p a key on mode)

/-- The round keeps no more than the limits allow, until the end. -/
private def Kept (r : Round σ μ ε ρ lim) : Prop := r.ended = false → r.machine.Fits

private theorem start_fits (ok : start p cfg mode = .ok r) : Kept r := by
  intro live
  rw [start_eq] at ok
  cases first : Windows.start p cfg mode with
  | error e => rw [first] at ok; contradiction
  | ok pair => rw [first] at ok; exact round_fits ok live

private theorem send_fits (ok : send p r i mode = .ok next) : Kept next := by
  intro live
  rw [send_eq] at ok
  cases first : Windows.step p r.machine i mode with
  | error e => rw [first] at ok; contradiction
  | ok pair => rw [first] at ok; exact round_fits ok live

private theorem follow_fits {script : List (Windows.Input μ ρ)} (kept : Kept r)
    (ok : follow mode p r script = .ok next) : Kept next := by
  induction script generalizing r with
  | nil => cases ok; exact kept
  | cons i rest ih =>
    rw [follow] at ok
    cases sent : send p r i mode with
    | error e => rw [sent] at ok; contradiction
    | ok current =>
      rw [sent] at ok
      exact ih (r := {current with steps := r.steps ++ current.steps}) (fun live => by have fits := send_fits sent live; exact fits) ok

/-- Every round that a script gets keeps no more than the limits allow, until the end. -/
theorem Calls.fits {result : Result (Round σ μ ε ρ lim)} (calls : Calls p result) :
    ∀ r, result = .ok r → r.ended = false → r.machine.Fits := by
  induction calls with
  | start => intro r ok; exact start_fits ok
  | send => intro r ok; exact send_fits ok
  | replay cfg script mode =>
    intro r ok
    rw [replay_eq] at ok
    cases first : Multi.start p cfg mode with
    | error e => rw [first] at ok; contradiction
    | ok s => rw [first] at ok; exact follow_fits (start_fits first) ok
  | answer _ mode ih =>
    intro r ok
    rw [answer_eq] at ok
    exact follow_fits (ih _ rfl) ok
  | @fullScreen r _ key on mode ih =>
    intro next ok
    cases owner : r.machine.state.roster.owner? key with
    | none => simp [Multi.fullScreen,owner,throw,throwThe,MonadExceptOf.throw] at ok
    | some o =>
      cases stored : r.machine.state.windows[o]? with
      | none => simp [Multi.fullScreen,owner,stored,throw,throwThe,MonadExceptOf.throw] at ok
      | some w =>
        rw [fullScreen_eq owner stored] at ok
        exact follow_fits (r := {r with steps := #[]}) (fun live => by have fits := ih r rfl live; exact fits) ok

end LeanGtk.Headless.Multi

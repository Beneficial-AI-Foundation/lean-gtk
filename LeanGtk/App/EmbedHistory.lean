import LeanGtk.App.Embed
import LeanGtk.App.SingleHistory

/-! # Authorization at the embedded host boundary (review/PLAN.md §3c)

A host supplies the initial model and commands, retains the returned
session and may attempt inputs even while a resume is pending. Record
each attempt including errors. A batch is a handoff to the host. Neither
physical input provenance nor later execution by that host follows.
-/

namespace LeanGtk.Embed

open Runtime.History

variable {σ μ ε ρ : Type} {lim : Limits}
  {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {model : σ}
  {initial : List (Cmd μ ε)} {s next : Session σ μ ε ρ lim}
  {i : Input μ ρ} {j : HostInput μ ρ} {b : Batch μ ε}

/-- The host has no other way to continue through this interface. -/
theorem select_pending (pending : s.pending = some j) :
    s.select i = .ok j ↔ i = .resume := by
  cases i <;> simp [Session.select,pending]

/-- A call fails for its order, or because the limits refuse its turn. -/
theorem step_error {err : Error} :
    s.step i = .error err ↔
      s.select i = .error err ∨ ∃ next, s.select i = .ok next ∧ s.verdict next = .error err := by
  rw [Session.step_eq]
  cases s.select i with
  | error => simp [Except.bind]
  | ok next => cases h : s.verdict next <;> simp [Except.bind,h]

/-- The order of the calls is wrong exactly for a resume without work and for a fresh input before the rest. -/
theorem select_refused :
    (∃ err, s.select i = .error err) ↔
      (s.more = true ∧ i ≠ .resume) ∨ (s.more = false ∧ i = .resume) := by
  cases pending : s.pending <;> cases i <;> simp [Session.more,Session.select,pending]

theorem step_refused :
    (∃ err, s.step i = .error err) ↔
      (s.more = true ∧ i ≠ .resume) ∨ (s.more = false ∧ i = .resume) ∨
        ∃ next err, s.select i = .ok next ∧ s.verdict next = .error err := by
  rw [← or_assoc,← select_refused]
  simp only [step_error]
  constructor
  · rintro ⟨e,h | ⟨n,a,b⟩⟩
    · exact .inl ⟨e,h⟩
    · exact .inr ⟨n,e,a,b⟩
  · rintro (⟨e,h⟩ | ⟨n,e,a,b⟩)
    · exact ⟨e,.inl h⟩
    · exact ⟨e,.inr ⟨n,a,b⟩⟩

/-- In the right order the limits alone decide. -/
theorem step_selected (selected : s.select i = .ok j) :
    (∃ turn, s.step i = .ok turn) ↔ s.verdict j = .ok () := by
  rw [Session.step_eq,selected]
  cases h : s.verdict j <;> simp [Except.bind,h]

/-- The private packer copies the actual retry suffix and continuation
into the next session, while handing off the exact batch once. -/
def Packed (p : Program σ μ ε ρ) (result : Runtime.State σ μ lim × HostOutput μ ε)
    (s : Session σ μ ε ρ lim) (b : Batch μ ε) : Prop :=
  s.program = p ∧ s.state = result.1 ∧ s.deferred = result.2.retryCommands ∧
    s.pending = Runtime.continuation result.1 result.2 ∧ b = batch result.2

theorem start_packed (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (model : σ)
    (initial : List (Cmd μ ε)) :
    Packed p (Runtime.startOwned p cfg model initial) (start p cfg model initial).1
      (start p cfg model initial).2 := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The checked start hands out exactly the plain one, or a refusal. -/
theorem startChecked_ok {turn : Session σ μ ε ρ lim × Batch μ ε}
    (ok : startChecked p cfg model initial = .ok turn) : turn = start p cfg model initial ∧
      Runtime.permit false (Runtime.startOwned p cfg model initial).1
        (Runtime.startOwned p cfg model initial).2 = .ok () := by
  rw [startChecked_eq] at ok
  cases h : Runtime.permit false (Runtime.startOwned p cfg model initial).1
    (Runtime.startOwned p cfg model initial).2 <;> rw [h] at ok <;> cases ok
  exact ⟨rfl,rfl⟩

theorem step_admitted (ok : s.step i = .ok (next,b)) :
    ∃ selected, s.select i = .ok selected ∧ s.verdict selected = .ok () ∧
      next.ended = (s.ended || selected.lost || b.exit.isSome) ∧
      Packed s.program (Runtime.step s.program s.state selected s.deferred) next b := by
  rw [Session.step_eq] at ok
  cases h : s.select i with
  | error => rw [h] at ok; contradiction
  | ok selected =>
    rw [h] at ok
    cases v : s.verdict selected with
    | error => simp [Except.bind,v] at ok
    | ok =>
      simp only [Except.bind,v] at ok
      cases ok
      exact ⟨selected,rfl,v,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem step_packed (ok : s.step i = .ok (next,b)) :
    ∃ selected, s.select i = .ok selected ∧
      Packed s.program (Runtime.step s.program s.state selected s.deferred) next b :=
  let ⟨selected,h,_,_,pack⟩ := step_admitted ok
  ⟨selected,h,pack⟩

/-- A startup has no external input. A failed attempt keeps the entire
session. A successful call stores only the host-visible batch here. -/
abbrev Attempt (μ ε ρ : Type) := Option (Input μ ρ) × Result (Batch μ ε)

inductive Calls (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (model : σ)
    (initial : List (Cmd μ ε)) : Session σ μ ε ρ lim → List (Attempt μ ε ρ) → Prop where
  | start : Calls p cfg model initial (Embed.start p cfg model initial).1
      [(none,.ok (Embed.start p cfg model initial).2)]
  | step {s log i next b} : Calls p cfg model initial s log →
      s.step i = .ok (next,b) → Calls p cfg model initial next (log ++ [(some i,.ok b)])
  | refused {s log i e} : Calls p cfg model initial s log →
      s.step i = .error e → Calls p cfg model initial s (log ++ [(some i,.error e)])

variable {log : List (Attempt μ ε ρ)}

/-- Every successful attempt, retaining the exact native event alongside
the result. This distinguishes duplicate inputs and duplicate batches. -/
def visible (entry : Entry σ μ ε ρ lim) : Option RawEvent × Batch μ ε :=
  (match entry.input with | .native raw => some raw | _ => none, batch entry.output)

def delivered (a : Attempt μ ε ρ) : Option (Option RawEvent × Batch μ ε) :=
  match a.2 with
  | .error _ => none
  | .ok result => some (match a.1 with | some (.native raw) => some raw | _ => none, result)

private theorem selected_history {out : HostOutput μ ε}
    (pending : s.pending = Runtime.continuation s.state out)
    (selected : s.select i = .ok j) :
    (Runtime.continuation (ρ := ρ) s.state out = none ∨ Runtime.continuation s.state out = some j) ∧
    (match j with | .native raw => some raw | _ => none) =
      (match i with | .native raw => some raw | _ => none) := by
  unfold Session.select at selected
  rw [pending] at selected
  cases h : Runtime.continuation (ρ := ρ) s.state out with
  | none =>
    rw [h] at selected
    cases i <;> cases selected <;> exact ⟨.inl rfl,rfl⟩
  | some cont =>
    rw [h] at selected
    cases i <;> cases selected
    refine ⟨.inr rfl,?_⟩
    rcases continuation_cases _ _ _ h with ⟨_,rfl⟩ | ⟨_,rfl,_⟩ <;> rfl

/-- Real initialization and every attempted call refine to the runtime
producer protocol, with an exact correspondence of outputs and native
events, even when a blocked suffix waits across an idle session. -/
theorem embed_history (calls : Calls p cfg model initial s log) :
    ∃ out entries, Run p cfg .ordinary model initial s.state out entries ∧
      s.program = p ∧ s.deferred = out.retryCommands ∧
      s.pending = Runtime.continuation s.state out ∧ entries.map visible = log.filterMap delivered := by
  induction calls with
  | start =>
    let result := Runtime.startOwned p cfg model initial
    exact ⟨result.2,[⟨seed cfg model,.pump,initial,result.1,result.2⟩],.start rfl,rfl,rfl,rfl,rfl⟩
  | refused _ _ ih =>
    obtain ⟨out,entries,run,program,retry,pending,h⟩ := ih
    exact ⟨out,entries,run,program,retry,pending,by rw [List.filterMap_append, h]; simp [delivered]⟩
  | @step s log i next b _ ok ih =>
    obtain ⟨out,entries,run,program,retry,pending,h⟩ := ih
    obtain ⟨j,selected,pack⟩ := step_packed ok
    obtain ⟨allowed,raw⟩ := selected_history pending selected
    rw [program,retry] at pack
    obtain ⟨prog,state,suffix,cont,result⟩ := pack
    let report := (Runtime.step p s.state j out.retryCommands).2
    refine ⟨report,entries ++ [⟨s.state,j,out.retryCommands,next.state,report⟩],
      run.step allowed (by rw [state]; rfl),prog,suffix,by rw [state]; exact cont,?_⟩
    rw [List.map_append,List.filterMap_append,h,result]
    simp only [List.map_singleton,List.filterMap_cons,List.filterMap_nil,visible,delivered]
    rw [raw]
    cases i <;> rfl


/-- Accepted legacy responses inject arbitrary messages. Field responses
preserve the supplied ticket and text, leaving validation to routing. -/
theorem replies (s : Session σ μ ε ρ lim) (idle : s.pending = none)
    (msg : μ) (ticket : Nat) (text : String) :
    s.select (.clipboardReply msg) = .ok (.retry [{message := msg}]) ∧
    s.select (.pasteReply ticket text) = .ok (.pasted ticket text) := by
  simp [Session.select,idle]

/-- No response, retry, or other non-clock, non-native call can grant or
renew activation. This holds for arbitrary host messages and tickets.
A callback could still use a token that was valid before it ran. -/
theorem response_authority (calls : Calls p cfg model initial s log)
    (ok : s.step i = .ok (next,b))
    (externalEvent : ∀ raw, i ≠ .native raw) (sample : ∀ time, i ≠ .clock time) :
    next.state.host.clock.now = s.state.host.clock.now ∧
    ∀ token, next.state.host.route.activation.accepts lim token = true ↔
      s.state.host.route.activation.accepts lim token = true := by
  obtain ⟨out,entries,run,_,_,pending,_⟩ := embed_history calls
  obtain ⟨j,selected,_,state,_⟩ := step_packed ok
  have unchanged : inputNow s.state j = s.state.host.clock.now ∧
      issueLedger s.state j = s.state.host.route.activation := by
    unfold Session.select at selected
    rw [pending] at selected
    cases h : Runtime.continuation (ρ := ρ) s.state out with
    | none =>
      rw [h] at selected
      cases i <;> cases selected <;> first
        | exact ⟨rfl,rfl⟩
        | exact False.elim (externalEvent _ rfl)
        | exact False.elim (sample _ rfl)
    | some cont =>
      rw [h] at selected
      cases i <;> cases selected
      rcases continuation_cases _ _ _ h with ⟨_,rfl⟩ | ⟨_,rfl,_⟩ <;> exact ⟨rfl,rfl⟩
  rw [state]
  refine ⟨(step_actions .ordinary s.program s.state j s.deferred).1.trans unchanged.1,?_⟩
  have eq := (step_sync .ordinary s.program s.state j s.deferred run.aligned.sync).2
  rw [unchanged.2] at eq
  exact eq

variable {token : UserActivation} {op : Privileged}

private theorem request_eq {r : Commands.Receipt μ ε}
    (projected : operation r.request = some (.privileged token op)) :
    r.request = .privileged token op := by
  cases h : r.request <;> simp [h,operation] at projected
  obtain ⟨rfl,rfl⟩ := projected
  rfl

/-- Inverting a position in the projected operation list keeps the exact
prefix of receipts, including hidden denials and internal operations. -/
theorem batch_position {out : HostOutput μ ε} {left right : List (Op μ ε)}
    (seen : (batch out).ops = left ++ .privileged token op :: right) :
    ∃ before r after, out.records = before ++ r :: after ∧
      r.request = .privileged token op ∧
      before.filterMap (fun x => operation x.request) = left ∧
      after.filterMap (fun x => operation x.request) = right := by
  change out.records.filterMap (fun x => operation x.request) = _ at seen
  obtain ⟨front,rest,split,kept,tail⟩ := List.filterMap_eq_append_iff.mp seen
  obtain ⟨hidden,r,after,position,ignored,projected,last⟩ := List.filterMap_eq_cons_iff.mp tail
  refine ⟨front ++ hidden,r,after,by rw [split,position,List.append_assoc],
    request_eq projected,?_,last⟩
  rw [List.filterMap_append,kept,List.filterMap_eq_nil_iff.mpr ignored,List.append_nil]

theorem start_unprivileged (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (model : σ)
    (initial : List (Cmd μ ε)) (token : UserActivation) (op : Privileged) :
    Op.privileged token op ∉ (start p cfg model initial).2.ops := by
  intro mem
  change Op.privileged token op ∈ (Runtime.startOwned p cfg model initial).2.records.filterMap
    (fun x => operation x.request) at mem
  obtain ⟨r,record,req⟩ := List.mem_filterMap.mp mem
  exact Runtime.History.start_unprivileged (p := p) (cfg := cfg) (model := model)
    (initial := initial) (mode := .ordinary) rfl record token op (request_eq req)


/-- The exact privileged operation in the exact successful batch has a
checked original command and live validator mint at that prefix. A host
delaying execution is responsible for a fresh check. -/
theorem embed_handoff {front rest : List (Attempt μ ε ρ)} {input : Option (Input μ ρ)}
    {left right : List (Op μ ε)}
    (calls : Calls p cfg model initial s (front ++ (input,.ok b) :: rest))
    (position : b.ops = left ++ .privileged token op :: right) :
    ∃ pre entry before r after,
      Run p cfg .ordinary model initial entry.result entry.output (pre ++ [entry]) ∧
      pre.map visible = front.filterMap delivered ∧
      delivered (input,.ok b) = some (visible entry) ∧
      entry.output.records = before ++ r :: after ∧
      before.filterMap (fun x => operation x.request) = left ∧
      after.filterMap (fun x => operation x.request) = right ∧
      r.request = .privileged token op ∧ r.command = Cmd.guarded token op ∧
      r.command.check = .ok () ∧
      initial ++ (pre ++ [entry]).flatMap (Entry.created .ordinary p) =
        (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token op ::
          ((Commands.commanded after).map Commands.Receipt.command ++ entry.output.retryCommands) ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ∃ t, ValidatedMint p (pre ++ [entry]) token t ∧ t ≤ entry.result.host.clock.now ∧
        entry.result.host.clock.now ≤ t + lim.activationWindow := by
  obtain ⟨out,entries,run,_,_,_,trace⟩ := embed_history calls
  rw [List.filterMap_append,List.filterMap_cons] at trace
  simp only [delivered] at trace
  obtain ⟨pre,tail,split,earlier,later⟩ := List.map_eq_append_iff.mp trace
  obtain ⟨entry,post,cons,here,_⟩ := List.map_eq_cons_iff.mp later
  have eq : batch entry.output = b := congrArg Prod.snd here
  rw [← eq] at position
  obtain ⟨before,r,after,place,req,l,rgt⟩ := batch_position position
  have history := run.prefix (pre := pre) (entry := entry)
    ⟨post,by rw [split,cons,List.append_assoc,List.singleton_append]⟩
  obtain ⟨cmd,checked,_,live,mint⟩ := history.privileged (r := r) (by rw [place]; simp) req
  have command := history.receipt_position (pre := pre) (post := []) (entry := entry)
    rfl place req
  exact ⟨pre,entry,before,r,after,history,earlier,congrArg some here.symm,place,l,rgt,req,
    cmd,checked,by simpa using command,live,mint⟩

/-- What the limits hold together in a run. The end has come, or everything that the session keeps is within
the limits. Only the plain `start` can hand out more than that, and then no later turn is kept. -/
theorem Calls.fits (calls : Calls p cfg model initial s log)
    (began : (∃ turn, startChecked p cfg model initial = .ok turn) ∨
      ∃ i b, (some i,.ok b) ∈ log) (live : s.ended = false) :
    Runtime.Fits s.state s.deferred s.leftover := by
  induction calls with
  | start =>
    rcases began with ⟨turn,ok⟩ | ⟨_,_,mem⟩
    · rw [Session.leftover]
      show Runtime.Fits _ _ (HostInput.leftover (Runtime.continuation ..))
      rw [Runtime.continuation_unread]
      exact Runtime.permit_fits (startChecked_ok ok).2
        (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)) rfl
    · simp at mem
  | refused _ _ ih =>
    refine ih (began.imp_right fun ⟨i,b,mem⟩ => ⟨i,b,?_⟩) live
    simpa using mem
  | @step s log i next b _ ok ih =>
    obtain ⟨selected,_,admitted,over,_,state,deferred,pending,out⟩ := step_admitted ok
    rw [state,deferred,Session.leftover,pending,Runtime.continuation_unread]
    rw [live,out] at over
    simp only [Bool.false_eq,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at over
    exact Runtime.permit_fits admitted over.2 (by simp [over.1])

/-- A genuine event in the actual validator batch of an idle session
can proceed and supplies a usable token, including at the initial time. The
one other answer is the refusal of a turn that is over a limit. -/
theorem native_accepted (calls : Calls p cfg model initial s log) (idle : s.pending = none)
    {raw : RawEvent} {before after : List Event} {event : Event}
    (position : (Validator.run lim s.state.host.route.stream [raw]).events = before ++ event :: after)
    (genuine : Activation.genuine event = true) :
    (s.verdict (.native raw) = .ok () ∧ ∃ next b tok, s.step (.native raw) = .ok (next,b) ∧
      Calls p cfg model initial next (log ++ [(some (.native raw),.ok b)]) ∧
      s.state.host.route.activation.issued ≤ tok.serial ∧
      next.state.host.route.activation.accepts lim tok = true) ∨
    ∃ e, s.verdict (.native raw) = .error e ∧ s.step (.native raw) = .error e := by
  obtain ⟨out,entries,run,program,deferred,pending,_⟩ := embed_history calls
  cases sent : s.step (.native raw) with
  | error e =>
    have failed := step_error.mp sent
    simp only [Session.select,idle,reduceCtorEq,Except.ok.injEq,false_or,exists_eq_left'] at failed
    exact .inr ⟨e,failed,rfl⟩
  | ok pair =>
    obtain ⟨j,selected,admitted,_,_,state,_⟩ := step_admitted sent
    simp [Session.select,idle] at selected
    subst j
    rw [program,deferred] at state
    have events := (step_actions .ordinary p s.state (.native raw) out.retryCommands).2.1
    obtain ⟨_,tok,fresh,live,_⟩ := run.native (pending.symm.trans idle) raw rfl
      (events.trans position) genuine
    exact .inl ⟨admitted,pair.1,pair.2,tok,rfl,calls.step sent,fresh,by rw [state]; exact live⟩

end LeanGtk.Embed

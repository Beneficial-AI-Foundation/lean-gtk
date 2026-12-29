import LeanGtk.App.Runtime
import LeanGtk.App.ActivationReplay

/-! # Single-window input history (Plan.md §4.11 C-1, review/PLAN.md §3c)

Recover each input's contribution from the original state and input. A clock sample
precedes the validator batch, even when validation drops the raw input entirely.
The publication sample comes after command issue. System menu choices made directly
by a platform are a separate source of authority and require their own transition.
-/

namespace LeanGtk.Runtime.History
open Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Scheduler time after admission. No retry can move the clock backwards. -/
def inputNow (s : State σ μ lim) : HostInput μ ρ → Instant
  | .clock t => max s.host.clock.now t
  | _ => s.host.clock.now

/-- Validated events in order, including repairs. -/
def inputEvents (s : State σ μ lim) : HostInput μ ρ → List Event
  | .native raw => (Validator.run lim s.host.route.stream [raw]).events
  | _ => []

/-- Exactly the operations before command issue. The single runtime needs no
cross-window serial reservations. -/
def inputActions (s : State σ μ lim) : HostInput μ ρ → List Action
  | .native raw =>
    .clock s.host.clock.now :: (Validator.run lim s.host.route.stream [raw]).events.map .input
  | .clock t => [.clock (s.host.clock.tick t).now]
  | _ => []

/-- The ledger at command issue follows directly from the input. -/
theorem receive_actions (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ) :
    (receiveInput p s i).state.route.activation =
      (inputActions s i).foldl (advance lim) s.host.route.activation := by
  rw [receiveInput_activation]
  cases i with
  | native raw =>
    simp only [Host.actions,inputActions,List.foldl_cons,List.foldl_map]
    rfl
  | _ => rfl

/-- Exact output, even for queue pressure, rejected inputs and synthesized
resize messages from a scale change. -/
theorem receive_events (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ) :
    (receiveInput p s i).events = inputEvents s i := by
  rw [receiveInput,Host.input_events]
  cases i with
  | scale value =>
    simp only [State.heed]
    split
    · rename_i eq
      split at eq
      · contradiction
      · split at eq <;> contradiction
    · rfl
  | _ => rfl

/-- The batch is valid between the original and resulting stream states. -/
theorem receive_valid (p : Program σ μ ε ρ) (s : State σ μ lim) (raw : RawEvent) :
    let out := receiveInput p s (.native raw)
    out.events = (Validator.run lim s.host.route.stream [raw]).events ∧
    Validator.Valid lim s.host.route.stream out.events out.state.route.stream :=
  ⟨rfl,Validator.run_valid ..⟩

/-- Invert an input occurrence without losing the event index, even when
several events in the same batch have equal values. -/
theorem input_position (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ)
    {pre post : List Action} {e : Event} (pos : inputActions s i = pre ++ .input e :: post) :
    let out := receiveInput p s i
    ∃ raw before after, i = .native raw ∧
      out.events = (Validator.run lim s.host.route.stream [raw]).events ∧
      Validator.Valid lim s.host.route.stream out.events out.state.route.stream ∧
      out.events = before ++ e :: after ∧
      pre = .clock s.host.clock.now :: before.map Action.input ∧ post = after.map Action.input := by
  have mem : Action.input e ∈ inputActions s i := by rw [pos]; simp
  cases i <;> simp [inputActions] at mem
  rename_i raw
  cases pre with
  | nil => cases pos
  | cons first rest =>
    simp only [inputActions,List.cons_append,List.cons.injEq] at pos
    obtain ⟨left,right,all,head,tail⟩ := List.map_eq_append_iff.mp pos.2
    obtain ⟨f,after,r,hit,last⟩ := List.map_eq_cons_iff.mp tail
    cases hit
    obtain ⟨events,valid⟩ := receive_valid p s raw
    exact ⟨raw,left,after,rfl,events,valid,events.trans (by rw [all,r]),
      by rw [pos.1,head],last.symm⟩

/-- An accepted record is either already present in the original ledger or
comes from a precise genuine event in this call's validated batch. In particular
the second branch is impossible for every non-native input. -/
theorem receive_provenance (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ)
    (token : UserActivation)
    (accepted : (receiveInput p s i).state.route.activation.accepts lim token = true) :
    let out := receiveInput p s i
    let ledger := out.state.route.activation
    ∃ t, t ≤ ledger.now ∧ ledger.now ≤ t + lim.activationWindow ∧
      (s.host.route.activation.Recorded token t ∨
        ∃ raw before e after, i = .native raw ∧
          out.events = (Validator.run lim s.host.route.stream [raw]).events ∧
          Validator.Valid lim s.host.route.stream out.events out.state.route.stream ∧
          out.events = before ++ e :: after ∧ Activation.genuine e = true ∧
          (let start := s.host.route.activation.tick lim s.host.clock.now
           let prior := (before.map Action.input).foldl (advance lim) start
           (prior.observe e).2 = some token ∧ prior.now = t) ∧
          s.host.route.activation.issued ≤ token.serial ∧ token.serial < ledger.issued) := by
  intro out ledger
  obtain ⟨t,stored,lo,hi⟩ := (Activation.State.accepts_iff _ _ _).mp accepted
  refine ⟨t,lo,hi,?_⟩
  rw [receive_actions] at stored
  rcases provenance _ _ stored with old | ⟨pre,e,post,eq,g,hit,stamp,bound,upper⟩
  · exact .inl old
  obtain ⟨raw,before,after,native,events,valid,pos,head,_⟩ := input_position p s i eq
  rw [head] at hit stamp
  refine .inr ⟨raw,before,e,after,native,events,valid,pos,g,⟨hit,stamp⟩,bound,?_⟩
  simpa only [ledger,out,receive_actions] using upper

/-- Every qualifying position actually issues a fresh and immediately usable
token. The clock used is the ledger's monotone sample, even for an arbitrary
starting state where the scheduler and the ledger disagree. -/
theorem native_mint (p : Program σ μ ε ρ) (s : State σ μ lim) (raw : RawEvent)
    (before : List Event) (e : Event) (after : List Event)
    (pos : (receiveInput p s (.native raw)).events = before ++ e :: after)
    (g : Activation.genuine e = true) :
    let start := s.host.route.activation.tick lim s.host.clock.now
    let prior := (before.map Action.input).foldl (advance lim) start
    let out := (receiveInput p s (.native raw)).state.route.activation
    ∃ token, (prior.observe e).2 = some token ∧ token.serial = prior.issued ∧
      s.host.route.activation.issued ≤ token.serial ∧ token.serial < out.issued ∧
      out.Recorded token start.now ∧ out.accepts lim token = true ∧
      ∀ t, t ≤ start.now + lim.activationWindow → (out.tick lim t).accepts lim token = true := by
  intro start prior out
  have eq : out = ((before ++ e :: after).map Action.input).foldl (advance lim) start := by
    rw [← pos,(receive_valid p s raw).1]
    unfold out
    rw [receive_actions]
    rfl
  rw [eq]
  exact input_mint lim start before e after g

/-- Staging a drag, reconciling commands and preparing geometry preserve
the sample and ledger against which commands are checked. -/
theorem update_activation (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (i : HostInput μ ρ)
    (drive : Scheduler.Drive) :
    let w := update mode p s incoming cs i drive
    w.state.host.clock.now = incoming.state.clock.now ∧
    w.state.host.route.activation = incoming.state.route.activation :=
  ⟨rfl,rfl⟩

/-- A successful publication adds a single clock sample after issue. Any
unpublished result, including deferred work, contributes just the input. -/
def stepActions (s : State σ μ lim) (i : HostInput μ ρ) (published : Bool) : List Action :=
  inputActions s i ++ if published then [.clock (inputNow s i)] else []

/-- Exact step delta and output events for any command suffix and either runtime mode.
The result ledger is used only on the left side of the replay equation. -/
theorem step_actions (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let (next,out) := stepWith mode p s i cs
    next.host.clock.now = inputNow s i ∧ out.events = inputEvents s i ∧
      next.host.route.activation =
        (stepActions s i out.published).foldl (advance lim) s.host.route.activation := by
  let incoming := receiveInput p s i
  let w := update mode p s incoming cs i
  let post := publish mode p incoming w
  have now : incoming.state.clock.now = inputNow s i := by
    rw [show incoming = receiveInput p s i from rfl,receiveInput_now]
    cases i <;> rfl
  have upd := update_activation mode p s incoming cs i .grid
  have pub := publish_activation mode p incoming w
  refine ⟨pub.1.trans (upd.1.trans now),receive_events p s i,?_⟩
  change post.state.host.route.activation =
    (stepActions s i post.published).foldl (advance lim) s.host.route.activation
  unfold stepActions
  rw [List.foldl_append,← receive_actions p,← show w.state.host.route.activation =
    (receiveInput p s i).state.route.activation from upd.2,
    ← show w.state.host.clock.now = inputNow s i from upd.1.trans now]
  exact pub.2.trans (by split <;> rfl)

/-- An input action in a full step is in the validated batch, with a precise
prefix and suffix in the report. Publication can never supply that event. -/
theorem step_position (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) {pre post : List Action} {e : Event}
    (pos : stepActions s i (stepWith mode p s i cs).2.published = pre ++ .input e :: post) :
    let out := (stepWith mode p s i cs).2
    ∃ raw before after, i = .native raw ∧
      out.events = (Validator.run lim s.host.route.stream [raw]).events ∧
      Validator.Valid lim s.host.route.stream out.events (receiveInput p s i).state.route.stream ∧
      out.events = before ++ e :: after ∧
      pre = .clock s.host.clock.now :: before.map Action.input ∧
      post = after.map Action.input ++ if out.published then [.clock (inputNow s i)] else [] := by
  let out := (stepWith mode p s i cs).2
  let extra : List Action := if out.published then [.clock (inputNow s i)] else []
  change inputActions s i ++ extra = _ at pos
  have absent : Action.input e ∉ extra := by unfold extra; split <;> simp
  rcases List.append_eq_append_iff.mp pos with ⟨rest,_,bad⟩ | ⟨rest,head,tail⟩
  · exact False.elim (absent (by rw [bad]; simp))
  cases rest with
  | nil => exact False.elim (absent (by rw [← List.nil_append extra,← tail]; simp))
  | cons a rest =>
    simp only [List.cons_append,List.cons.injEq] at tail
    rw [← tail.1] at head
    obtain ⟨raw,before,after,native,events,valid,split,left,right⟩ := input_position p s i head
    exact ⟨raw,before,after,native,events,valid,split,left,tail.2.trans (by rw [right])⟩

/-! ## Issue and release -/

/-- The input contribution before any publication clock sample. -/
def issueLedger (s : State σ μ lim) (i : HostInput μ ρ) : Activation.State :=
  (inputActions s i).foldl (advance lim) s.host.route.activation

/-- Complete batch offered for issue, derived from the input and the producer's
previous suffix, independently of the resulting records. -/
def offered (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) : List (Cmd μ ε) :=
  let incoming := receiveInput p s i
  let messages := (Host.drain incoming.state).messages
  cs ++ (incoming.writes ++ (Snapshot.fold p s.model (mode.application messages)).commands)

/-- Decisions from the pre-publication ledger, with the live session and
command tables after any completion admitted by this input. -/
def decisions (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) : Commands.Output μ ε lim :=
  let h := (receiveInput p s i).state
  Commands.run (issueLedger s i) h.route.session h.commands (offered mode p s i cs)

/-- The actual update uses this exact batch for any scheduler drive. -/
theorem update_issued (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) (drive : Scheduler.Drive) :
    (update mode p s (receiveInput p s i) cs i drive).issued = decisions mode p s i cs := by
  unfold decisions issueLedger
  rw [← receive_actions p]
  rfl

/-- No publication path edits a receipt or consumes the deferred suffix.
The only extra record possible is the field paste, which has no command. -/
theorem step_decisions (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let issued := decisions mode p s i cs
    let paste := openPaste s (receiveInput p s i)
    let out := (stepWith mode p s i cs).2
    let next := (stepWith mode p s i cs).1
    out.retryCommands = issued.retry ∧
    Commands.commanded out.records = issued.records ∧
    out.records = issued.records ++
      (if issued.retry.isEmpty then paste.toList else []).map .paste ∧
    next.paste = if issued.retry.isEmpty then none else paste := by
  have h := step_receipts mode p s i cs
  dsimp only at h
  rw [update_issued] at h
  refine ⟨h.1,?_,h.2⟩
  rw [h.2.1]
  exact Commands.commanded_append _ _ (Commands.run_ticket _ _ _ _ _)

/-- Recover the original command order including refusals and a blocked head.
The failed issue is against the tables at the end of command processing,
before shutdown or publication can free resources. -/
theorem step_transcript (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let out := (stepWith mode p s i cs).2
    let records := Commands.commanded out.records
    let session := (receiveInput p s i).state.route.session
    records.map Commands.Receipt.command ++ out.retryCommands = offered mode p s i cs ∧
    (∀ r ∈ records, ∃ u v : Commands.State μ lim,
      Commands.issue (issueLedger s i) session none u r.command = some (v,r.request)) ∧
    (out.retryCommands = [] ∨ ∃ c rest, out.retryCommands = c :: rest ∧
      Commands.issue (issueLedger s i) session none (decisions mode p s i cs).state c = none) := by
  have eq := step_decisions mode p s i cs
  dsimp only at eq ⊢
  rw [eq.1,eq.2.1]
  let h := (receiveInput p s i).state
  have t := Commands.transcript (issueLedger s i) h.route.session none h.commands (offered mode p s i cs)
  exact ⟨t.1,t.2.2⟩

/-- Exact decision for an issued guarded command. A stale token is refused
even if the payload would independently fail validation. -/
theorem guarded_decision (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) (token : UserActivation) (op : Privileged)
    (r : Commands.Receipt μ ε)
    (mem : r ∈ Commands.commanded (stepWith mode p s i cs).2.records)
    (cmd : r.command = Cmd.guarded token op) :
    r.request = if (issueLedger s i).accepts lim token then
        match r.command.check with
        | .ok () => .privileged token op
        | .error reason => .denied reason
      else .denied Cmd.denied := by
  obtain ⟨u,v,ran⟩ := (step_transcript mode p s i cs).2.1 r mem
  unfold Commands.issue at ran
  rw [cmd,Cmd.execute_guarded] at ran
  rw [cmd]
  cases hit : (issueLedger s i).accepts lim token <;>
    cases checked : (Cmd.guarded token op : Cmd μ ε).check <;>
    simp only [hit,checked,Bool.false_eq_true,↓reduceIte] at ran ⊢ <;>
    exact (congrArg Prod.snd (Option.some.inj ran)).symm

/-- A privileged record in the returned list names its exact source command
and payload. It passed both the time check and the payload check at issue. -/
theorem step_privileged (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) (r : Commands.Receipt μ ε)
    (mem : r ∈ (stepWith mode p s i cs).2.records) {token : UserActivation} {op : Privileged}
    (req : r.request = .privileged token op) :
    r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
    (issueLedger s i).accepts lim token = true ∧
    Cmd.guarded token op ∈ offered mode p s i cs := by
  have receipt : r ∈ Commands.commanded (stepWith mode p s i cs).2.records :=
    List.mem_filter.mpr ⟨mem,by rw [req]; rfl⟩
  have t := step_transcript mode p s i cs
  obtain ⟨u,v,ran⟩ := t.2.1 r receipt
  rw [req] at ran
  obtain ⟨cmd,live⟩ := Cmd.execute_checked _ _ _ _ _ (Commands.issued_guard _ _ _ u v _ _ _ ran)
  refine ⟨cmd,Commands.issued_check _ _ _ u v _ _ _ ran,live,?_⟩
  rw [← cmd,← t.1]
  exact List.mem_append_left _ (List.mem_map_of_mem receipt)

/-! ## Time at publication -/

private theorem input_batch_time (a : Activation.State) (xs : List Event) :
    ((xs.map Action.input).foldl (advance lim) a).now = a.now := by
  induction xs generalizing a with
  | nil => rfl
  | cons e rest ih =>
    rw [List.map_cons,List.foldl_cons,ih,advance,Activation.State.observe]
    split <;> rfl

/-- When the scheduler and ledger agree on entry, command issue uses the exact
current scheduler sample, including rollback and a validator batch with repairs. -/
theorem issue_now (s : State σ μ lim) (i : HostInput μ ρ)
    (sync : s.host.route.activation.now = s.host.clock.now) :
    (issueLedger s i).now = inputNow s i := by
  cases i with
  | native raw =>
    simp only [issueLedger,inputActions,List.foldl_cons,input_batch_time,inputNow,advance,
      Activation.State.tick,sync,Nat.max_self]
  | clock t =>
    simp only [issueLedger,inputActions,List.foldl_cons,List.foldl_nil,inputNow,advance,
      Activation.State.tick,Scheduler.Clock.tick,sync]
    exact Nat.max_eq_right (Nat.le_max_left _ _)
  | _ => exact sync

private theorem same_sample (a : Activation.State) (token : UserActivation) :
    (a.tick lim a.now).accepts lim token = true ↔ a.accepts lim token = true := by
  rw [Activation.State.accepts_iff,Activation.State.accepts_iff]
  constructor
  · rintro ⟨t,mem,lo,hi⟩
    exact ⟨t,a.tick_recorded lim _ mem,by simpa [Activation.State.tick] using lo,
      by simpa [Activation.State.tick] using hi⟩
  · rintro ⟨t,mem,lo,hi⟩
    refine ⟨t,?_,by simpa [Activation.State.tick] using lo,by simpa [Activation.State.tick] using hi⟩
    exact List.mem_filter.mpr ⟨mem,by simp [hi]⟩

/-- A synchronized single-window step preserves synchronization and every
issue-time authorization through publication. The final comparison is useful
to a caller that sees the returned state only. It gives no extra lifetime
to a token while a host waits. -/
theorem step_sync (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε))
    (sync : s.host.route.activation.now = s.host.clock.now) :
    let next := (stepWith mode p s i cs).1
    next.host.route.activation.now = next.host.clock.now ∧
    ∀ token, next.host.route.activation.accepts lim token = true ↔
      (issueLedger s i).accepts lim token = true := by
  have eq := step_actions mode p s i cs
  dsimp only at eq ⊢
  rw [eq.1,eq.2.2,stepActions,List.foldl_append,← issue_now s i sync]
  change _ ∧ ∀ token, _ ↔ _
  split
  · refine ⟨?_,same_sample _⟩
    simp only [List.foldl_cons,List.foldl_nil,advance,Activation.State.tick,issueLedger,Nat.max_self]
  · exact ⟨rfl,fun _ => Iff.rfl⟩

/-! ## Carrying work into another budget -/

/-- Retry messages take precedence. A closed state with a blocked command
suffix must still be pumped when no messages remain. -/
theorem continuation_cases (s : State σ μ lim) (last : HostOutput μ ε) (i : HostInput μ ρ)
    (next : continuation s last = some i) :
    (last.retry ≠ [] ∧ i = .retry last.retry) ∨
      (last.retry = [] ∧ i = .pump ∧
        (s.host.queue.items ≠ #[] ∨ (s.closed = true ∧ last.retryCommands ≠ []))) := by
  unfold continuation at next
  split at next
  · rename_i h
    exact .inl ⟨by simpa using h,(Option.some.inj next).symm⟩
  split at next
  · rename_i empty more
    exact .inr ⟨by simpa using empty,(Option.some.inj next).symm,by simpa using more⟩
  · contradiction

/-- No immediate continuation means no pending messages. It does not imply
that all commands were issued. The remaining suffix must accompany a later input. -/
theorem continuation_idle (s : State σ μ lim) (last : HostOutput μ ε) :
    continuation (ρ := ρ) s last = none ↔
      last.retry = [] ∧ s.host.queue.items = #[] ∧ (s.closed = true → last.retryCommands = []) := by
  simp [continuation]
  split <;> simp_all [ite_eq_right_iff]

/-- A continuation uses the exact previous suffix before newly produced
commands. It has no validator batch or field writes and cannot mint a token.
A successful publication can still sample the current scheduler time. -/
theorem continuation_step (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (last : HostOutput μ ε) (i : HostInput μ ρ) (more : continuation s last = some i) :
    let next := (stepWith mode p s i last.retryCommands).1
    let out := (stepWith mode p s i last.retryCommands).2
    let batch := Snapshot.fold p s.model (mode.application out.processed)
    (Commands.commanded out.records).map Commands.Receipt.command ++ out.retryCommands =
      last.retryCommands ++ batch.commands ∧
    out.events = [] ∧ issueLedger s i = s.host.route.activation ∧
    next.host.clock.now = s.host.clock.now ∧
    next.host.route.activation = if out.published then
      s.host.route.activation.tick lim s.host.clock.now else s.host.route.activation := by
  have order := (step_transcript mode p s i last.retryCommands).1
  have eq := step_actions mode p s i last.retryCommands
  dsimp only at eq order ⊢
  rw [order,eq.1,eq.2.1,eq.2.2]
  rcases continuation_cases s last i more with ⟨_,rfl⟩ | ⟨_,rfl,_⟩
  all_goals
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    unfold stepActions
    split <;> rfl

/-- A guarded command cannot itself be the reason a suffix remains blocked. -/
private theorem guarded_ready (a : Activation.State) (session : Lifecycle.Session μ)
    (u : Commands.State μ lim) (token : UserActivation) (op : Privileged) :
    Commands.issue a session none u (Cmd.guarded token op : Cmd μ ε) ≠ none := by
  unfold Commands.issue
  rw [Cmd.execute_guarded]
  cases (Cmd.guarded token op : Cmd μ ε).check <;> cases a.accepts lim token <;> simp

/-- Follow one particular queued command across the next input, whether a
continuation or a fresh sample. Indices distinguish equal commands. It either
waits behind an earlier blocked command, or receives a fresh decision at that
same position. Newly offered commands come after the entire original suffix. -/
theorem retry_guarded (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (last : HostOutput μ ε) (before after : List (Cmd μ ε))
    (token : UserActivation) (op : Privileged)
    (queued : last.retryCommands = before ++ Cmd.guarded token op :: after) :
    let out := (stepWith mode p s i last.retryCommands).2
    let records := Commands.commanded out.records
    let cmd : Cmd μ ε := Cmd.guarded token op
    let tail := after ++ offered mode p s i []
    (∃ waiting, waiting ≠ [] ∧ before = records.map Commands.Receipt.command ++ waiting ∧
      out.retryCommands = waiting ++ cmd :: tail) ∨
    (∃ left r right, records = left ++ r :: right ∧
      left.map Commands.Receipt.command = before ∧ r.command = cmd ∧
      right.map Commands.Receipt.command ++ out.retryCommands = tail ∧
      r.request = if (issueLedger s i).accepts lim token then
        match cmd.check with
        | .ok () => .privileged token op
        | .error reason => .denied reason
      else .denied Cmd.denied) := by
  intro out records cmd tail
  have t := step_transcript mode p s i last.retryCommands
  have order : records.map Commands.Receipt.command ++ out.retryCommands =
      before ++ cmd :: tail := by
    rw [show records.map Commands.Receipt.command ++ out.retryCommands = _ from t.1]
    change last.retryCommands ++ offered mode p s i [] = _
    rw [queued,List.append_assoc,List.cons_append]
  have cannot : out.retryCommands ≠ cmd :: tail := by
    intro queue
    rcases t.2.2 with empty | ⟨c,rest,head,blocked⟩
    · cases queue.symm.trans empty
    · have eq := (List.cons.inj (head.symm.trans queue)).1
      rw [eq] at blocked
      exact guarded_ready _ _ _ _ _ blocked
  rcases List.append_eq_append_iff.mp order with ⟨waiting,pre,post⟩ | ⟨more,pre,post⟩
  · refine .inl ⟨waiting,?_,pre,post⟩
    rintro rfl
    exact cannot post
  cases more with
  | nil => exact False.elim (cannot post.symm)
  | cons first rest =>
    simp only [List.cons_append,List.cons.injEq] at post
    obtain ⟨left,rs,split,head,suffix⟩ := List.map_eq_append_iff.mp pre
    obtain ⟨r,right,eq,source,rem⟩ := List.map_eq_cons_iff.mp suffix
    rw [eq] at split
    have actual : r.command = cmd := source.trans post.1.symm
    have mem : r ∈ records := by rw [split]; simp
    refine .inr ⟨left,r,right,split,head,actual,by rw [rem,post.2],?_⟩
    rw [← actual]
    exact guarded_decision mode p s i _ token op r mem actual

/-- The check used by a clock retry uses the new monotone time. The witness
must still be in the old ledger, and the last accepted instant is inclusive.
This also covers arbitrary initial states with differing ledger and host clocks. -/
theorem clock_retry_iff (s : State σ μ lim) (sample : Instant) (token : UserActivation) :
    let a := s.host.route.activation
    let now := max a.now (max s.host.clock.now sample)
    (issueLedger s (.clock sample : HostInput μ ρ)).accepts lim token = true ↔
      ∃ t, a.Recorded token t ∧ t ≤ now ∧ now ≤ t + lim.activationWindow := by
  intro a now
  change (a.tick lim (max s.host.clock.now sample)).accepts lim token = true ↔ _
  rw [Activation.State.accepts_iff]
  constructor
  · rintro ⟨t,mem,lo,hi⟩
    exact ⟨t,a.tick_recorded lim _ mem,lo,hi⟩
  · rintro ⟨t,mem,lo,hi⟩
    exact ⟨t,List.mem_filter.mpr ⟨mem,decide_eq_true hi⟩,lo,hi⟩

/-- A clock retry after the inclusive deadline cannot authorize an expired
record. The command can remain behind backpressure, but any receipt of the
guarded command must be an explicit activation refusal. -/
theorem clock_expired (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (sample : Instant) (cs : List (Cmd μ ε)) (token : UserActivation) (op : Privileged)
    (expired : ∀ t, s.host.route.activation.Recorded token t → t + lim.activationWindow < sample)
    (r : Commands.Receipt μ ε)
    (mem : r ∈ Commands.commanded (stepWith mode p s (.clock sample) cs).2.records)
    (cmd : r.command = Cmd.guarded token op) :
    r.request = .denied Cmd.denied := by
  rw [guarded_decision mode p s _ cs token op r mem cmd]
  split
  · rename_i hit
    obtain ⟨t,old,_,hi⟩ := (clock_retry_iff (ρ := ρ) s sample token).mp hit
    exact False.elim ((Nat.not_le_of_lt (expired t old))
      (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hi))
  · rfl

/-! ## Initialized histories -/

/-- Both sides of one actual call. The first call is the pump in
`startOwned`. This proof log requires no retention by the runtime. -/
structure Entry (σ μ ε ρ : Type) (lim : Limits) where
  prior : State σ μ lim
  input : HostInput μ ρ
  commands : List (Cmd μ ε)
  result : State σ μ lim
  output : HostOutput μ ε

/-- The initial machine used by both entry points. -/
def seed (cfg : Config μ lim) (model : σ) : State σ μ lim :=
  {cfg,model,dirty := true}

/-- Initialization and the producer protocol. A pending continuation fixes
the next input. An idle producer may supply any host input. In either case the
entire deferred command suffix is passed once to the next call. Platform
operations changing runtime state outside these calls require their own history. -/
inductive Run (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Mode μ)
    (model : σ) (initial : List (Cmd μ ε)) :
    State σ μ lim → HostOutput μ ε → List (Entry σ μ ε ρ lim) → Prop where
  | start {s out} : startOwned p cfg model initial mode = (s,out) →
      Run p cfg mode model initial s out [⟨seed cfg model,.pump,initial,s,out⟩]
  | step {s last entries i next out} : Run p cfg mode model initial s last entries →
      (continuation (ρ := ρ) s last = none ∨ continuation s last = some i) →
      stepWith mode p s i last.retryCommands = (next,out) →
      Run p cfg mode model initial next out (entries ++ [⟨s,i,last.retryCommands,next,out⟩])

/-- Every mode starts with the program's own initial model and commands. -/
theorem Run.startWith (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Mode μ)
    {s : State σ μ lim} {out : HostOutput μ ε} (ok : Runtime.startWith mode p cfg = (s,out)) :
    Run p cfg mode p.init.1 p.init.2 s out [⟨seed cfg p.init.1,.pump,p.init.2,s,out⟩] :=
  .start ok

/-- The ordinary launcher is covered by the same initialization rule. -/
theorem ordinary_start (p : Program σ μ ε ρ) (cfg : Config μ lim)
    {s : State σ μ lim} {out : HostOutput μ ε} (ok : Runtime.start p cfg = (s,out)) :
    Run p cfg .ordinary p.init.1 p.init.2 s out [⟨seed cfg p.init.1,.pump,p.init.2,s,out⟩] :=
  Run.startWith _ _ _ ok

/-- The local-state launcher uses the typed local message mode. -/
theorem local_start (p : Program σ (LocalMsg μ) ε ρ) (cfg : Config (LocalMsg μ) lim)
    {s : State σ (LocalMsg μ) lim} {out : HostOutput (LocalMsg μ) ε}
    (ok : Runtime.startLocal p cfg = (s,out)) :
    Run p cfg .localState p.init.1 p.init.2 s out [⟨seed cfg p.init.1,.pump,p.init.2,s,out⟩] :=
  Run.startWith _ _ _ ok

/-- The ordinary step wrapper carries the producer's suffix. -/
theorem ordinary_step {p : Program σ μ ε ρ} {cfg : Config μ lim} {model : σ}
    {initial : List (Cmd μ ε)} {s next : State σ μ lim} {last out : HostOutput μ ε}
    {entries : List (Entry σ μ ε ρ lim)} {i : HostInput μ ρ}
    (run : Run p cfg .ordinary model initial s last entries)
    (ready : continuation (ρ := ρ) s last = none ∨ continuation s last = some i)
    (ok : Runtime.step p s i last.retryCommands = (next,out)) :
    Run p cfg .ordinary model initial next out (entries ++ [⟨s,i,last.retryCommands,next,out⟩]) :=
  .step run ready ok

/-- The local-state wrapper has the identical continuation obligation. -/
theorem local_step {p : Program σ (LocalMsg μ) ε ρ} {cfg : Config (LocalMsg μ) lim} {model : σ}
    {initial : List (Cmd (LocalMsg μ) ε)} {s next : State σ (LocalMsg μ) lim}
    {last out : HostOutput (LocalMsg μ) ε} {entries : List (Entry σ (LocalMsg μ) ε ρ lim)}
    {i : HostInput (LocalMsg μ) ρ} (run : Run p cfg .localState model initial s last entries)
    (ready : continuation (ρ := ρ) s last = none ∨ continuation s last = some i)
    (ok : Runtime.stepLocal p s i last.retryCommands = (next,out)) :
    Run p cfg .localState model initial next out (entries ++ [⟨s,i,last.retryCommands,next,out⟩]) :=
  .step run ready ok

/-- Reconstruct a budget's ledger operations without inspecting its result ledger. -/
def Entry.actions (entry : Entry σ μ ε ρ lim) : List Action :=
  stepActions entry.prior entry.input entry.output.published

/-- Check the exact event and command call underlying an entry. -/
def Entry.Actual (mode : Mode μ) (p : Program σ μ ε ρ) (entry : Entry σ μ ε ρ lim) : Prop :=
  stepWith mode p entry.prior entry.input entry.commands = (entry.result,entry.output)

/-- Replay and time agreement at a runtime boundary. -/
structure Aligned (s : State σ μ lim) (actions : List Action) : Prop where
  ledger : s.host.route.activation = replay lim actions
  sync : s.host.route.activation.now = s.host.clock.now

/-- The scheduler and ledger start empty at time zero. -/
theorem Aligned.seed (cfg : Config μ lim) (model : σ) : Aligned (History.seed cfg model) [] :=
  ⟨rfl,rfl⟩

variable {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Mode μ} {model : σ}
  {initial : List (Cmd μ ε)} {s next : State σ μ lim} {out : HostOutput μ ε}
  {entries : List (Entry σ μ ε ρ lim)} {i : HostInput μ ρ} {cs : List (Cmd μ ε)}

/-- The local preservation rule is also usable after separately proved backend
transitions. No condition on the input or the commands is needed here. -/
theorem Aligned.step {actions : List Action} (prior : Aligned s actions)
    (ok : stepWith mode p s i cs = (next,out)) :
    Aligned next (actions ++ stepActions s i out.published) := by
  have eq := step_actions mode p s i cs
  have sync := step_sync mode p s i cs prior.sync
  rw [ok] at eq sync
  refine ⟨?_,sync.1⟩
  rw [Activation.Trace.append,← prior.ledger]
  exact eq.2.2

/-- Every initialized prefix replays exactly, including its last publication. -/
theorem Run.aligned (run : Run p cfg mode model initial s out entries) :
    Aligned s (entries.flatMap Entry.actions) := by
  induction run with
  | start ok =>
    rw [List.flatMap_singleton]
    exact (Aligned.seed cfg model).step (p := p) (mode := mode) (i := .pump) (cs := initial) ok
  | step _ _ ok ih =>
    rw [List.flatMap_append,List.flatMap_singleton]
    exact ih.step ok

/-- Every entry is an actual step, including the launch pump. -/
theorem Run.actual (run : Run p cfg mode model initial s out entries)
    {entry : Entry σ μ ε ρ lim} (mem : entry ∈ entries) : Entry.Actual mode p entry := by
  induction run with
  | start ok => cases List.mem_singleton.mp mem; exact ok
  | step _ _ ok ih =>
    rcases List.mem_append.mp mem with old | here
    · exact ih old
    cases List.mem_singleton.mp here
    exact ok

/-- All nonempty chronological prefixes end at the recorded state and report. -/
theorem Run.prefix (run : Run p cfg mode model initial s out entries)
    {pre : List (Entry σ μ ε ρ lim)} {entry : Entry σ μ ε ρ lim}
    (h : pre ++ [entry] <+: entries) :
    Run p cfg mode model initial entry.result entry.output (pre ++ [entry]) := by
  induction run with
  | @start s out ok =>
    change pre ++ [entry] <+: [] ++ [⟨seed cfg model,.pump,initial,s,out⟩] at h
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .start ok
    · simp at short
  | step prior ready ok ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at h
    rcases h with ⟨rfl,rfl⟩ | short
    · exact .step prior ready ok
    · exact ih short

/-- The latest entry and the replay reaching its issue boundary. In particular
the first entry uses the empty ledger before any commands can be processed. -/
theorem Run.last (run : Run p cfg mode model initial s out entries) :
    ∃ pre entry, entries = pre ++ [entry] ∧ entry.result = s ∧ entry.output = out ∧
      Aligned entry.prior (pre.flatMap Entry.actions) ∧ entry.Actual mode p := by
  cases run with
  | start ok => exact ⟨[],_,rfl,rfl,rfl,Aligned.seed cfg model,ok⟩
  | step prior _ ok => exact ⟨_,_,rfl,rfl,rfl,prior.aligned,ok⟩

/-- Only newly created commands. Earlier retries are counted at their
original position, regardless of the number of intervening budgets. -/
def Entry.created (mode : Mode μ) (p : Program σ μ ε ρ) (entry : Entry σ μ ε ρ lim) :=
  offered mode p entry.prior entry.input []

/-- Every decided command including refusals. Field paste tickets are separate. -/
def Entry.decided (entry : Entry σ μ ε ρ lim) : List (Cmd μ ε) :=
  (Commands.commanded entry.output.records).map Commands.Receipt.command

/-- The exact partition in one entry. -/
theorem Entry.Actual.commands {entry : Entry σ μ ε ρ lim} (ok : entry.Actual mode p) :
    entry.decided ++ entry.output.retryCommands = entry.commands ++ entry.created mode p := by
  have eq := (step_transcript mode p entry.prior entry.input entry.commands).1
  unfold Entry.Actual at ok
  rw [ok] at eq
  exact eq

/-- Prefix-wide command conservation in order, preserving multiplicity.
The right side contains a command only where it was introduced. -/
theorem Run.ordered (run : Run p cfg mode model initial s out entries) :
    entries.flatMap Entry.decided ++ out.retryCommands =
      initial ++ entries.flatMap (Entry.created mode p) := by
  induction run with
  | @start s out ok =>
    rw [List.flatMap_singleton,List.flatMap_singleton]
    exact Entry.Actual.commands (mode := mode) (p := p)
      (entry := ⟨seed cfg model,.pump,initial,s,out⟩) ok
  | @step prior last entries i next out _ _ ok ih =>
    let entry : Entry σ μ ε ρ lim := ⟨prior,i,last.retryCommands,next,out⟩
    have one : entry.decided ++ out.retryCommands = last.retryCommands ++ entry.created mode p :=
      Entry.Actual.commands (mode := mode) (p := p) (entry := entry) ok
    change (entries ++ [entry]).flatMap Entry.decided ++ out.retryCommands =
      initial ++ (entries ++ [entry]).flatMap (Entry.created mode p)
    rw [List.flatMap_append,List.flatMap_singleton,List.append_assoc,one,
      ← List.append_assoc,ih,List.flatMap_append,List.flatMap_singleton,List.append_assoc]

/-- A mint in the validator report at a particular entry and exact local
event position. Includes the full earlier history and the native clock
sample preceding this batch. Physical origin needs separate evidence. -/
def ValidatedMint (p : Program σ μ ε ρ) (entries : List (Entry σ μ ε ρ lim))
    (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre entry post raw before event after, entries = pre ++ entry :: post ∧
    entry.input = .native raw ∧
    entry.output.events = (Validator.run lim entry.prior.host.route.stream [raw]).events ∧
    Validator.Valid lim entry.prior.host.route.stream entry.output.events
      (receiveInput p entry.prior entry.input).state.route.stream ∧
    entry.output.events = before ++ event :: after ∧ Activation.genuine event = true ∧
    let prior := replay lim (pre.flatMap Entry.actions ++
      .clock entry.prior.host.clock.now :: before.map Action.input)
    (prior.observe event).2 = some token ∧ prior.now = time

variable {token : UserActivation} {time : Instant}

/-- Invert the exact trace position into the actual call and validated batch. -/
theorem Run.mint_validated (run : Run p cfg mode model initial s out entries)
    (mint : Mint lim (entries.flatMap Entry.actions) token time) :
    ValidatedMint p entries token time := by
  obtain ⟨left,event,right,whole,genuine,hit,stamp⟩ := mint
  obtain ⟨pre,entry,post,front,back,split,localEq,before,_⟩ :=
    split_occurrence Entry.actions entries left right (.input event) whole
  have ok := run.actual (entry := entry) (by rw [split]; simp)
  unfold Entry.Actual at ok
  have eq := step_position mode p entry.prior entry.input entry.commands
    (pre := front) (post := back) (e := event)
  rw [ok] at eq
  obtain ⟨raw,batch,after,native,events,valid,pos,head,_⟩ := eq localEq
  rw [before,head] at hit stamp
  exact ⟨pre,entry,post,raw,batch,event,after,split,native,events,valid,pos,genuine,hit,stamp⟩

/-- The reported occurrence really mints a token at that time in replay. -/
theorem ValidatedMint.mint (h : ValidatedMint p entries token time) :
    Mint lim (entries.flatMap Entry.actions) token time := by
  obtain ⟨pre,entry,post,raw,before,event,after,rfl,native,events,_,pos,genuine,hit,stamp⟩ := h
  refine ⟨pre.flatMap Entry.actions ++ .clock entry.prior.host.clock.now :: before.map Action.input,
    event,after.map Action.input ++
      ((if entry.output.published then [Action.clock (inputNow entry.prior entry.input)] else []) ++
       post.flatMap Entry.actions),?_,genuine,hit,stamp⟩
  simp only [List.flatMap_append,List.flatMap_cons,Entry.actions,stepActions,native,inputActions,
    ← events,pos,List.map_append,List.map_cons,List.append_assoc,List.cons_append]

/-- Necessary and sufficient input provenance with the inclusive deadline,
determined by the runtime clock of this initialized prefix. -/
theorem Run.accepts_iff_validated (run : Run p cfg mode model initial s out entries)
    (token : UserActivation) :
    s.host.route.activation.accepts lim token = true ↔
      ∃ t, ValidatedMint p entries token t ∧ t ≤ s.host.clock.now ∧
        s.host.clock.now ≤ t + lim.activationWindow := by
  rw [← run.aligned.sync,run.aligned.ledger,accepts_iff_mint]
  exact ⟨fun ⟨t,mint,live⟩ => ⟨t,run.mint_validated mint,live⟩,
    fun ⟨t,h,live⟩ => ⟨t,h.mint,live⟩⟩

/-- A privileged receipt in the last output has the exact issued command,
a checked payload, a position in the original commands and a live validated
mint. Startup, retries, shutdown and fallback all use the same implication. -/
theorem Run.privileged (run : Run p cfg mode model initial s out entries)
    {r : Commands.Receipt μ ε} (mem : r ∈ out.records) {op : Privileged}
    (req : r.request = .privileged token op) :
    r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
    r.command ∈ initial ++ entries.flatMap (Entry.created mode p) ∧
    s.host.route.activation.accepts lim token = true ∧
    ∃ t, ValidatedMint p entries token t ∧ t ≤ s.host.clock.now ∧
      s.host.clock.now ≤ t + lim.activationWindow := by
  obtain ⟨pre,entry,split,rfl,rfl,prior,ok⟩ := run.last
  unfold Entry.Actual at ok
  have issued := step_privileged mode p entry.prior entry.input entry.commands r
  rw [ok] at issued
  obtain ⟨cmd,checked,live,_⟩ := issued mem req
  have sync := step_sync mode p entry.prior entry.input entry.commands prior.sync
  rw [ok] at sync
  have accepted := (sync.2 token).mpr live
  refine ⟨cmd,checked,?_,accepted,(run.accepts_iff_validated token).mp accepted⟩
  rw [← run.ordered,split,List.flatMap_append,List.flatMap_singleton]
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,by rw [req]; rfl⟩)

/-- Recover the authorization at the actual output prefix, even if a later
budget expires the token. No later event can justify an earlier receipt. -/
theorem Run.receipt_history (run : Run p cfg mode model initial s out entries)
    {pre post : List (Entry σ μ ε ρ lim)} {entry : Entry σ μ ε ρ lim}
    (atEntry : entries = pre ++ entry :: post)
    {r : Commands.Receipt μ ε} (mem : r ∈ entry.output.records) {op : Privileged}
    (req : r.request = .privileged token op) :
    let history := pre ++ [entry]
    r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
    r.command ∈ initial ++ history.flatMap (Entry.created mode p) ∧
    entry.result.host.route.activation.accepts lim token = true ∧
    ∃ t, ValidatedMint p history token t ∧ t ≤ entry.result.host.clock.now ∧
      entry.result.host.clock.now ≤ t + lim.activationWindow := by
  have earlier : pre ++ [entry] <+: entries :=
    ⟨post,by rw [atEntry,List.append_assoc,List.singleton_append]⟩
  exact (run.prefix earlier).privileged mem req

/-- A later input cannot revive an expired token, even after a clock rollback. -/
theorem Run.valid_until (run : Run p cfg mode model initial s out entries)
    (mint : ValidatedMint p entries token time) :
    s.host.route.activation.accepts lim token = true ↔
      s.host.clock.now ≤ time + lim.activationWindow := by
  rw [← run.aligned.sync,run.aligned.ledger]
  exact mint.mint.accepts_iff

/-- Even externally supplied initial commands cannot bootstrap authority.
The first pump validates no gestures. -/
theorem start_unprivileged (ok : startOwned p cfg model initial mode = (s,out))
    {r : Commands.Receipt μ ε} (mem : r ∈ out.records) (token : UserActivation) (op : Privileged) :
    r.request ≠ .privileged token op := by
  intro req
  obtain ⟨_,_,_,_,t,mint,_⟩ := (Run.start ok).privileged mem req
  obtain ⟨pre,entry,post,raw,_,_,_,split,native,_⟩ := mint
  have here : entry ∈ ([⟨seed cfg model,.pump,initial,s,out⟩] : List (Entry σ μ ε ρ lim)) :=
    by rw [split]; simp
  cases List.mem_singleton.mp here
  contradiction

/-- Exact command position through the whole run. Identical submissions
are distinguished by the preceding decided commands. Refusals count, while
field paste tickets do not occupy command positions. -/
theorem Run.receipt_position (run : Run p cfg mode model initial s out entries)
    {pre post : List (Entry σ μ ε ρ lim)} {entry : Entry σ μ ε ρ lim}
    (atEntry : entries = pre ++ entry :: post)
    {before after : List (Commands.Receipt μ ε)} {r : Commands.Receipt μ ε}
    (position : entry.output.records = before ++ r :: after) {op : Privileged}
    (req : r.request = .privileged token op) :
    initial ++ entries.flatMap (Entry.created mode p) =
      (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
      Cmd.guarded token op ::
        ((Commands.commanded after).map Commands.Receipt.command ++
          post.flatMap Entry.decided ++ out.retryCommands) := by
  have cmd := (run.receipt_history atEntry (r := r) (by rw [position]; simp) req).1
  have localEq : entry.decided = (Commands.commanded before).map Commands.Receipt.command ++
      Cmd.guarded token op :: (Commands.commanded after).map Commands.Receipt.command := by
    simp [Entry.decided,Commands.commanded,position,List.filter_append,req,Commands.Request.ticket?,cmd]
  rw [← run.ordered,atEntry,List.flatMap_append,List.flatMap_cons,localEq]
  simp only [List.append_assoc,List.cons_append]

/-- Every genuine event actually reported by a native step in the protocol
issues a usable token, even when later events in the same batch follow it. -/
theorem Run.native (run : Run p cfg mode model initial s out entries)
    (idle : continuation (ρ := ρ) s out = none) (raw : RawEvent)
    {report : HostOutput μ ε} (ok : stepWith mode p s (.native raw) out.retryCommands = (next,report))
    {before after : List Event} {event : Event}
    (position : report.events = before ++ event :: after) (g : Activation.genuine event = true) :
    let history := entries ++ [Entry.mk s (.native raw) out.retryCommands next report]
    Run p cfg mode model initial next report history ∧
    ∃ tok, s.host.route.activation.issued ≤ tok.serial ∧
      next.host.route.activation.accepts lim tok = true ∧
      ValidatedMint p history tok s.host.clock.now := by
  have following := run.step (.inl idle) ok
  have sync := step_sync mode p s (.native raw) out.retryCommands run.aligned.sync
  rw [ok] at sync
  have reported : (receiveInput p s (.native raw)).events = before ++ event :: after := by
    have eq := step_actions mode p s (.native raw) out.retryCommands
    rw [ok] at eq
    exact (receive_events p s _).trans (eq.2.1.symm.trans position)
  obtain ⟨tok,hit,_,lo,_,_,accepted,_⟩ := native_mint p s raw before event after reported g
  rw [receive_actions] at accepted
  refine ⟨following,tok,lo,(sync.2 tok).mpr accepted,?_⟩
  refine ⟨entries,⟨s,.native raw,out.retryCommands,next,report⟩,[],raw,before,event,after,
    rfl,rfl,position.trans (reported.symm.trans (receive_valid p s raw).1),?_,position,g,?_⟩
  · change Validator.Valid lim s.host.route.stream report.events _
    rw [position,← reported]
    exact (receive_valid p s raw).2
  · dsimp only
    rw [Activation.Trace.append,← run.aligned.ledger,List.foldl_cons]
    exact ⟨hit,by
      rw [input_batch_time]
      simp [advance,Activation.State.tick,run.aligned.sync]⟩

end LeanGtk.Runtime.History

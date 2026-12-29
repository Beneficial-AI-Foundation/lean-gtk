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

/-- When the scheduler and ledger agree on entry, command issue uses the exact
current scheduler sample, including rollback and a validator batch with repairs. -/
theorem issue_now (s : State σ μ lim) (i : HostInput μ ρ)
    (sync : s.host.route.activation.now = s.host.clock.now) :
    (issueLedger s i).now = inputNow s i := by
  have events (a : Activation.State) (xs : List Event) :
      ((xs.map Action.input).foldl (advance lim) a).now = a.now := by
    induction xs generalizing a with
    | nil => rfl
    | cons e rest ih =>
      rw [List.map_cons,List.foldl_cons,ih,advance,Activation.State.observe]
      split <;> rfl
  cases i with
  | native raw =>
    simp only [issueLedger,inputActions,List.foldl_cons,events,inputNow,advance,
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

end LeanGtk.Runtime.History

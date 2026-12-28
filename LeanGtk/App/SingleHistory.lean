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

end LeanGtk.Runtime.History

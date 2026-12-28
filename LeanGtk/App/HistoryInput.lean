import LeanGtk.App.History

/-! # Validated inputs and window reservations (Plan.md §4.11 C-1, review/PLAN.md §3b)

Only native input contributes events here. The actual validator may drop a
raw sample or generate repairs. Synthetic repairs cannot issue a token.
The separate system menu path uses `Activation.Happening.choice`. Neither
the validator nor a qualifying input proves physical origin or consent.
-/

namespace LeanGtk.Windows.History
open WindowRoster Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The actions of a single runtime input, before any publication. Use the
validator's output stream, including repairs, in its original order. -/
def inputActions (s : Runtime.State σ μ lim) : HostInput μ ρ → List Action
  | .native raw =>
    .clock s.host.clock.now :: (Validator.run lim s.host.route.stream [raw]).events.map .input
  | .clock t => [.clock (s.host.clock.tick t).now]
  | _ => []

/-- Exact input ledger without any premise on the incoming ledger. Arming a
drag does not change the stream. Monitor scale repair can introduce a retry
but cannot generate native input. -/
theorem receive_actions (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    (Runtime.receiveInput p s i).state.route.activation =
      (inputActions s i).foldl (Activation.Trace.advance lim) s.host.route.activation := by
  rw [Runtime.receiveInput,Host.input_activation]
  cases i with
  | native raw =>
    simp only [Runtime.State.heed,Host.actions,inputActions,List.foldl_cons,List.foldl_map]
    rfl
  | scale value =>
    simp only [Runtime.State.heed]
    split
    · rfl
    · split <;> rfl
  | _ => rfl

/-- The stream used in the trace is exactly the validated and reported
batch, including when output queue capacity forces a retry. -/
theorem receive_valid (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (raw : RawEvent) :
    let out := Runtime.receiveInput p s (.native raw)
    out.events = (Validator.run lim s.host.route.stream [raw]).events ∧
    Validator.Valid lim s.host.route.stream out.events out.state.route.stream :=
  ⟨rfl,Validator.run_valid _ _ _⟩

/-- Every event in the input trace belongs to this call's validated stream.
A rejected raw event with no validator output supplies no witness. -/
theorem input_valid (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (i : HostInput μ ρ)
    (e : Event) (inside : Action.input e ∈ inputActions s i) :
    let out := Runtime.receiveInput p s i
    ∃ raw, i = .native raw ∧ out.events = (Validator.run lim s.host.route.stream [raw]).events ∧
      Validator.Valid lim s.host.route.stream out.events out.state.route.stream ∧ e ∈ out.events := by
  cases i <;> simp [inputActions] at inside
  rename_i raw
  obtain ⟨events,valid⟩ := receive_valid p s raw
  exact ⟨raw,rfl,events,valid,events.symm ▸ inside⟩

/-- The exact qualifying transitions on the event path, independently of
whether a platform also supplies system menu choices. -/
theorem gesture (e : Event) (g : Activation.genuine e = true) :
    e.synthetic = false ∧
      ((∃ p, e.raw = .pointer p ∧ ∃ button, p.action = .down button ∨ p.action = .up button) ∨
       (∃ k, e.raw = .key k ∧ k.down = true ∧ k.repeat = false)) := by
  obtain ⟨raw,synthetic⟩ := e
  simp only [Activation.genuine,Bool.and_eq_true,Bool.not_eq_true'] at g
  refine ⟨g.1,?_⟩
  have h := g.2
  cases raw with
  | pointer p =>
    refine .inl ⟨p,rfl,?_⟩
    obtain ⟨a,pos,mods,stamp⟩ := p
    cases a <;> simp at h ⊢
  | key k => exact .inr ⟨k,rfl,by simpa using h⟩
  | _ => contradiction

/-- The owner drain adds one reservation even when a retry or pump has no
native actions. The machine's serial comes from the shared allocator. -/
def drainActions (m : Machine σ μ ε ρ lim) (w : WindowState μ lim) (i : HostInput μ ρ) :
    List Action :=
  .reserve m.state.serial :: inputActions (m.single w) i

/-- A drain extends the stored ledger exactly, without assuming any
correspondence between that ledger and a supplied trace. -/
theorem drain_actions (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (w : WindowState μ lim)
    (i : HostInput μ ρ) :
    (Runtime.receiveInput p (m.single w) i).state.route.activation =
      (drainActions m w i).foldl (Activation.Trace.advance lim) w.host.route.activation := by
  rw [receive_actions]
  rfl

/-- An accepted token after a drain is either from this window's prior
ledger or issued at an exact validated position in this drain. Reservations
and all non-native inputs are insufficient to supply the new record. -/
theorem drain_provenance (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (w : WindowState μ lim)
    (i : HostInput μ ρ) (token : UserActivation)
    (accepted : (Runtime.receiveInput p (m.single w) i).state.route.activation.accepts lim token = true) :
    let out := Runtime.receiveInput p (m.single w) i
    let next := out.state.route.activation
    ∃ t, t ≤ next.now ∧ next.now ≤ t + lim.activationWindow ∧
      (w.host.route.activation.Recorded token t ∨
        ∃ raw pre e post, i = .native raw ∧
          out.events = (Validator.run lim w.host.route.stream [raw]).events ∧
          Validator.Valid lim w.host.route.stream out.events out.state.route.stream ∧
          e ∈ out.events ∧ Activation.genuine e = true ∧
          inputActions (m.single w) i = pre ++ .input e :: post ∧
          (let prior := pre.foldl (Activation.Trace.advance lim) (w.host.route.activation.reserve m.state.serial)
           (prior.observe e).2 = some token ∧ prior.now = t) ∧
          m.state.serial ≤ token.serial ∧ token.serial < next.issued) := by
  intro out next
  obtain ⟨t,stored,lo,hi⟩ := (Activation.State.accepts_iff _ _ _).mp accepted
  refine ⟨t,lo,hi,?_⟩
  rw [receive_actions] at stored
  rcases provenance _ _ stored with old | ⟨pre,e,post,eq,g,hit,stamp,bound,after⟩
  · exact .inl old
  have inside : Action.input e ∈ inputActions (m.single w) i := by rw [eq]; simp
  obtain ⟨raw,native,events,valid,mem⟩ := input_valid p _ _ _ inside
  refine .inr ⟨raw,pre,e,post,native,events,valid,mem,g,eq,⟨hit,stamp⟩,
    Nat.le_trans (single_reserves m w).2.1 bound,?_⟩
  simpa only [next,out,receive_actions] using after

/-- At the real budget boundary an empty queue or missing owner leaves the
allocator and ledgers alone. Otherwise `serve` installs the exact received
ledger, synchronizes the global counter and reports precisely this owner's
batch. The private command capture and update do not change the ledger. -/
theorem serve_actions (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let (next,out) := serve mode p m
    match m.turn? with
    | none => next.state = m.state ∧ out.events = []
    | some (o,i,w) =>
      let incoming := Runtime.receiveInput p (m.single w) i
      ∃ updated, next.state.windows = m.state.windows.insert o updated ∧
        next.state.serial = updated.host.route.activation.issued ∧
        out.events = incoming.events.map (o,·) ∧
        updated.host.route.activation =
          (drainActions m w i).foldl (Activation.Trace.advance lim) w.host.route.activation := by
  simp only [serve,Machine.turn?]
  cases h : m.todo with
  | nil => exact ⟨rfl,rfl⟩
  | cons x tail =>
    obtain ⟨o,i⟩ := x
    simp only [List.head?_cons,Option.bind_some]
    cases found : m.state.windows[o]? with
    | none => exact ⟨rfl,rfl⟩
    | some w =>
      simp only [Option.map_some]
      refine ⟨_,rfl,rfl,?_,?_⟩
      · cases i <;> rfl
      · rw [← drain_actions p]
        cases i <;> rfl

/-- A qualifying event actually returned by this window's validator issues
a usable token above the reserved floor. The token survives later checks up
to and including the runtime deadline. -/
theorem native_mint (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (w : WindowState μ lim)
    (raw : RawEvent) (pre : List Event) (e : Event) (post : List Event)
    (position : (Runtime.receiveInput p (m.single w) (.native raw)).events = pre ++ e :: post)
    (g : Activation.genuine e = true) :
    let out := (Runtime.receiveInput p (m.single w) (.native raw)).state.route.activation
    let start := (w.host.route.activation.reserve m.state.serial).tick lim w.host.clock.now
    let prior := (pre.map Action.input).foldl (Activation.Trace.advance lim) start
    ∃ token, (prior.observe e).2 = some token ∧ token.serial = prior.issued ∧
      m.state.serial ≤ token.serial ∧ token.serial < out.issued ∧
      out.Recorded token start.now ∧ out.accepts lim token = true ∧
      ∀ t, t ≤ start.now + lim.activationWindow → (out.tick lim t).accepts lim token = true := by
  intro out start prior
  have eq : out = ((pre ++ e :: post).map Action.input).foldl (Activation.Trace.advance lim) start := by
    rw [← position,(receive_valid p (m.single w) raw).1]
    unfold out
    rw [receive_actions]
    rfl
  rw [eq]
  obtain ⟨tok,hit,id,lo,rest⟩ := input_mint lim start pre e post g
  exact ⟨tok,hit,id,Nat.le_trans (single_reserves m w).2.1 lo,rest⟩

end LeanGtk.Windows.History

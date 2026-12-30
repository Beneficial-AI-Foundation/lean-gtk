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

/-- The budget before command issue and publication, using the staging
function of the selected runtime. -/
def staged (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : Machine σ μ ε ρ lim × Output μ ε :=
  match profile with
  | none => serve mode p m
  | some cfg => Restricted.stage cfg mode p m

/-- An input declares no windows. -/
theorem stage_declared (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    (staged profile mode p m).1.state.declared = m.state.declared := by
  simp only [staged,serve,Restricted.stage]
  cases m.todo with
  | nil => cases profile <;> rfl
  | cons pair rest =>
    obtain ⟨o,i⟩ := pair
    cases profile <;> simp only <;> split <;> rfl

/-- Only the actual head of the input queue can extend a lifetime's
history. A stale entry without a stored window adds nothing. -/
def stageActions (m : Machine σ μ ε ρ lim) (owner : Owner) : List Action :=
  match m.turn? with
  | none => []
  | some (o,i,w) => if o = owner then drainActions m w i else []

-- The denied edit still installs the validator's resulting stream.
private theorem cutStream (cfg : Restricted.Profile) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    (Restricted.cutInput cfg p s i).state.route.stream =
      (Runtime.receiveInput p s i).state.route.stream := by
  simp only [Restricted.cutInput,Restricted.deniedCut?]
  split
  · rfl
  rename_i r eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases eq
  rfl

/-- Both staging paths update the same owner's stream and activation using
exactly the validated events. A denied cut can change the edit, model and
command queue. No equality of those effects is needed. -/
theorem stage_actions (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let next := (staged profile mode p m).1
    let out := (staged profile mode p m).2
    next.state.roster = m.state.roster ∧ next.state.global = m.state.global ∧
    match m.turn? with
    | none => next.state = m.state ∧ out.events = []
    | some (o,i,w) =>
      let incoming := Runtime.receiveInput p (m.single w) i
      ∃ updated, next.state.windows = m.state.windows.insert o updated ∧
        next.state.serial = updated.host.route.activation.issued ∧
        out.events = incoming.events.map (o,·) ∧
        updated.host.route.stream = incoming.state.route.stream ∧
        updated.host.route.activation =
          (drainActions m w i).foldl (Activation.Trace.advance lim) w.host.route.activation := by
  simp only [staged,serve,Restricted.stage,Machine.turn?]
  cases head : m.todo with
  | nil => cases profile <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x tail =>
    obtain ⟨o,i⟩ := x
    simp only [List.head?_cons,Option.bind_some]
    cases found : m.state.windows[o]? with
    | none => cases profile <;> exact ⟨rfl,rfl,rfl,rfl⟩
    | some w =>
      simp only [Option.map_some]
      cases profile with
      | none =>
        refine ⟨rfl,rfl,_,rfl,rfl,?_,?_,?_⟩
        · cases i <;> rfl
        · cases i <;> rfl
        · rw [← drain_actions p]
          cases i <;> rfl
      | some cfg =>
        have cut := Restricted.cutInput_spec cfg p (m.single w) i
        exact ⟨rfl,rfl,_,rfl,rfl,congrArg (List.map (o,·)) cut.1,
          cutStream cfg p (m.single w) i,cut.2.1.trans (drain_actions p m w i)⟩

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
  have h := (stage_actions none mode p m).2.2
  cases turn : m.turn? with
  | none =>
    rw [turn] at h
    exact h
  | some x =>
    obtain ⟨o,i,w⟩ := x
    rw [turn] at h
    obtain ⟨updated,windows,serial,events,_,ledger⟩ := h
    exact ⟨updated,windows,serial,events,ledger⟩

private theorem turnWindow {m : Machine σ μ ε ρ lim} {o : Owner} {i : HostInput μ ρ}
    {w : WindowState μ lim} (turn : m.turn? = some (o,i,w)) :
    m.state.windows[o]? = some w := by
  obtain ⟨⟨owner,input⟩,_,eq⟩ := Option.bind_eq_some_iff.mp turn
  obtain ⟨value,stored,eq⟩ := Option.map_eq_some_iff.mp eq
  cases eq
  exact stored

/-- The first part of a budget of an ordinary or class-only application does to the ledgers what
`Staged` says. A scoped application has its own first part, for which `stageMachine_staged` says the
same. So the lemmas about `Staged` hold for each launch. -/
theorem staged_portion (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Restricted.Scoped.Staged p m (staged profile mode p m) := by
  obtain ⟨roster,global,rest⟩ := stage_actions profile mode p m
  refine ⟨roster,global,?_,fun none => by rw [none] at rest; exact rest,fun o i w turn => ?_⟩
  · simp only [staged,serve,Restricted.stage]
    cases m.todo with
    | nil => cases profile <;> rfl
    | cons pair rest => cases profile <;> simp only <;> split <;> rfl
  · rw [turn] at rest
    obtain ⟨updated,windows,serial,events,_,ledger⟩ := rest
    exact ⟨updated,windows,serial,events,ledger.trans (drain_actions p m w i).symm⟩

/-- Pointwise action history for every stored generation, including
retained departures. Absent windows stay absent. The global reservation
counter is monotone regardless of the prior per-window counters. -/
theorem portion_ledgers {p : Program σ μ ε ρ} {m : Machine σ μ ε ρ lim}
    {part : Machine σ μ ε ρ lim × Output μ ε} (h : Restricted.Scoped.Staged p m part) :
    let next := part.1
    m.state.serial ≤ next.state.serial ∧ ∀ owner,
      ledger? next owner = (ledger? m owner).map
        (fun s => (stageActions m owner).foldl (Activation.Trace.advance lim) s) := by
  intro next
  cases turn : m.turn? with
  | none =>
    simp [next,ledger?,(h.idle turn).1,stageActions,turn,Function.comp_def]
  | some x =>
    obtain ⟨o,i,w⟩ := x
    obtain ⟨updated,windows,serial,_,ledger⟩ := h.turn _ _ _ turn
    rw [drain_actions] at ledger
    constructor
    · rw [show next.state.serial = _ from serial,ledger]
      exact Nat.le_trans (single_reserves m w).2.1
        (fold_mono lim (m.single w).host.route.activation (inputActions (m.single w) i)).2
    · intro owner
      simp only [ledger?,next,windows,Std.HashMap.getElem?_insert,beq_iff_eq,stageActions,turn]
      by_cases same : o = owner
      · subst owner
        simp [turnWindow turn,ledger]
      · simp [same,Function.comp_def]

/-- `portion_ledgers` for the ordinary and the class-only first part. -/
theorem stage_ledgers (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let next := (staged profile mode p m).1
    m.state.serial ≤ next.state.serial ∧ ∀ owner,
      ledger? next owner = (ledger? m owner).map
        (fun s => (stageActions m owner).foldl (Activation.Trace.advance lim) s) :=
  portion_ledgers (staged_portion profile mode p m)

/-- An input among the actions of the first part is an event of the batch that the validator made of
the native input at the head of the queue, and the first part reports this batch. -/
theorem portion_input {p : Program σ μ ε ρ} {m : Machine σ μ ε ρ lim}
    {part : Machine σ μ ε ρ lim × Output μ ε} (h : Restricted.Scoped.Staged p m part)
    {o : Owner} {e : Event} (inside : Action.input e ∈ stageActions m o) :
    ∃ raw w, m.turn? = some (o,.native raw,w) ∧ m.state.windows[o]? = some w ∧
      part.2.events = (Validator.run lim w.host.route.stream [raw]).events.map (o,·) ∧
      e ∈ (Validator.run lim w.host.route.stream [raw]).events := by
  simp only [stageActions] at inside
  split at inside
  · contradiction
  rename_i owner i w turn
  split at inside
  · rename_i same
    subst owner
    obtain ⟨_,_,_,events,_⟩ := h.turn _ _ _ turn
    simp only [drainActions,List.mem_cons,reduceCtorEq,false_or] at inside
    obtain ⟨raw,rfl,validated,_,mem⟩ := input_valid p _ _ _ inside
    rw [validated] at events mem
    exact ⟨raw,w,turn,turnWindow turn,events,mem⟩
  · contradiction

/-- A staged input action identifies the actual recipient, native call
and validator batch, including the stream installed after a denied cut. -/
theorem stage_input_valid (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (e : Event)
    (inside : Action.input e ∈ stageActions m o) :
    let next := (staged profile mode p m).1
    let out := (staged profile mode p m).2
    ∃ raw w updated, m.turn? = some (o,.native raw,w) ∧ m.state.windows[o]? = some w ∧
      next.state.windows[o]? = some updated ∧
      next.state.serial = updated.host.route.activation.issued ∧
      (let batch := Validator.run lim w.host.route.stream [raw]
       out.events = batch.events.map (o,·) ∧ e ∈ batch.events ∧
       updated.host.route.stream = batch.state ∧
       Validator.Valid lim w.host.route.stream batch.events updated.host.route.stream) := by
  intro next out
  simp only [stageActions] at inside
  split at inside
  · contradiction
  rename_i owner i w turn
  split at inside
  · rename_i same
    subst owner
    have h := (stage_actions profile mode p m).2.2
    rw [turn] at h
    obtain ⟨updated,windows,serial,events,stream,_⟩ := h
    simp only [drainActions,List.mem_cons,reduceCtorEq,false_or] at inside
    obtain ⟨raw,rfl,validated,valid,mem⟩ := input_valid p _ _ _ inside
    rw [validated] at events mem valid
    exact ⟨raw,w,updated,turn,turnWindow turn,
      by rw [show next.state.windows = _ from windows,Std.HashMap.getElem?_insert_self],
      serial,events,mem,stream,by rw [stream]; exact valid⟩
  · contradiction

/-- A successful authorization on any staged window comes from an old
record in that generation or a specific genuine input in this budget's
actual report. The second case gives the reservation floor, next serial,
ordered position, token and original issue time. -/
theorem stage_provenance (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (u : WindowState μ lim)
    (stored : (staged profile mode p m).1.state.windows[o]? = some u)
    (token : UserActivation) (accepted : u.host.route.activation.accepts lim token = true) :
    let next := (staged profile mode p m).1
    let out := (staged profile mode p m).2
    let ledger := u.host.route.activation
    ∃ w t, m.state.windows[o]? = some w ∧ t ≤ ledger.now ∧ ledger.now ≤ t + lim.activationWindow ∧
      (w.host.route.activation.Recorded token t ∨
        ∃ raw pre e post, m.turn? = some (o,.native raw,w) ∧
          stageActions m o = pre ++ .input e :: post ∧
          Validator.Valid lim w.host.route.stream (out.events.map Prod.snd) u.host.route.stream ∧
          (o,e) ∈ out.events ∧ Activation.genuine e = true ∧
          (let prior := pre.foldl (Activation.Trace.advance lim) w.host.route.activation
           (prior.observe e).2 = some token ∧ prior.now = t) ∧
          m.state.serial ≤ token.serial ∧ token.serial < next.state.serial) := by
  intro next out ledger
  obtain ⟨t,record,lo,hi⟩ := (Activation.State.accepts_iff _ _ _).mp accepted
  have effect := (stage_ledgers profile mode p m).2 o
  simp only [ledger?,stored,Option.map_some] at effect
  cases found : m.state.windows[o]? with
  | none => simp [found] at effect
  | some w =>
    rw [found,Option.map_some,Option.map_some,Option.some.injEq] at effect
    refine ⟨w,t,rfl,lo,hi,?_⟩
    rw [effect] at record
    rcases provenance _ _ record with old | ⟨pre,e,post,pos,g,hit,stamp,_,upper⟩
    · exact .inl old
    have inside : Action.input e ∈ stageActions m o := by rw [pos]; simp
    obtain ⟨raw,w',u',turn,old,new,serial,events,mem,_,valid⟩ :=
      stage_input_valid profile mode p m o e inside
    rw [found] at old
    rw [stored] at new
    cases Option.some.inj old
    cases Option.some.inj new
    refine .inr ⟨raw,pre,e,post,turn,pos,?_,?_,g,⟨hit,stamp⟩,?_,?_⟩
    · simpa [out,events,Function.comp_def] using valid
    · rw [show out.events = _ from events]
      exact List.mem_map.mpr ⟨e,mem,rfl⟩
    · simp only [stageActions,turn,↓reduceIte,drainActions] at pos
      cases pre with
      | nil => cases pos
      | cons a rest =>
        cases (List.cons.inj pos).1
        let prior := rest.foldl (Activation.Trace.advance lim) (m.single w).host.route.activation
        obtain ⟨_,tok,eq,id,_⟩ := prior.minted lim e g
        change (prior.observe e).2 = some token at hit
        rw [hit] at eq
        cases Option.some.inj eq
        rw [id]
        exact Nat.le_trans (single_reserves m w).2.1
          (fold_mono lim (m.single w).host.route.activation rest).2
    · rw [show next.state.serial = _ from serial,effect]
      exact upper

/-- A genuine event in the actual budget history gives a usable token in
the staged window. This includes a cut whose write permission was denied.
The token alone does not authorize the write. -/
theorem stage_mint (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (e : Event)
    (inside : Action.input e ∈ stageActions m o) (g : Activation.genuine e = true) :
    let next := (staged profile mode p m).1
    ∃ u token stamp, next.state.windows[o]? = some u ∧
      m.state.serial ≤ token.serial ∧ token.serial < next.state.serial ∧
      u.host.route.activation.Recorded token stamp ∧ u.host.route.activation.accepts lim token = true ∧
      ∀ t, t ≤ stamp + lim.activationWindow →
        (u.host.route.activation.tick lim t).accepts lim token = true := by
  intro next
  obtain ⟨raw,w,u,turn,_,stored,serial,_,mem,_,_⟩ := stage_input_valid profile mode p m o e inside
  have h := (stage_actions profile mode p m).2.2
  rw [turn] at h
  obtain ⟨updated,windows,_,_,_,ledger⟩ := h
  rw [windows,Std.HashMap.getElem?_insert_self] at stored
  cases Option.some.inj stored
  rw [← drain_actions p] at ledger
  obtain ⟨pre,post,pos⟩ := List.append_of_mem mem
  obtain ⟨tok,_,_,lo,hi,saved,accepted,live⟩ := native_mint p m w raw pre e post
    ((receive_valid p (m.single w) raw).1.trans pos) g
  refine ⟨u,tok,((w.host.route.activation.reserve m.state.serial).tick lim w.host.clock.now).now,
    ?_,lo,?_,?_,?_,?_⟩
  · simp [next,windows]
  · rw [show next.state.serial = _ from serial,ledger]
    exact hi
  · rw [ledger]
    exact saved
  · rw [ledger]
    exact accepted
  · rw [ledger]
    exact live

end LeanGtk.Windows.History

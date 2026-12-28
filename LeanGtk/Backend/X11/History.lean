import LeanGtk.Backend.X11.Restricted

/-! # X11 initialization and window histories (Plan.md §4.11 C-0, C-1, review/PLAN.md §3a)

The host chooses the callbacks before display discovery. The negotiated
window configuration arrives later. Only a successful launch can supply
the initial machine of a `Windows.History.Run`. The optional IBus socket is
independent of the window program and its runtime mode.
-/

namespace LeanGtk.X11.Multi

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Successful pure starts, indexed by the application profile and whether
the optional input method has a live link. The restricted host does not
install an input method. -/
inductive Opened (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (name data : ByteArray)
    (mode : Runtime.Mode μ) (now : Instant) :
    Option Windows.Restricted.Profile → Bool → State σ μ ε ρ lim → Output μ ε → Prop where
  | ordinary {s out} (ok : start p cfg name data mode now = .ok (s,out)) :
      Opened p cfg name data mode now none false s out
  | inputMethod {address uid timeout s out}
      (ok : startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) :
      Opened p cfg name data mode now none true s out
  | restricted {policy s out}
      (ok : startRestricted policy p cfg name data mode now = .ok (s,out)) :
      Opened p cfg name data mode now (some policy) false s out

/-- At the entrance to display discovery no ledger, application report,
pending transfer or queued application input exists. -/
structure Discovering (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (cfg : Backend.Config μ lim) (mode : Runtime.Mode μ) (now : Instant) (ime : Bool)
    (s : State σ μ ε ρ lim) (out : Output μ ε) : Prop where
  callbacks : Callbacks profile p mode s
  config : s.cfg = cfg
  clock : s.now = now
  runtime : s.runtime = none
  wire : s.session = none
  idle : s.awaiting = false
  queue : s.waiting = []
  reports : out.outputs = #[]
  live : s.closing = false
  input : s.inputRetired = !ime

variable {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
  {cfg : Backend.Config μ lim} {name data : ByteArray} {mode : Runtime.Mode μ}
  {now : Instant} {ime : Bool} {s t : State σ μ ε ρ lim} {out : Output μ ε}

private theorem ordinary_start (ok : start p cfg name data mode now = .ok (s,out)) :
    Discovering none p cfg mode now false s out := by
  have queue := start_empty ok
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,queue,rfl,rfl,rfl⟩)

private theorem link_started {address : DBus.Address} {client : String} {uid : UInt32}
    {timeout : Duration} {link : InputMethod.State lim}
    (ok : InputMethod.start lim address client uid now timeout = .ok link) :
    link.retired = false := by
  simp only [InputMethod.start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- The host's sharing, pacing and latching switches affect neither
the callbacks nor the empty runtime. Sharing is false on restricted runs. -/
theorem Discovering.switches (h : Discovering profile p cfg mode now ime s out)
    (shared paced latched : Bool) :
    Discovering profile p cfg mode now ime (((s.share shared).pace paced).latch latched) out :=
  ⟨h.callbacks,h.config,h.clock,h.runtime,h.wire,h.idle,h.queue,h.reports,h.live,h.input⟩

/-- The ordinary, IBus and restricted initializers all install the exact
history callbacks for their selected mode and program. -/
theorem multi_callbacks_fixed (opened : Opened p cfg name data mode now profile ime s out) :
    Discovering profile p cfg mode now ime s out := by
  cases opened with
  | ordinary ok => exact ordinary_start ok
  | inputMethod ok =>
    have queue := start_ime_empty ok
    simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i link connected
    split at ok <;> try contradiction
    rename_i pair launched
    have h := ordinary_start launched
    cases ok
    refine ⟨h.callbacks,h.config,h.clock,h.runtime,h.wire,h.idle,queue,rfl,h.live,?_⟩
    change (pair.1.closing || link.retired) = false
    rw [h.live,link_started connected]
    rfl
  | restricted ok =>
    obtain ⟨fixed,_,runtime,idle,reports⟩ := startRestricted_profile ok
    simp only [startRestricted,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i launched
    have h := ordinary_start launched
    cases ok
    exact ⟨fixed,h.config,h.clock,runtime,h.wire,idle,h.queue,reports,h.live,h.input⟩

/-- The switches used by the display and desktop paths require both
a host request and a shared memory provider. The restricted connection
uses socket uploads independently of either flag. -/
theorem Opened.host (opened : Opened p cfg name data mode now profile ime s out)
    (requested available paced latched : Bool) :
    let shared := if profile.isSome then false else requested && available
    Discovering profile p cfg mode now ime (((s.share shared).pace paced).latch latched) out :=
  (multi_callbacks_fixed opened).switches _ _ _

/-- The two pure branches used by `XHost.run` once its IBus peer callback
has returned. A connection error uses ordinary display startup. A peer
that connected goes through input method startup and cannot fall back
on a later initialization error. No premise about the IO peer is needed. -/
theorem ibus_callbacks_fixed {φ : Type} (peer : Result (φ × UInt32))
    (address : DBus.Address) (timeout : Duration) (requested available paced latched : Bool)
    (ok : (let shared := fun (x,o) =>
              (((State.share x (requested && available)).pace paced).latch latched,o)
           match peer with
           | .error _ => shared <$> start p cfg name data mode now
           | .ok (_,uid) => shared <$> startWithInputMethod p cfg address uid name data mode now timeout)
           = .ok (t,out)) :
    ∃ initial, Opened p cfg name data mode now none peer.toOption.isSome initial out ∧
      t = ((initial.share (requested && available)).pace paced).latch latched ∧
      Discovering none p cfg mode now peer.toOption.isSome t out := by
  cases peer with
  | error err =>
    cases h : start p cfg name data mode now with
    | error e => simp only [h] at ok; cases ok
    | ok pair =>
      obtain ⟨initial,o⟩ := pair
      simp only [h] at ok
      cases ok
      exact ⟨initial,.ordinary h,rfl,(ordinary_start h).switches _ _ _⟩
  | ok pair =>
    obtain ⟨socket,uid⟩ := pair
    cases h : startWithInputMethod p cfg address uid name data mode now timeout with
    | error e => simp only [h] at ok; cases ok
    | ok pair =>
      obtain ⟨initial,o⟩ := pair
      simp only [h] at ok
      cases ok
      exact ⟨initial,.inputMethod h,rfl,(multi_callbacks_fixed (.inputMethod h)).switches _ _ _⟩

/-- The callbacks are fixed immediately after admission, before any work. -/
theorem Callbacks.admitted {i : Input μ ρ} (h : Callbacks profile p mode s) (ok : Admitted s i t) :
    Callbacks profile p mode t := h.congr (admitted_bindings ok)

/-- The same program survives every individual iteration, even a final
one that stops the loop or a prefix of a turn that fails later. -/
theorem Callbacks.iteration {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (h : Callbacks profile p mode b.1) (ok : Multi.iteration b = .ok r) :
    Callbacks profile p mode r.value.1 := h.congr (iteration_bindings ok)

/-- Every reachable batch, with no success assumption on the whole step. -/
theorem Callbacks.before {i : Input μ ρ} {b : Batch σ μ ε ρ lim}
    (h : Callbacks profile p mode s) (pre : Before s i b) :
    Callbacks profile p mode b.1 := by
  induction pre with
  | start got => exact h.admitted got
  | more _ call ih => exact ih.iteration call

/-- Arbitrarily many successful turns preserve all three installed functions. -/
theorem Callbacks.turns {reports : List (Windows.Output μ ε)}
    (h : Callbacks profile p mode s) (run : Turns s reports t) : Callbacks profile p mode t := by
  induction run with
  | refl => exact h
  | step _ ok ih => exact ih.congr (step_bindings ok)

end LeanGtk.X11.Multi

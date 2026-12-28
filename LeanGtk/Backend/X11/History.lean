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


/-! ## Composing a budget with its actual installation -/

namespace Installation

open Windows.History

/-- Until display negotiation and launch complete there is no runtime
configuration and no history. Thereafter the configuration stays fixed.
The machine index is the exact runtime field, including after shutdown. -/
inductive Recorded (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) : Option (Runtime.Config μ lim) →
    Option (Windows.Machine σ μ ε ρ lim) → List (Entry σ μ ε ρ lim) → Prop where
  | empty : Recorded profile p mode none none []
  | running {settings m entries} : Run profile p settings mode true m entries →
      Recorded profile p mode (some settings) (some m) entries

variable {settings : Runtime.Config μ lim} {m : Windows.Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)} {report : Windows.Output μ ε}
  {negotiated : Option (Runtime.Config μ lim)}

/-- Record the discard itself, even if the slot was already empty. Neither
the raw budget result nor its report is overwritten by this host action. -/
def afterInstall (clear : Bool) (m : Windows.Machine σ μ ε ρ lim)
    (entries : List (Entry σ μ ε ρ lim)) : List (Entry σ μ ε ρ lim) :=
  if clear then entries ++ [⟨some m,.host .discard,retained true m⟩] else entries

/-- The optional discard is a legal host transition on the returned
machine. No change to its activation state is allowed. -/
theorem retain_run (run : Run profile p settings mode true m entries) (clear : Bool) :
    Run profile p settings mode true (retained clear m) (afterInstall clear m entries) := by
  cases clear
  · exact run
  · exact run.host .discard

/-- Apply after the raw launch, advance or resume. A backend refusal may
augment a report before installation. The original output remains in
the history and the exit condition is taken from the actual commit. -/
theorem multi_commit_history (ok : Committed s m report t)
    (run : Run profile p settings mode true m entries) :
    Installed s m report t ∧ Recorded profile p mode (some settings) t.runtime
      (afterInstall report.exit.isSome m entries) := by
  have installed := commit ok
  refine ⟨installed,?_⟩
  rw [installed.runtime]
  exact .running (retain_run run _)

/-- Stop before launch adds no entry. A running application retains all
prior entries followed by an exact slot discard. -/
theorem multi_stop_history {lost : Bool} (ok : Stopped s lost t)
    (prior : Recorded profile p mode negotiated s.runtime entries) :
    Recorded profile p mode negotiated t.runtime
      (s.runtime.elim entries fun rt => afterInstall true rt entries) := by
  rw [(stop ok).1]
  generalize s.runtime = rt at prior ⊢
  cases prior with
  | empty => exact .empty
  | running run => exact .running (retain_run run true)

/-- A successful shutdown iteration closes through the session API and
cannot change the machine, negotiated configuration, history or reports. -/
theorem multi_finish_history {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (kind : ShuttingDown b.1) (ok : iteration b = .ok r)
    (prior : Recorded profile p mode negotiated b.1.runtime entries) :
    Recorded profile p mode negotiated r.value.1.runtime entries ∧
    ∃ wire next, b.1.session = some wire ∧ wire.close = .ok next ∧
      r = .yield ({b.1 with session := some next},b.2) := by
  rw [multi_shutdown_history b kind] at ok
  split at ok <;> try contradiction
  rename_i t closed
  cases ok
  obtain ⟨_,same,wire,next,present,call,rfl⟩ := finish closed
  exact ⟨prior,wire,next,present,call,rfl⟩

end Installation
end LeanGtk.X11.Multi

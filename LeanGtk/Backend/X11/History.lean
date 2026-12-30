import LeanGtk.Backend.X11.Restricted
import LeanGtk.App.HistoryLedger
import LeanGtk.App.HistoryIssue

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
  deaf : s.monitor = none

variable {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
  {cfg : Backend.Config μ lim} {name data : ByteArray} {mode : Runtime.Mode μ}
  {now : Instant} {ime : Bool} {s t : State σ μ ε ρ lim} {out : Output μ ε}

private theorem ordinary_start (ok : start p cfg name data mode now = .ok (s,out)) :
    Discovering none p cfg mode now false s out := by
  have queue := start_empty ok
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,queue,rfl,rfl,rfl,rfl⟩)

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
  ⟨h.callbacks,h.config,h.clock,h.runtime,h.wire,h.idle,h.queue,h.reports,h.live,h.input,h.deaf⟩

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
    refine ⟨h.callbacks,h.config,h.clock,h.runtime,h.wire,h.idle,queue,rfl,h.live,?_,h.deaf⟩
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
    exact ⟨fixed,h.config,h.clock,runtime,h.wire,idle,h.queue,reports,h.live,h.input,h.deaf⟩

/-- The switches used by the display and desktop paths require both
a host request and a shared memory provider. The restricted connection
uses socket uploads independently of either flag. -/
theorem Opened.host (opened : Opened p cfg name data mode now profile ime s out)
    (requested available paced latched : Bool) :
    let shared := if profile.isSome then false else requested && available
    Discovering profile p cfg mode now ime (((s.share shared).pace paced).latch latched) out :=
  (multi_callbacks_fixed opened).switches _ _ _

/-- The callbacks of any program, profile and mode keep an occupied slot. -/
theorem ClaimSlot.retaining (h : Callbacks profile p mode s) : ClaimSlot.Retaining s := by
  constructor
  · intro m x full
    have eq : s.bindings.2.2.2 m = _root_.LeanGtk.Windows.History.proceed profile p m mode := h.proceed m
    rw [eq]
    apply (_root_.LeanGtk.Windows.History.proceed_release profile mode p m).retained
    rw [(_root_.LeanGtk.Windows.History.stage_channels profile mode p m).2]
    exact full
  · intro m i t out x full call
    have eq : s.bindings.1 m i = _root_.LeanGtk.Windows.History.advance profile p m i mode := h.advance m i
    rw [eq] at call
    obtain ⟨_,_,_,slot,released⟩ := _root_.LeanGtk.Windows.History.advance_release call
    exact released.retained x (slot.trans full)

/-- The first batch is the connection setup. It has no claim, none was withdrawn, and the switches
of the host mark none. -/
theorem Opened.unclaimed (opened : Opened p cfg name data mode now profile ime s out)
    (shared paced latched : Bool) :
    ClaimSlot.Unclaimed (((s.share shared).pace paced).latch latched) out := by
  cases opened with
  | ordinary ok => exact (ClaimSlot.start_unclaimed ok).switches _ _ _
  | inputMethod ok => exact (ClaimSlot.start_ime_unclaimed ok).switches _ _ _
  | restricted ok => exact (ClaimSlot.start_restricted_unclaimed ok).switches _ _ _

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

/-- No run of an ordinary or class-only host has a clipboard scope. -/
theorem unscoped {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {mode : Runtime.Mode μ} {settings : Runtime.Config μ lim} {serialize : Bool}
    {m : Windows.Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}
    (run : Run profile p settings mode serialize m entries) : m.scope = none := by
  have turn (m : Windows.Machine σ μ ε ρ lim) : (proceed profile p m mode).1.scope = m.scope := by
    cases profile with
    | none => exact (resume_scope p m mode).1
    | some policy => exact (resume_scope p m mode).2 policy
  induction run with
  | start ok =>
    rw [launch_seed] at ok
    cases first : seed p settings serialize with
    | error => rw [first] at ok; contradiction
    | ok initial =>
      rw [first] at ok
      have eq := congrArg Prod.fst (Except.ok.inj ok)
      exact (congrArg Windows.Machine.scope eq).symm.trans ((turn initial).trans (seed_scope first))
  | step _ ok ih =>
    obtain ⟨_,middle,errors,report,accepted,done,_⟩ := advance_accepted ok
    have eq := congrArg Prod.fst done
    exact (congrArg Windows.Machine.scope eq).symm.trans
      ((turn middle).trans ((host_scope.2.2.2 _ _ accepted).trans ih))
  | resume _ ok ih =>
    have eq := congrArg Prod.fst ok
    exact (congrArg Windows.Machine.scope eq).symm.trans ((turn _).trans ih)
  | host _ change ih =>
    refine Eq.trans ?_ ih
    cases change with
    | clipboard h => exact host_scope.1 _ _ h
    | paste h => exact host_scope.2.1 _ _ h
    | drop h => exact host_scope.2.2.1 _ _ h
    | drive | interrupt | discard => rfl
  | rejected _ _ ih => exact ih

/-- So the scoped branch of the driver belongs to scoped launches alone. -/
theorem Recorded.not_granting {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {mode : Runtime.Mode μ} {before : Option (Runtime.Config μ lim)} {s : State σ μ ε ρ lim}
    {entries : List (Entry σ μ ε ρ lim)} (h : Recorded profile p mode before s.runtime entries) :
    ¬ s.granting := by
  intro kind
  obtain ⟨_,m,_,_,_,live,_,_,opened,_⟩ := SlotTransfer.granting kind
  rw [live] at h
  cases h with
  | running run => rw [unscoped run] at opened; contradiction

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


/-! ## Counting successful launches and identifying the first report -/

variable {b last : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {n : Nat} {xs : List (Edge σ μ ε ρ lim)} {i : Input μ ρ}
  {reports : List (Windows.Output μ ε)}

/-- All actual iterations of a sequence of successful turns. No runtime
log is kept. The individual step witnesses retain their inputs and outputs. -/
inductive Execution : State σ μ ε ρ lim → List (Windows.Output μ ε) →
    List (Edge σ μ ε ρ lim) → State σ μ ε ρ lim → Prop where
  | empty (s : State σ μ ε ρ lim) : Execution s [] [] s
  | more {s t u : State σ μ ε ρ lim} {reports xs i ys out : _} : Execution s reports xs t → Trace t i ys u out →
      Execution s (reports ++ out.outputs.toList) (xs ++ ys) u

theorem execution_of_turns (run : Turns s reports t) : ∃ xs, Execution s reports xs t := by
  induction run with
  | refl => exact ⟨[],.empty _⟩
  | step _ ok ih =>
    obtain ⟨_,before⟩ := ih
    obtain ⟨_,trace⟩ := step_trace ok
    exact ⟨_,.more before trace⟩

/-- Count selections of the actual launch branch, even on immediate exit. -/
def launches (xs : List (Edge σ μ ε ρ lim)) : Nat := xs.countP fun e => launchFlag e.1.1

private theorem count_cons (e : Edge σ μ ε ρ lim) (xs : List (Edge σ μ ε ρ lim)) :
    launches (e :: xs) = (launchFlag e.1.1).toNat + launches xs := by
  unfold launches
  rw [List.countP_cons,Nat.add_comm]
  cases launchFlag e.1.1 <;> rfl

private theorem count_loop (run : Iterations n b xs last) :
    last.1.runtime.isSome.toNat = b.1.runtime.isSome.toNat + launches xs := by
  induction run with
  | empty => rfl
  | stop ok =>
    rw [count_cons]
    exact iteration_count ok
  | more ok _ ih =>
    rw [ih,count_cons,← Nat.add_assoc]
    exact congrArg (· + _) (iteration_count ok)

private theorem count_trace (trace : Trace s i xs t out) :
    t.runtime.isSome.toNat = s.runtime.isSome.toNat + launches xs := by
  obtain ⟨_,_,got,_,loop,done⟩ := trace
  have same := admission_presence got
  rw [(complete_presence done).1,count_loop loop]
  have eq : _ := Bool.eq_iff_iff.mpr
    (Option.isSome_iff_ne_none.trans ((not_congr same).trans Option.isSome_iff_ne_none.symm))
  exact congrArg (fun flag : Bool => flag.toNat + launches xs) eq

/-- Any successful extension of a launched state contains zero launches. -/
theorem Execution.count (run : Execution s reports xs t) :
    t.runtime.isSome.toNat = s.runtime.isSome.toNat + launches xs := by
  induction run with
  | empty => rfl
  | more _ trace ih =>
    rw [count_trace trace,ih,Nat.add_assoc]
    simp only [launches,List.countP_append]

/-- Discovery can continue for any number of turns without launching.
Every run ending with an application, including a stopped one, launched
exactly once. This covers both profiles and both IBus startup paths. -/
theorem launch_once (opened : Opened p cfg name data mode now profile ime s out)
    (shared paced latched : Bool)
    (run : Execution (((s.share shared).pace paced).latch latched) reports xs t) :
    launches xs = t.runtime.isSome.toNat ∧ launches xs ≤ 1 := by
  have h := run.count
  rw [((multi_callbacks_fixed opened).switches shared paced latched).runtime] at h
  simp only [Option.isSome_none,Bool.toNat_false,Nat.zero_add] at h
  exact ⟨h.symm,h ▸ Bool.toNat_le _⟩

private theorem loop_empty (run : Iterations n b xs last) (empty : last.1.runtime = none) :
    b.1.runtime = none ∧ last.2.2.1 = b.2.2.1 := by
  induction run with
  | empty => exact ⟨empty,rfl⟩
  | stop ok =>
    have k := no_prior ok empty
    exact ⟨k.1,k.2.1⟩
  | more ok _ ih =>
    obtain ⟨old,same⟩ := ih empty
    have k := no_prior ok old
    exact ⟨k.1,same.trans k.2.1⟩

private theorem turns_empty (run : Turns s reports t) (empty : t.runtime = none) :
    reports = [] := by
  induction run with
  | refl => rfl
  | step _ ok ih =>
    obtain ⟨_,_,_,got,_,loop,done⟩ := step_trace ok
    obtain ⟨same,output⟩ := complete_presence done
    obtain ⟨old,quiet⟩ := loop_empty loop (same.symm.trans empty)
    rw [ih ((admission_presence got).mp old),output,quiet]
    rfl

private theorem before_empty (pre : Before s i b) (empty : b.1.runtime = none) :
    s.runtime = none ∧ b.2.2.1 = #[] := by
  induction pre with
  | start got => exact ⟨(admission_presence got).mp empty,rfl⟩
  | more _ ok ih =>
    have k := no_prior ok empty
    obtain ⟨old,quiet⟩ := ih k.1
    exact ⟨old,k.2.1.trans quiet⟩

/-- No empty placeholder reports precede the launch report, including
in the same quantum. This does not require a successful end of turn. -/
theorem before_launch (run : Turns s reports t) (pre : Before t i b) (kind : Launching b.1) :
    reports = [] ∧ b.2.2.1 = #[] := by
  obtain ⟨old,quiet⟩ := before_empty pre (launch_ready kind).1
  exact ⟨turns_empty run old,quiet⟩


/-- The successful launch retains the raw start budget followed by any
exit discard, and appends just the disclosed report to the current batch. -/
def Launched (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim))
    (report : Windows.Output μ ε) : Prop :=
  ∃ wire settings m next, b.1.session = some wire ∧ negotiatedConfig b.1 wire = .ok settings ∧
    launch profile p settings mode true = .ok (m,report) ∧
    Committed (prepared b.1 wire settings) m report next ∧
    Installed (prepared b.1 wire settings) m report next ∧
    Recorded profile p mode (some settings) next.runtime
      (afterInstall report.exit.isSome m [⟨none,.start report,m⟩]) ∧
    r = .yield (next,b.2.1,b.2.2.1.push (disclosed report),b.2.2.2)

/-- Local form for induction over the scheduler. Both ordinary and
restricted launch use serialization from the very first budget. -/
theorem launch_recorded (callbacks : Callbacks profile p mode b.1) (kind : Launching b.1)
    (ok : iteration b = .ok r) : ∃ report, Launched profile p mode b r report := by
  obtain ⟨_,_,_,wire,session,_⟩ := launch_ready kind
  obtain ⟨settings,m,report,next,config,call,done,result⟩ := launch_ok kind session ok
  rw [callbacks.launch] at call
  obtain ⟨installed,history⟩ := multi_commit_history done (.start call)
  exact ⟨report,wire,settings,m,next,session,config,call,done,installed,history,result⟩

/-- At every admitted prefix after actual initialization and host switches
there are no earlier reports at launch. Successful installation records the
first budget even before a later error in this turn. A failed attempt has a
specific source and supplies no replacement batch. -/
theorem multi_launch_history (opened : Opened p cfg name data mode now profile ime s out)
    (shared paced latched : Bool)
    (run : Turns (((s.share shared).pace paced).latch latched) reports t)
    (pre : Before t i b) (kind : Launching b.1) :
    reports = [] ∧ b.2.2.1 = #[] ∧ b.1.runtime = none ∧
    (∀ r, iteration b = .ok r → ∃ report, Launched profile p mode b r report ∧
      r.value.2.2.1 = #[disclosed report]) ∧
    (∀ e, iteration b = .error e → ∃ wire, b.1.session = some wire ∧
      LaunchFailure b.1 wire (fun settings => launch profile p settings mode true) e) := by
  have start := ((multi_callbacks_fixed opened).switches shared paced latched).callbacks
  have fixed := (start.turns run).before pre
  obtain ⟨prior,quiet⟩ := before_launch run pre kind
  obtain ⟨empty,_,_,wire,session,_⟩ := launch_ready kind
  refine ⟨prior,quiet,empty,?_,?_⟩
  · intro r ok
    obtain ⟨report,history⟩ := launch_recorded fixed kind ok
    refine ⟨report,history,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := history
    simp [quiet]
  · intro e failed
    have why := launch_failed kind session failed
    rw [fixed] at why
    exact ⟨wire,session,why⟩

private theorem loop_reports (run : Iterations n b xs last) :
    ∃ rest, last.2.2.1.toList = b.2.2.1.toList ++ rest := by
  induction run with
  | empty => exact ⟨[],(List.append_nil _).symm⟩
  | stop ok => exact iteration_reports ok
  | more ok _ ih =>
    obtain ⟨first,h⟩ := iteration_reports ok
    obtain ⟨rest,k⟩ := ih
    exact ⟨first ++ rest,k.trans ((congrArg (· ++ rest) h).trans (List.append_assoc ..))⟩

private theorem after_edge {edge : Edge σ μ ε ρ lim} (run : Iterations n b xs last)
    (mem : edge ∈ xs) :
    ∃ rest, last.2.2.1.toList = edge.2.value.2.2.1.toList ++ rest := by
  induction run with
  | empty => simp at mem
  | stop =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨[],(List.append_nil _).symm⟩
  | more _ tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact loop_reports tail
    · exact ih later

/-- Only on a successful turn does the host receive the accumulated
reports. The launch report is first, even if other budgets ran later. -/
theorem launch_first_output {edge : Edge σ μ ε ρ lim} (callbacks : Callbacks profile p mode s)
    (trace : Trace s i xs t out) (mem : edge ∈ xs) (kind : Launching edge.1.1) :
    ∃ report rest, Launched profile p mode edge.1 edge.2 report ∧
      out.outputs.toList = disclosed report :: rest := by
  obtain ⟨_,_,got,_,loop,done⟩ := trace
  have pre := loop.before (.start got) mem
  obtain ⟨_,quiet⟩ := before_empty pre (launch_ready kind).1
  obtain ⟨report,history⟩ := launch_recorded (callbacks.before pre) kind (loop.member mem).1
  obtain ⟨rest,tail⟩ := after_edge loop mem
  refine ⟨report,rest,history,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := history
  rw [(complete_presence done).2,tail,eq]
  simp [quiet]

/-- Forget the intermediate edges to recover the ordinary turn relation. -/
theorem Execution.turns (run : Execution s reports xs t) : Turns s reports t := by
  induction run with
  | empty => exact .refl _
  | more _ trace ih => exact .step ih trace.1

/-- A launch anywhere in a finite execution supplies the first report
of that entire execution, including any later continuation turns. -/
theorem Execution.first {edge : Edge σ μ ε ρ lim} (run : Execution s reports xs t)
    (callbacks : Callbacks profile p mode s) (mem : edge ∈ xs) (kind : Launching edge.1.1) :
    ∃ report rest, Launched profile p mode edge.1 edge.2 report ∧ reports = disclosed report :: rest := by
  induction run with
  | empty => simp at mem
  | more earlier trace ih =>
    rcases List.mem_append.mp mem with prior | now
    · obtain ⟨report,rest,history,rfl⟩ := ih prior
      exact ⟨report,_,history,rfl⟩
    · obtain ⟨report,rest,history,first⟩ :=
        launch_first_output (callbacks.turns earlier.turns) trace now kind
      obtain ⟨_,_,got,_,loop,_⟩ := trace
      have pre := loop.before (.start got) now
      rw [(before_launch earlier.turns pre kind).1,List.nil_append]
      exact ⟨report,rest,history,first⟩

/-- Recover the unique launch and its actual history from a runtime in
the endpoint of ordinary Turns. No launch or trace witness is assumed. -/
theorem running_launch (opened : Opened p cfg name data mode now profile ime s out)
    (shared paced latched : Bool)
    (run : Turns (((s.share shared).pace paced).latch latched) reports t)
    (live : t.runtime ≠ none) :
    ∃ xs, Execution (((s.share shared).pace paced).latch latched) reports xs t ∧
      launches xs = 1 ∧ ∃ edge ∈ xs, Launching edge.1.1 ∧
        ∃ report rest, Launched profile p mode edge.1 edge.2 report ∧
          reports = disclosed report :: rest := by
  obtain ⟨xs,trace⟩ := execution_of_turns run
  have count := (launch_once opened shared paced latched trace).1
  rw [Option.isSome_iff_ne_none.mpr live] at count
  refine ⟨xs,trace,count,?_⟩
  have pos : 0 < launches xs := by rw [count]; decide
  obtain ⟨edge,mem,flag⟩ := List.countP_pos_iff.mp pos
  have kind := launchFlag_iff.mp flag
  have first := ((multi_callbacks_fixed opened).switches shared paced latched).callbacks
  exact ⟨edge,mem,kind,trace.first first mem kind⟩

end Installation

/-! ## The host frame clock and the application clock -/

namespace Pacing

open Windows.History Installation

variable {settings : Runtime.Config μ lim} {m next : Windows.Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)} {negotiated : Option (Runtime.Config μ lim)}
  {drive : Option Scheduler.Drive} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- Control work such as relinking, hearing a notice or arming a frame
does not create a host entry. Every stored machine field stays intact. -/
theorem Control.recorded (control : Control s t)
    (prior : Recorded profile p mode negotiated s.runtime entries) :
    Recorded profile p mode negotiated t.runtime entries := by
  rw [control.runtime]
  exact prior

/-- A clock sample changes transport time and may schedule work. It
does not apply an input to the machine during admission. -/
theorem multi_sample_history {time : Instant} (ok : Admitted s (.clock time) t)
    (prior : Recorded profile p mode negotiated s.runtime entries) :
    Sample s time t ∧ Recorded profile p mode negotiated t.runtime entries := by
  have h := sample ok
  exact ⟨h,by rw [h.runtime]; exact prior⟩

/-- Only an actual selection by the frame clock gets a host entry. -/
def afterDrive (entries : List (Entry σ μ ε ρ lim)) (m next : Windows.Machine σ μ ε ρ lim)
    (drive : Option Scheduler.Drive) : List (Entry σ μ ε ρ lim) :=
  match drive with
  | none => entries
  | some d => entries ++ [⟨some m,.host (.drive d),next⟩]

/-- The drive handed to a budget does not modify the global clock,
reservations, pending commands or an owner's activation state. -/
theorem Driven.keeps (edit : Driven m next drive) :
    next.state = m.state ∧ next.clipboard = m.clipboard ∧ next.waiting = m.waiting ∧
      ∀ owner, ledger? next owner = ledger? m owner := by
  cases drive with
  | none =>
    change next = m at edit
    subst next
    exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | some d =>
    change Between m (.drive d) next at edit
    cases edit
    exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem Driven.run (edit : Driven m next drive)
    (prior : Run profile p settings mode true m entries) :
    Run profile p settings mode true next (afterDrive entries m next drive) := by
  cases drive with
  | none =>
    change next = m at edit
    subst next
    exact prior
  | some d => exact prior.host edit

/-- An ordinary clock carries its original timestamp, which can precede
the latest admission. Native observation can update the IME. Neither
operation changes the stored application. Only the argument to the
upcoming budget can receive a new drive. The supplied machine can already
include the interruption of a skipped pointer sequence. -/
theorem multi_drive_history (s : State σ μ ε ρ lim) (i : Windows.Input μ ρ)
    (prior : Run profile p settings mode true m entries) :
    let (host,rt) := observed s m i
    Control s host ∧ Driven m rt (source s i) ∧
      Run profile p settings mode true rt (afterDrive entries m rt (source s i)) := by
  obtain ⟨control,edit⟩ := observe s m i
  exact ⟨control,edit,edit.run prior⟩

/-- When a waiting IME key defers a clock sample, the priority budget
uses elapsed time at service. The frame drive, the application input and
a possible exit discard have distinct stages. -/
theorem priority_history (callbacks : Callbacks profile p mode b.1)
    (prior : Run profile p settings mode true m entries) (kind : Priority b.1 m)
    (ok : iteration b = .ok r) :
    let time := b.1.now - b.1.epoch
    let (host,rt) := b.1.timed m time
    let before := afterDrive entries m rt (source b.1 (.clock time))
    Driven m rt (source b.1 (.clock time)) ∧
      ∃ next report final, advance profile p rt (.clock time) mode = .ok (next,report) ∧
        Committed (clearTick host) next report final ∧ Installed (clearTick host) next report final ∧
        Recorded profile p mode (some settings) final.runtime
          (afterInstall report.exit.isSome next (before ++ [⟨some rt,.step (.clock time) report,next⟩])) ∧
        r = .yield (final,b.2.1,b.2.2.1.push (disclosed report),b.2.2.2) := by
  have edit := (timed b.1 m (b.1.now - b.1.epoch)).2.1
  obtain ⟨next,report,final,call,committed,result⟩ := priority_ok kind ok
  rw [callbacks] at call
  obtain ⟨installed,history⟩ := multi_commit_history committed ((edit.run prior).step call)
  exact ⟨edit,next,report,final,call,committed,installed,history,result⟩

/-- The raw attempt is part of the logical history. The caller still
receives only the error, with no returned batch or replacement machine. -/
theorem priority_failure_history {e : Error} (callbacks : Callbacks profile p mode b.1)
    (prior : Run profile p settings mode true m entries) (kind : Priority b.1 m)
    (failed : iteration b = .error e) :
    let time := b.1.now - b.1.epoch
    let (host,rt) := b.1.timed m time
    let before := afterDrive entries m rt (source b.1 (.clock time))
    (advance profile p rt (.clock time) mode = .error e ∧
      Run profile p settings mode true rt
        (before ++ [⟨some rt,.rejected (.input (.clock time) e),rt⟩])) ∨
    ∃ next report, advance profile p rt (.clock time) mode = .ok (next,report) ∧
      Run profile p settings mode true next (before ++ [⟨some rt,.step (.clock time) report,next⟩]) ∧
      ∀ t, ¬ Committed (clearTick host) next report t := by
  have ready := (timed b.1 m (b.1.now - b.1.epoch)).2.1.run prior
  have why := priority_failed kind failed
  rw [callbacks] at why
  rcases why with rejected | ⟨next,report,call,_,absent⟩
  · exact .inl ⟨rejected,ready.rejected (.input rejected)⟩
  · exact .inr ⟨next,report,call,ready.step call,absent⟩

end Pacing

/-! ## Admission before the application receives a deferred input -/

namespace Admission

open Installation Windows.History

variable {i : Input μ ρ} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {entries : List (Entry σ μ ε ρ lim)} {negotiated : Option (Runtime.Config μ lim)}

/-- A terminal connection clears the clipboard slot, if a machine
exists. An ordinary input changes no machine field or entry. -/
def afterInput (s : State σ μ ε ρ lim) (entries : List (Entry σ μ ε ρ lim)) (stopped : Bool) :=
  if stopped then s.runtime.elim entries fun m => afterInstall true m entries else entries

/-- The wire reader may already have heard a refresh notice or consumed
a packet before discovering the disconnect. These edits do not touch the
application. Compose the exact stop on this intermediate state. -/
theorem Effect.recorded {stopped : Bool} (effect : Effect s t stopped)
    (prior : Recorded profile p mode negotiated s.runtime entries) :
    Recorded profile p mode negotiated t.runtime (afterInput s entries stopped) := by
  cases stopped with
  | false =>
    change t.runtime = s.runtime at effect
    rw [effect]
    exact prior
  | true =>
    obtain ⟨ready,lost,same,stop⟩ := effect
    have kept : Recorded profile p mode negotiated ready.runtime entries := by rw [same]; exact prior
    have done := multi_stop_history stop kept
    rw [same] at done
    exact done

/-- The only host input which calls stop. -/
def disconnects (i : Input μ ρ) : Bool := i matches .disconnected

/-- Every host input before transport work. Disconnect is the only
admission that can change the machine. In particular, a new clock,
service reply, display buffer or IME input cannot issue an activation. -/
theorem multi_admission_history (ok : Admitted s i t)
    (prior : Recorded profile p mode negotiated s.runtime entries) :
    Accepted s t i ∧ Recorded profile p mode negotiated t.runtime
      (afterInput s entries (disconnects i)) := by
  refine ⟨accepted ok,?_⟩
  cases i
  case disconnected => exact multi_stop_history (Installation.disconnected ok) prior
  all_goals
    have same : t.runtime = s.runtime := machine ok
    rw [same]
    exact prior

/-- Include the outer grab, pump and pending-IME checks. A failure after
successful admission can still have a nonempty prefix of iterations. -/
theorem enter_history (ok : enter s i = .ok t)
    (prior : Recorded profile p mode negotiated s.runtime entries) :
    Accepted s t i ∧ Recorded profile p mode negotiated t.runtime
      (afterInput s entries (disconnects i)) :=
  multi_admission_history (entered ok) prior

/-- A filter, wait, IME pump or committed read never creates a report.
A failed speculative read runs an actual budget against the original
machine instead. Its result must go through the budget history rule. -/
theorem multi_deferred_history (kind : InputWork b.1) (ok : iteration b = .ok r)
    (prior : Recorded profile p mode negotiated b.1.runtime entries) :
    (∃ stopped, Deferred b.1 r.value.1 stopped ∧ r.value.2 = b.2 ∧
      Recorded profile p mode negotiated r.value.1.runtime (afterInput b.1 entries stopped)) ∨
    (Retry b r ∧ ∃ next report, Budget b.1 next report ∧
      r = .yield (next,b.2.1,b.2.2.1.push (disclosed report),b.2.2.2)) := by
  rcases deferred kind ok with ⟨stopped,path,same⟩ | fallback
  · exact .inl ⟨stopped,path,same,path.machine.recorded prior⟩
  · refine .inr ⟨fallback,?_⟩
    obtain ⟨_,_,_,_,_,call,result⟩ := fallback
    exact ⟨_,_,call,result⟩

end Admission

/-! ## Ordinary queued inputs, including latched pointer samples -/

namespace Taking

open Windows.History Installation Pacing

variable {settings : Runtime.Config μ lim} {m : Windows.Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)} {x : Taken μ ρ}
  {skipped : List (Windows.Input μ ρ)} {report : Windows.Output μ ε} {e : Error}

/-- Interrupt the selected owner only when samples were replaced. This
is a logical host entry before the selected input reaches the runtime. -/
def afterSkip (entries : List (Entry σ μ ε ρ lim)) (m : Windows.Machine σ μ ε ρ lim)
    (x : Taken μ ρ) : List (Entry σ μ ε ρ lim) :=
  if x.skipped = 0 then entries else
    match recipient x.input with
    | none => entries
    | some o => entries ++ [⟨some m,.host (.interrupt o),x.start m⟩]

/-- The original owner ledger and global serial survive the exact
interruption. None of the skipped events gets an application stage. -/
theorem Selected.run (picked : Selected s m x skipped)
    (prior : Run profile p settings mode true m entries) :
    Run profile p settings mode true (x.start m) (afterSkip entries m x) ∧
    (x.start m).state.serial = m.state.serial ∧
    ∀ o, ledger? (x.start m) o = ledger? m o := by
  rcases picked.interrupt with ⟨empty,same⟩ | ⟨ne,o,_,_,_,who,_,_,edit,_,ledgers⟩
  · have zero := picked.count
    rw [empty,List.length_nil] at zero
    rw [same,afterSkip,ite_eq_left zero.symm]
    exact ⟨prior,rfl,fun _ => rfl⟩
  · have nonzero : x.skipped ≠ 0 :=
      fun h => ne (List.eq_nil_of_length_eq_zero (picked.count.trans h))
    rw [afterSkip,ite_eq_right nonzero,who]
    exact ⟨prior.host edit,edit.keeps.1,ledgers⟩

/-- A press that was made before the rest of its target was over starts that rest anew. This is one more
logical host entry before the input. -/
def afterLate (entries : List (Entry σ μ ε ρ lim)) (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (x : Taken μ ρ) : List (Entry σ μ ε ρ lim) :=
  match (x.start m).late s.monitor x.input with
  | none => entries
  | some o => entries ++ [⟨some (x.start m),.host (.interrupt o),s.started x m⟩]

/-- The machine that gets the input has a history, with the serial and the ledgers of the installed one. -/
theorem Selected.begun (picked : Selected s m x skipped)
    (prior : Run profile p settings mode true m entries) :
    Run profile p settings mode true (s.started x m) (afterLate (afterSkip entries m x) s m x) ∧
    (s.started x m).state.serial = m.state.serial ∧
    ∀ o, ledger? (s.started x m) o = ledger? m o := by
  obtain ⟨first,serial,same⟩ := picked.run prior
  unfold afterLate
  split
  · rename_i none_
    have eq : s.started x m = x.start m := by
      unfold State.started Windows.Machine.restrain
      rw [none_]
    rw [eq]
    exact ⟨first,serial,same⟩
  · rename_i o late
    have edit : Between (x.start m) (.interrupt o) (s.started x m) := Windows.Machine.restrain_between late
    exact ⟨first.host edit,edit.keeps.1.trans serial,fun q => (edit.keeps.2.2.2 q).trans (same q)⟩

/-- The actual history prefix before the callback. First interrupt,
then observe, using the original input, including its timestamp. -/
def beforeDelivery (entries : List (Entry σ μ ε ρ lim)) (s : State σ μ ε ρ lim)
    (m : Windows.Machine σ μ ε ρ lim) (x : Taken μ ρ) :=
  let queued := consumed s x
  let rt := (observed queued (s.started x m) x.input).2
  afterDrive (afterLate (afterSkip entries m x) s m x) (s.started x m) rt (source queued x.input)

theorem Selected.ready (picked : Selected s m x skipped)
    (callbacks : Callbacks profile p mode s) (prior : Run profile p settings mode true m entries) :
    let (host,rt) := observed (consumed s x) (s.started x m) x.input
    Callbacks profile p mode host ∧ Run profile p settings mode true rt (beforeDelivery entries s m x) ∧
      rt.state.serial = m.state.serial ∧ ∀ o, ledger? rt o = ledger? m o := by
  obtain ⟨first,serial,same⟩ := picked.begun prior
  obtain ⟨control,drive,ready⟩ := multi_drive_history (consumed s x) x.input first
  have kept := drive.keeps
  exact ⟨callbacks.congr (control.bindings.trans (consumed_bindings ..)),ready,
    (congrArg (·.serial) kept.1).trans serial,fun o => (kept.2.2.2 o).trans (same o)⟩

/-- A successful ordinary call either drops the stale head without
issuing any application operation or performs exactly one advance on
the actual observed machine. Both paths include the output placeholder
or raw budget result before the host strips frame data. -/
def TakenHistory (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (entries : List (Entry σ μ ε ρ lim)) (x : Taken μ ρ) (skipped : List (Windows.Input μ ρ))
    (t : State σ μ ε ρ lim) (report : Windows.Output μ ε) : Prop :=
  Selected s m x skipped ∧
    ((Stale s m x t report ∧ skipped = [] ∧ x.start m = m ∧
      s.waiting = x.input :: x.rest.flatMap Queued.inputs ∧ t.runtime = s.runtime ∧
      Recorded profile p mode (some settings) t.runtime entries) ∨
    (Current m x ∧
      let (host,rt) := observed (consumed s x) (s.started x m) x.input
      let before := beforeDelivery entries s m x
      ∃ next, advance profile p rt x.input mode = .ok (next,report) ∧
        Committed host next report t ∧ Installed host next report t ∧
        Recorded profile p mode (some settings) t.runtime
          (afterInstall report.exit.isSome next (before ++ [⟨some rt,.step x.input report,next⟩]))))

theorem multi_taken_history (callbacks : Callbacks profile p mode s) (runtime : s.runtime = some m)
    (prior : Run profile p settings mode true m entries) (ok : Ordinary s m t report) :
    ∃ x skipped, TakenHistory profile p settings mode s m entries x skipped t report := by
  obtain ⟨x,skipped,picked,action⟩ := ordinary ok
  refine ⟨x,skipped,picked,?_⟩
  rcases action with stale | ⟨current,next,call,done⟩
  · refine .inl ⟨stale,?_⟩
    obtain ⟨_,to,dead,rfl,rfl⟩ := stale
    obtain ⟨empty,same,queue⟩ := picked.stale to dead
    refine ⟨empty,same,queue,rfl,?_⟩
    change Recorded profile p mode (some settings) s.runtime entries
    rw [runtime]
    exact .running prior
  · obtain ⟨fixed,ready,_⟩ := picked.ready callbacks prior
    rw [fixed] at call
    obtain ⟨installed,recorded⟩ := multi_commit_history done (ready.step call)
    exact .inr ⟨current,next,call,done,installed,recorded⟩

/-- Apply to the real scheduler, including the budget after a failed
lookahead. An empty producer queue gives a synthetic disconnect only
when stopped. No physical input is inferred from this event. -/
theorem OrdinaryAt.history (atRun : OrdinaryAt s m) (callbacks : Callbacks profile p mode s)
    (prior : Run profile p settings mode true m entries) (ok : Admission.Budget s t report) :
    ∃ x skipped, TakenHistory profile p settings mode s m entries x skipped t report ∧
      (s.waiting = [] → Generated s m x skipped) := by
  obtain ⟨x,skipped,history⟩ := multi_taken_history callbacks atRun.machine prior (atRun.budget ok)
  exact ⟨x,skipped,history,atRun.disconnect history.1⟩

/-- The exact stage at which an ordinary budget failed, including
the logical callback trace if selection succeeded. -/
def TakenFailure (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (entries : List (Entry σ μ ε ρ lim)) (e : Error) : Prop :=
    s.take m = .error e ∨ ∃ x skipped, Selected s m x skipped ∧ Current m x ∧
      let (host,rt) := observed (consumed s x) (s.started x m) x.input
      let before := beforeDelivery entries s m x
      (advance profile p rt x.input mode = .error e ∧
        Run profile p settings mode true rt
          (before ++ [⟨some rt,.rejected (.input x.input e),rt⟩])) ∨
      ∃ next report, advance profile p rt x.input mode = .ok (next,report) ∧
        Run profile p settings mode true next (before ++ [⟨some rt,.step x.input report,next⟩]) ∧
        ∀ t, ¬ Committed host next report t

/-- Selection failure never calls the application. Rejected advance
keeps its exact argument. Failure after advance retains the raw logical
budget and supplies no installed state. -/
theorem multi_taken_failure (callbacks : Callbacks profile p mode s)
    (prior : Run profile p settings mode true m entries) (failed : Failed s m e) :
    TakenFailure profile p settings mode s m entries e := by
  rcases ordinary_failed failed with early | ⟨x,skipped,picked,current,why⟩
  · exact .inl early
  refine .inr ⟨x,skipped,picked,current,?_⟩
  obtain ⟨fixed,ready,_⟩ := picked.ready callbacks prior
  dsimp only at why
  change Callbacks profile p mode (observed (consumed s x) (s.started x m) x.input).1 at fixed
  rw [fixed] at why
  rcases why with rejected | ⟨next,report,call,_,absent⟩
  · exact .inl ⟨rejected,ready.rejected (.input rejected)⟩
  · exact .inr ⟨next,report,call,ready.step call,absent⟩

end Taking

/-! ## Budgets that resume a pending window input -/

namespace RuntimeBudget

open Windows.History Installation

variable {m next : Windows.Machine σ μ ε ρ lim} {settings : Runtime.Config μ lim}
  {negotiated : Option (Runtime.Config μ lim)} {entries : List (Entry σ μ ε ρ lim)}
  {report : Windows.Output μ ε} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {e : Error}

/-- Recover the original negotiated settings from the stored machine
history. No new configuration may be chosen for a later budget. -/
theorem recorded_run (prior : Recorded profile p mode negotiated s.runtime entries)
    (live : s.runtime = some m) :
    ∃ settings, negotiated = some settings ∧ Run profile p settings mode true m entries := by
  rw [live] at prior
  cases prior with
  | running run => exact ⟨_,rfl,run⟩

/-- Common input to every successful budget proof, including delivery
after failed lookahead. -/
theorem budget_prior (prior : Recorded profile p mode negotiated s.runtime entries)
    (ok : Admission.Budget s t report) :
    ∃ m settings, s.runtime = some m ∧ negotiated = some settings ∧
      Run profile p settings mode true m entries := by
  obtain ⟨m,live⟩ := budget_runtime ok
  obtain ⟨settings,eq,run⟩ := recorded_run prior live
  exact ⟨m,settings,live,eq,run⟩

/-- Only the actual raw budget contributes a report. A following exit
discard is retained as a separate entry in the window history. -/
def resumeEntries (m next : Windows.Machine σ μ ε ρ lim) (report : Windows.Output μ ε) :
    List (Entry σ μ ε ρ lim) :=
  afterInstall report.exit.isSome next [⟨some m,.resume report,next⟩]

theorem resume_reports (m next : Windows.Machine σ μ ε ρ lim) (report : Windows.Output μ ε) :
    (resumeEntries m next report).filterMap Entry.report? = [report] := by
  unfold resumeEntries afterInstall
  split <;> rfl

/-- A resume consumes the machine as it stood. It accepts no new
host input. Pending inputs can still be served. A refused command stays inside
the exact raw report. Both profiles have the same installation rule. -/
structure Resumed (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (entries : List (Entry σ μ ε ρ lim)) (next : Windows.Machine σ μ ε ρ lim)
    (t : State σ μ ε ρ lim) (report : Windows.Output μ ε) : Prop where
  live : s.runtime = some m
  busy : m.busy = true
  callback : proceed profile p m mode = (next,report)
  raw : Run profile p settings mode true next (entries ++ [⟨some m,.resume report,next⟩])
  call : Committed s next report t
  installed : Installed s next report t
  continuation : Continuation s report t
  history : Recorded profile p mode (some settings) t.runtime
    (entries ++ resumeEntries m next report)

theorem multi_resume_history (callbacks : Callbacks profile p mode s)
    (prior : Run profile p settings mode true m entries)
    (live : s.runtime = some m) (busy : m.busy = true) (ok : Admission.Budget s t report) :
    ∃ next, Resumed profile p settings mode s m entries next t report := by
  obtain ⟨next,call,done⟩ := resume_ok live busy ok
  rw [callbacks.proceed] at call
  have raw := prior.resume call
  obtain ⟨installed,history⟩ := multi_commit_history done raw
  refine ⟨next,live,busy,call,raw,done,installed,continuation done,?_⟩
  cases exit : report.exit.isSome <;>
    simpa only [resumeEntries,afterInstall,exit,Bool.false_eq_true,↓reduceIte,List.append_assoc]
      using history

/-- Both runtime entry sites are considered. Selection by lookahead
is ruled out by the scheduler's busy check, before inspecting the result. -/
theorem resume_iteration (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (site : Site b.1) (live : b.1.runtime = some m) (busy : m.busy = true)
    (ok : iteration b = .ok r) :
    ∃ settings next t report, negotiated = some settings ∧
      Resumed profile p settings mode b.1 m entries next t report ∧ r = delivered b t report := by
  obtain ⟨settings,eq,run⟩ := recorded_run prior live
  obtain ⟨t,report,budget,result⟩ := budget_ok (.inl (site.busy live busy)) ok
  obtain ⟨next,history⟩ := multi_resume_history callbacks run live busy budget
  exact ⟨settings,next,t,report,eq,history,result⟩

/-- There is no input rejection at the busy site. Only installation can
fail. The raw callback result belongs to the attempted history, and no
new batch or application state is returned to the host. -/
theorem resume_failure_history (callbacks : Callbacks profile p mode b.1)
    (prior : Run profile p settings mode true m entries) (site : Site b.1)
    (live : b.1.runtime = some m) (busy : m.busy = true)
    (failed : iteration b = .error e) :
    (∀ r, iteration b ≠ .ok r) ∧ ∃ next report, proceed profile p m mode = (next,report) ∧
      Run profile p settings mode true next (entries ++ [⟨some m,.resume report,next⟩]) ∧
      Refused b.1 next report e := by
  have err := (budget_failed (.inl (site.busy live busy))).mp failed
  obtain ⟨next,report,call,refusal⟩ := resume_failed live busy err
  rw [callbacks.proceed] at call
  exact ⟨fun _ eq => by rw [failed] at eq; contradiction,
    next,report,call,prior.resume call,refusal⟩

/-- Disconnection cannot by itself prevent a busy callback from running, if it stays within the limits.
An immediate exit records its discard and no new wire work is staged. -/
theorem resume_shutdown (callbacks : Callbacks profile p mode b.1)
    (prior : Run profile p settings mode true m entries) (drain : Draining b.1)
    (live : b.1.runtime = some m) (busy : m.busy = true)
    (within : ∀ next out, proceed profile p m mode = (next,out) → out.exit = none → next.allow out = .ok ()) :
    ∃ next t report, iteration b = .ok (delivered b t report) ∧ t.session = b.1.session ∧
      Resumed profile p settings mode b.1 m entries next t report := by
  obtain ⟨r,ok,wire⟩ := resume_drain drain live busy (by rw [callbacks.proceed]; exact within)
  obtain ⟨t,report,call,rfl⟩ := budget_ok (draining_site drain) ok
  obtain ⟨next,history⟩ := multi_resume_history callbacks prior live busy call
  exact ⟨next,t,report,ok,wire,history⟩

/-- A contiguous sequence of busy budgets can include several reports.
The condition inspects only the scheduler and the incoming machine, never
the resulting reports or application history. -/
def Busy (s : State σ μ ε ρ lim) : Prop := Site s ∧ ∃ m, s.runtime = some m ∧ m.busy = true

/-- A complete busy segment of the real bounded loop. There is exactly
one raw report per iteration, in order, even when the last callback
exits. Only the disclosed form is appended to the host batch. -/
theorem resume_iterations {n : Nat} {last : Batch σ μ ε ρ lim}
    {xs : List (Edge σ μ ε ρ lim)} (loop : Iterations n b xs last)
    (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (all : ∀ edge ∈ xs, Busy edge.1.1) :
    ∃ suffix, Recorded profile p mode negotiated last.1.runtime (entries ++ suffix) ∧
      (suffix.filterMap Entry.report?).length = xs.length ∧
      last.2.2.1.toList = b.2.2.1.toList ++ (suffix.filterMap Entry.report?).map disclosed := by
  induction loop generalizing entries with
  | empty => exact ⟨[],by simpa using prior,rfl,(List.append_nil _).symm⟩
  | stop ok =>
    obtain ⟨site,m,live,busy⟩ := all _ (List.mem_singleton_self _)
    obtain ⟨_,_,_,_,_,_,eq⟩ := resume_iteration callbacks prior site live busy ok
    cases eq
  | @more n b c d xs ok tail ih =>
    obtain ⟨site,m,live,busy⟩ := all _ List.mem_cons_self
    obtain ⟨settings,next,t,report,eq,resumed,result⟩ :=
      resume_iteration callbacks prior site live busy ok
    subst negotiated
    cases result
    obtain ⟨suffix,record,count,reports⟩ := ih (callbacks.iteration ok) resumed.history
      (fun edge mem => all edge (List.mem_cons_of_mem _ mem))
    refine ⟨resumeEntries m next report ++ suffix,?_,?_,?_⟩
    · rw [← List.append_assoc]
      exact record
    · simp [resume_reports,count]
    · rw [reports]
      simp [resume_reports]

/-! ## Delivery after priority work -/

/-- An ordinary input follows the selection, interrupt and observation
history. An adapter can update its own state without an application call,
or deliver a live event directly to the original machine. -/
inductive DeliveryHistory (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (entries : List (Entry σ μ ε ρ lim)) (t : State σ μ ε ρ lim)
    (report : Windows.Output μ ε) : Prop where
  | ordinary {x skipped} (atRun : Taking.OrdinaryAt s m)
      (taken : Taking.TakenHistory profile p settings mode s m entries x skipped t report)
      (generated : s.waiting = [] → Taking.Generated s m x skipped)
  | quiet (path : DeliveryRoute s m t none) (empty : report = {})
      (same : t.runtime = s.runtime)
      (history : Recorded profile p mode (some settings) t.runtime entries)
  | input {host i next} (path : DeliveryRoute s m host (some i))
      (call : advance profile p m i mode = .ok (next,report))
      (committed : Committed host next report t) (installed : Installed host next report t)
      (continued : Continuation host report t)
      (history : Recorded profile p mode (some settings) t.runtime
        (afterInstall report.exit.isSome next (entries ++ [⟨some m,.step i report,next⟩])))

theorem multi_delivery_history (callbacks : Callbacks profile p mode s)
    (prior : Run profile p settings mode true m entries)
    (ready : DeliveryReady s m) (ok : Admission.Budget s t report) :
    DeliveryHistory profile p settings mode s m entries t report := by
  rcases ready.route with ordinary | ⟨host,event,path⟩
  · obtain ⟨x,skipped,taken,generated⟩ := ordinary.history callbacks prior ok
    exact .ordinary ordinary taken generated
  rcases path.success ready ok with ⟨rfl,rfl,rfl⟩ | ⟨i,next,rfl,call,done⟩
  · refine .quiet path rfl path.keeps.1 ?_
    rw [path.keeps.1,ready.live]
    exact .running prior
  · rw [callbacks.congr path.keeps.2.1] at call
    obtain ⟨installed,history⟩ := multi_commit_history done (prior.step call)
    exact .input path call done installed (continuation done) history

/-- This partition starts at the real work selector and recovers the
original negotiated configuration. Delivery needs no additional premise
about the scale queue, input method or pointer lookahead. -/
theorem delivery_iteration (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (site : Site b.1) (ok : iteration b = .ok r) :
    ∃ m settings t report, b.1.runtime = some m ∧ negotiated = some settings ∧
      Run profile p settings mode true m entries ∧ Admission.Budget b.1 t report ∧
      r = delivered b t report ∧ (m.busy = true ∨ Pacing.Priority b.1 m ∨
        (DeliveryReady b.1 m ∧ DeliveryHistory profile p settings mode b.1 m entries t report)) := by
  obtain ⟨t,report,budget,result⟩ := budget_ok site ok
  obtain ⟨m,settings,live,eq,run⟩ := budget_prior prior budget
  refine ⟨m,settings,t,report,live,eq,run,budget,result,?_⟩
  rcases classify_budget site live with busy | priority | ready
  · exact .inl busy
  · exact .inr (.inl priority)
  · exact .inr (.inr ⟨ready,multi_delivery_history callbacks run ready budget⟩)

/-- Failed speculative reads cannot install a partial read or jump
ahead of the selected pointer. The ordinary history starts on the
original queue, before any coalescing. -/
theorem retry_history (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries) (retry : Admission.Retry b r) :
    ∃ m settings t report x skipped, negotiated = some settings ∧ Taking.OrdinaryAt b.1 m ∧
      Taking.TakenHistory profile p settings mode b.1 m entries x skipped t report ∧
      r = delivered b t report := by
  obtain ⟨_,_,t,report,_,ok,result⟩ := id retry
  obtain ⟨m,settings,live,eq,run⟩ := budget_prior prior ok
  have ordinary := retry_ordinary retry live
  obtain ⟨x,skipped,taken,_⟩ := ordinary.history callbacks run ok
  exact ⟨m,settings,t,report,x,skipped,eq,ordinary,taken,result⟩

/-- A rejection records the exact attempted input. A failed installation
records a successful logical step, but never a replacement host state. -/
theorem multi_delivery_failure (callbacks : Callbacks profile p mode b.1)
    (prior : Run profile p settings mode true m entries) (ready : DeliveryReady b.1 m)
    (failed : iteration b = .error e) :
    (∀ r, iteration b ≠ .ok r) ∧
      ((Taking.OrdinaryAt b.1 m ∧ Taking.TakenFailure profile p settings mode b.1 m entries e) ∨
      ∃ host i, DeliveryRoute b.1 m host (some i) ∧
        ((advance profile p m i mode = .error e ∧
          Run profile p settings mode true m (entries ++ [⟨some m,.rejected (.input i e),m⟩])) ∨
        ∃ next report, advance profile p m i mode = .ok (next,report) ∧
          Run profile p settings mode true next (entries ++ [⟨some m,.step i report,next⟩]) ∧
          Refused host next report e)) := by
  refine ⟨fun _ eq => by rw [failed] at eq; contradiction,?_⟩
  have fail := (budget_failed ready.site).mp failed
  rcases ready.route with ordinary | ⟨host,event,path⟩
  · exact .inl ⟨ordinary,Taking.multi_taken_failure callbacks prior (ordinary.failure fail)⟩
  obtain ⟨i,rfl,why⟩ := path.failure ready fail
  rw [callbacks.congr path.keeps.2.1] at why
  refine .inr ⟨host,i,path,?_⟩
  rcases why with rejected | ⟨next,report,call,refusal⟩
  · exact .inl ⟨rejected,prior.rejected (.input rejected)⟩
  · exact .inr ⟨next,report,call,prior.step call,refusal⟩

/-- Even a failing fallback uses the pre-read pointer queue. -/
theorem retry_failure_history (callbacks : Callbacks profile p mode b.1)
    (prior : Run profile p settings mode true m entries) (ahead : Lookahead b.1)
    (live : b.1.runtime = some m) (failed : iteration b = .error e) :
    (∃ o p rest, b.1.waiting = .native o (.pointer p) :: rest ∧ p.action = .move) ∧
      Taking.OrdinaryAt b.1 m ∧ Taking.TakenFailure profile p settings mode b.1 m entries e := by
  obtain ⟨front,ordinary,err⟩ := ahead.failed failed live
  exact ⟨front,ordinary,Taking.multi_taken_failure callbacks prior err⟩

/-! ## One history extension for each runtime iteration -/

open Pacing Taking

variable {edits suffix : List (Entry σ μ ε ρ lim)} {host : State σ μ ε ρ lim}
  {rt : Windows.Machine σ μ ε ρ lim} {i : Windows.Input μ ρ}

/-- The only edits between the installed machine and an input callback.
The prefix includes a pointer interruption and a drive exactly when the
respective production operations perform them. Adapter inputs bypass both. -/
inductive Prepared (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) :
    List (Entry σ μ ε ρ lim) → State σ μ ε ρ lim → Windows.Machine σ μ ε ρ lim →
    Windows.Input μ ρ → Prop where
  | tick (kind : Priority s m) :
      Prepared s m (afterDrive [] m (s.timed m (s.now - s.epoch)).2
        (source s (.clock (s.now - s.epoch)))) (clearTick (s.timed m (s.now - s.epoch)).1)
        (s.timed m (s.now - s.epoch)).2 (.clock (s.now - s.epoch))
  | queued {x skipped} (atRun : OrdinaryAt s m) (picked : Selected s m x skipped)
      (current : Current m x) :
      Prepared s m (beforeDelivery [] s m x)
        (observed (consumed s x) (s.started x m) x.input).1
        (observed (consumed s x) (s.started x m) x.input).2 x.input
  | adapter {host i : _} (ready : DeliveryReady s m) (path : DeliveryRoute s m host (some i)) :
      Prepared s m [] host m i

private theorem drive_append (entries : List (Entry σ μ ε ρ lim))
    (m rt : Windows.Machine σ μ ε ρ lim) (drive : Option Scheduler.Drive) :
    afterDrive entries m rt drive = entries ++ afterDrive [] m rt drive := by
  cases drive <;> simp [afterDrive]

private theorem before_append (entries : List (Entry σ μ ε ρ lim))
    (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) (x : Taken μ ρ) :
    beforeDelivery entries s m x = entries ++ beforeDelivery [] s m x := by
  dsimp only [beforeDelivery]
  unfold afterDrive afterLate afterSkip
  repeat' split
  all_goals simp

theorem Prepared.silent (path : Prepared s m edits host rt i) :
    edits.filterMap Entry.report? = [] := by
  cases path
  · unfold afterDrive
    split <;> rfl
  · dsimp only [beforeDelivery]
    unfold afterDrive afterLate afterSkip
    repeat' split
    all_goals rfl
  · rfl

/-- Keep the exact unredacted output in the logical trace. A skipped
adapter item or stale recipient produces a host placeholder, without
adding even an empty application report to the history. -/
inductive Extension (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) :
    State σ μ ε ρ lim → Windows.Output μ ε → List (Entry σ μ ε ρ lim) → Prop where
  | ignored {t : _} (ready : DeliveryReady s m) (path : DeliveryRoute s m t none) :
      Extension profile p mode s m t {} []
  | stale {t x skipped : _} (atRun : OrdinaryAt s m) (picked : Selected s m x skipped)
      (dead : Stale s m x t {}) : Extension profile p mode s m t {} []
  | resume {next report t : _} (busy : m.busy = true)
      (call : proceed profile p m mode = (next,report)) (done : Committed s next report t) :
      Extension profile p mode s m t report (resumeEntries m next report)
  | step {edits host rt i next report t : _} (path : Prepared s m edits host rt i)
      (call : advance profile p rt i mode = .ok (next,report))
      (done : Committed host next report t) :
      Extension profile p mode s m t report
        (afterInstall report.exit.isSome next (edits ++ [⟨some rt,.step i report,next⟩]))

theorem Extension.reports (h : Extension profile p mode s m t report suffix) :
    (suffix = [] ∧ report = {}) ∨ suffix.filterMap Entry.report? = [report] := by
  cases h with
  | ignored | stale => exact .inl ⟨rfl,rfl⟩
  | resume => exact .inr (resume_reports ..)
  | step path _ _ =>
    right
    unfold afterInstall
    split <;> simp only [List.filterMap_append,path.silent,List.nil_append] <;> rfl

private theorem install_append (entries edits : List (Entry σ μ ε ρ lim))
    (m : Windows.Machine σ μ ε ρ lim) (clear : Bool) :
    afterInstall clear m (entries ++ edits) = entries ++ afterInstall clear m edits := by
  cases clear <;> simp [afterInstall]

private theorem DeliveryHistory.extension
    (h : DeliveryHistory profile p settings mode s m entries t report)
    (ready : DeliveryReady s m) :
    ∃ suffix, Extension profile p mode s m t report suffix ∧
      Recorded profile p mode (some settings) t.runtime (entries ++ suffix) := by
  cases h with
  | quiet path empty _ recorded =>
    subst report
    exact ⟨[],.ignored ready path,by simpa using recorded⟩
  | input path call done _ _ recorded =>
    refine ⟨_,.step (.adapter ready path) call done,?_⟩
    rw [install_append] at recorded
    exact recorded
  | ordinary atRun taken _ =>
    rcases taken with ⟨picked,⟨dead,_,_,_,_,recorded⟩ | ⟨current,next,call,done,_,recorded⟩⟩
    · obtain ⟨_,_,_,_,rfl⟩ := id dead
      exact ⟨[],.stale atRun picked dead,by simpa using recorded⟩
    · refine ⟨_,.step (.queued atRun picked current) call done,?_⟩
      rw [before_append,List.append_assoc,install_append] at recorded
      exact recorded

/-- Both direct runtime work and a failed speculative read preserve the
installed profile, program, mode and negotiated settings. The result
identifies the original report, including the possible placeholder.
Only the disclosed projection is appended to the output array. -/
theorem multi_budget_history (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (site : Site b.1) (ok : iteration b = .ok r) :
    Callbacks profile p mode r.value.1 ∧ ∃ m report suffix,
      b.1.runtime = some m ∧ r = delivered b r.value.1 report ∧
      Extension profile p mode b.1 m r.value.1 report suffix ∧
      Recorded profile p mode negotiated r.value.1.runtime (entries ++ suffix) := by
  refine ⟨callbacks.congr (iteration_bindings ok),?_⟩
  obtain ⟨m,settings,t,report,live,eq,run,_,result,kind⟩ :=
    delivery_iteration callbacks prior site ok
  rcases kind with busy | priority | ⟨ready,delivery⟩
  · obtain ⟨_,next,t',out,rfl,resumed,rfl⟩ := resume_iteration callbacks prior site live busy ok
    exact ⟨m,out,_,live,rfl,.resume busy resumed.callback resumed.call,resumed.history⟩
  · obtain ⟨_,next,out,final,call,done,_,recorded,rfl⟩ := priority_history callbacks run priority ok
    rw [eq]
    refine ⟨m,out,_,live,rfl,.step (.tick priority) call done,?_⟩
    rw [drive_append,List.append_assoc,install_append] at recorded
    exact recorded
  · obtain ⟨suffix,ext,recorded⟩ := delivery.extension ready
    rw [eq,result]
    exact ⟨m,report,suffix,live,rfl,ext,recorded⟩

/-- The speculative read and the direct scheduler branch share the
budget theorem. No failed packet is part of the new queue. -/
theorem retry_site (retry : Admission.Retry b r) : Site b.1 := by
  obtain ⟨ahead,err,_,_,read,_⟩ := retry
  exact .inr ⟨ahead,err,read⟩

/-- Logical entries on a failed budget end at the last application
operation attempted. There is no discard after failed publication and
no fabricated rejection when selection itself failed. -/
inductive Attempt (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) :
    Error → Option (Windows.Machine σ μ ε ρ lim) → List (Entry σ μ ε ρ lim) → Prop where
  | missing (empty : s.runtime = none) :
      Attempt profile p mode s (.protocol "X11" "missing application runtime") none []
  | selection {m e : _} (atRun : OrdinaryAt s m) (failed : s.take m = .error e) :
      Attempt profile p mode s e (some m) []
  | rejected {m edits host rt i e : _} (live : s.runtime = some m)
      (path : Prepared s m edits host rt i) (call : advance profile p rt i mode = .error e) :
      Attempt profile p mode s e (some rt) (edits ++ [⟨some rt,.rejected (.input i e),rt⟩])
  | step {m edits host rt i next report e : _} (live : s.runtime = some m)
      (path : Prepared s m edits host rt i) (call : advance profile p rt i mode = .ok (next,report))
      (failed : Refused host next report e) :
      Attempt profile p mode s e (some next) (edits ++ [⟨some rt,.step i report,next⟩])
  | resume {m next report e : _} (live : s.runtime = some m) (busy : m.busy = true)
      (call : proceed profile p m mode = (next,report)) (failed : Refused s next report e) :
      Attempt profile p mode s e (some next) [⟨some m,.resume report,next⟩]

theorem Prepared.run (path : Prepared s m edits host rt i)
    (callbacks : Callbacks profile p mode s) (prior : Run profile p settings mode true m entries) :
    Run profile p settings mode true rt (entries ++ edits) := by
  cases path with
  | tick =>
    rw [← drive_append]
    exact (Pacing.timed ..).2.1.run prior
  | queued _ picked _ =>
    rw [← before_append]
    exact (picked.ready callbacks prior).2.1
  | adapter => simpa using prior

private theorem Prepared.attempt (path : Prepared s m edits host rt i)
    (callbacks : Callbacks profile p mode s) (live : s.runtime = some m)
    (prior : Run profile p settings mode true m entries)
    (why : advance profile p rt i mode = .error e ∨ ∃ next report,
      advance profile p rt i mode = .ok (next,report) ∧ Refused host next report e) :
    ∃ last suffix, Attempt profile p mode s e last suffix ∧
      Recorded profile p mode (some settings) last (entries ++ suffix) := by
  have run := path.run callbacks prior
  rcases why with rejected | ⟨next,report,call,failed⟩
  · refine ⟨_,_,.rejected live path rejected,.running ?_⟩
    rw [← List.append_assoc]
    exact run.rejected (.input rejected)
  · refine ⟨_,_,.step live path call failed,.running ?_⟩
    rw [← List.append_assoc]
    exact run.step call

/-- Cover an unsuccessful iteration even before launch. The endpoint of
the attempted history is logical only. No batch containing the attempted
report or a replacement state can be returned from this iteration. -/
theorem multi_budget_failure (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (site : Site b.1) (failed : iteration b = .error e) :
    (∀ r, iteration b ≠ .ok r) ∧ ∃ last suffix,
      Attempt profile p mode b.1 e last suffix ∧
      Recorded profile p mode negotiated last (entries ++ suffix) := by
  refine ⟨fun _ ok => by rw [failed] at ok; contradiction,?_⟩
  have err := (budget_failed site).mp failed
  cases live : b.1.runtime with
  | none =>
    have reason := missing_runtime live
    unfold BudgetFailure at err reason
    rw [reason] at err
    cases err
    exact ⟨_,_,.missing live,by simpa [live] using prior⟩
  | some m =>
    obtain ⟨settings,rfl,run⟩ := recorded_run prior live
    rcases classify_budget site live with busy | priority | ready
    · obtain ⟨_,next,report,call,raw,refusal⟩ :=
        resume_failure_history callbacks run site live busy failed
      exact ⟨_,_,.resume live busy call refusal,.running raw⟩
    · apply (Prepared.tick priority).attempt callbacks live run
      have why := priority_failed priority failed
      rw [callbacks] at why
      rcases why with rejected | ⟨next,report,call,refusal,_⟩
      · exact .inl rejected
      · exact .inr ⟨next,report,call,refused refusal⟩
    rcases ready.route with ordinary | ⟨host,event,path⟩
    · rcases ordinary_failed (ordinary.failure err) with early | ⟨x,skipped,picked,current,why⟩
      · exact ⟨_,_,.selection ordinary early,by simpa [live] using prior⟩
      apply (Prepared.queued ordinary picked current).attempt callbacks live run
      have fixed := (picked.ready callbacks run).1
      dsimp only at why
      change Callbacks profile p mode (observed (consumed b.1 x) (b.1.started x m) x.input).1 at fixed
      rw [fixed] at why
      rcases why with rejected | ⟨next,report,call,refusal,_⟩
      · exact .inl rejected
      · exact .inr ⟨next,report,call,refused refusal⟩
    · obtain ⟨i,rfl,why⟩ := path.failure ready err
      rw [callbacks.congr path.keeps.2.1] at why
      exact (Prepared.adapter ready path).attempt callbacks live run why

/-- Array projection for folding a series of iterations. A placeholder
has no corresponding history entries. All other appended output comes
from the single report in the exact suffix, after disclosure. -/
theorem Extension.output (h : Extension profile p mode b.1 m t report suffix)
    (result : r = delivered b t report) :
    r.value.2.2.1.toList = b.2.2.1.toList ++
      (if suffix.isEmpty then [disclosed {}] else (suffix.filterMap Entry.report?).map disclosed) ∧
    r.value.2.1 = b.2.1 ∧ r.value.2.2.2 = b.2.2.2 := by
  subst r
  refine ⟨?_,rfl,rfl⟩
  change (b.2.2.1.push (disclosed report)).toList = _
  rw [Array.toList_push]
  rcases h.reports with ⟨rfl,rfl⟩ | reports
  · rfl
  · cases suffix with
    | nil => contradiction
    | cons => rw [reports]; rfl

/-- An attempted application report can exist only after successful
callback execution and a failed commit. Such a report is unavailable to
the host, even though it matters for reconstructing the attempt. -/
theorem Attempt.reports {last : Option (Windows.Machine σ μ ε ρ lim)}
    (h : Attempt profile p mode s e last suffix) :
    suffix.filterMap Entry.report? = [] ∨ ∃ host next report,
      suffix.filterMap Entry.report? = [report] ∧ last = some next ∧ Refused host next report e := by
  cases h with
  | missing | selection => exact .inl rfl
  | rejected _ path _ =>
    left
    rw [List.filterMap_append,path.silent]
    rfl
  | step _ path _ failed =>
    refine .inr ⟨_,_,_,?_,rfl,failed⟩
    rw [List.filterMap_append,path.silent]
    rfl
  | resume _ _ _ failed => exact .inr ⟨_,_,_,rfl,rfl,failed⟩

end RuntimeBudget

/-! ## File drop negotiation, repair and completion -/

namespace DropGuard

open Windows.History Installation

variable {entries suffix : List (Entry σ μ ε ρ lim)} {negotiated : Option (Runtime.Config μ lim)}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {policy : Windows.Restricted.Profile}

/-- A typed receiver transition appends at most one host entry.
A protocol reply or a receiver state change alone has no entry. -/
inductive DropHistory (s t : State σ μ ε ρ lim) : List (Entry σ μ ε ρ lim) → Prop where
  | quiet (same : Untouched s t) : DropHistory s t []
  | completed {m next o d} (delivery : Delivered s t m next o d)
      (edit : Between m (.drop o d) next) :
      DropHistory s t [⟨some m,.host (.drop o d),next⟩]

theorem DropHistory.silent (h : DropHistory s t suffix) :
    suffix.filterMap Entry.report? = [] := by
  cases h <;> rfl

theorem DropHistory.repair (h : DropHistory s t suffix) (repair : Repairing s) :
    Untouched s t ∧ suffix = [] := by
  cases h with
  | quiet same => exact ⟨same,rfl⟩
  | completed delivery _ => exact (delivery.not_repair repair).elim

theorem DropHistory.denied (h : DropHistory s t suffix) (callbacks : Callbacks (some policy) p mode s)
    (missing : Capability.dragDrop ∉ policy.policy.grants) :
    Untouched s t ∧ suffix = [] := by
  cases h with
  | quiet same => exact ⟨same,rfl⟩
  | completed delivery _ => exact (missing (delivery.allowed callbacks.fixed)).elim

theorem DropHistory.recorded (h : DropHistory s t suffix)
    (prior : Recorded profile p mode negotiated s.runtime entries) :
    Recorded profile p mode negotiated t.runtime (entries ++ suffix) := by
  cases h with
  | quiet same => simpa only [same.1,List.append_nil] using prior
  | completed delivery edit =>
    rw [delivery.live] at prior
    rw [delivery.installed]
    cases prior with
    | running run => exact .running (run.host edit)

/-- Installation of a delivered drop schedules a single retry and
preserves every ledger. The message is processed by a later budget.
The accumulator, including all earlier reports, is unchanged. -/
theorem multi_drop_history (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (kind : Driving b.1) (ok : iteration b = .ok r) :
    Callbacks profile p mode r.value.1 ∧ r = .yield (r.value.1,b.2) ∧
      ∃ suffix, DropHistory b.1 r.value.1 suffix ∧
        Recorded profile p mode negotiated r.value.1.runtime (entries ++ suffix) := by
  obtain ⟨result,action⟩ := kind.success ok
  refine ⟨callbacks.congr (iteration_bindings ok),result,?_⟩
  rcases action with same | ⟨m,next,o,d,delivered⟩
  · have quiet := DropHistory.quiet same
    exact ⟨_,quiet,quiet.recorded prior⟩
  · have done := DropHistory.completed delivered (.drop delivered.queued)
    exact ⟨_,done,done.recorded prior⟩

/-- Withdrawal can still be needed under a denied profile. In particular
a successful denial consumes the repair and drive flags. -/
theorem denied_history (callbacks : Callbacks (some policy) p mode b.1)
    (prior : Recorded (some policy) p mode negotiated b.1.runtime entries)
    (missing : Capability.dragDrop ∉ policy.policy.grants) (kind : Driving b.1)
    (ok : iteration b = .ok r) :
    NoDrive b.1 r.value.1 ∧ r.value.2 = b.2 ∧
      Recorded (some policy) p mode negotiated r.value.1.runtime entries := by
  have off := (iteration_blocked callbacks.fixed missing ok).2.1 kind
  obtain ⟨_,result,_,history,recorded⟩ := multi_drop_history callbacks prior kind ok
  obtain ⟨_,rfl⟩ := history.denied callbacks missing
  exact ⟨off,congrArg (fun x => x.value.2) result,by simpa using recorded⟩

/-- Wire writes are separate iterations. They preserve the application
and installed callbacks even on backpressure or a negative reply. -/
theorem multi_drop_write_history (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (kind : Writing b.1) (ok : iteration b = .ok r) :
    Callbacks profile p mode r.value.1 ∧ r.value.2.2 = b.2.2 ∧
      Recorded profile p mode negotiated r.value.1.runtime entries := by
  obtain ⟨same,unchanged⟩ := kind.unchanged ok
  exact ⟨callbacks.congr (iteration_bindings ok),unchanged,by rw [same]; exact prior⟩

end DropGuard

/-! ## Selection submission before collection or immediate refusal -/

namespace SlotTransfer

open Windows.History Installation WindowRoster

variable {entries : List (Entry σ μ ε ρ lim)} {negotiated : Option (Runtime.Config μ lim)}
  {b : Batch σ μ ε ρ lim} {result : ForInStep (Batch σ μ ε ρ lim)}
  {wire w : MultiSession.State lim} {m : Windows.Machine σ μ ε ρ lim}
  {o : Owner} {r : Commands.Receipt μ ε}

/-- The observer can be reconstructed from the precise inputs, checks
and successful wire command. No observation of a later reply is needed.
The wire can resolve an accepted local paste without sending a packet. -/
structure Handoff (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε)
    (w : MultiSession.State lim) : Prop where
  slot : Selected s wire m o r
  fresh : s.awaiting = false
  allowed : Granted s r
  checked : ∃ ledger command, Checked m o r (s.now-s.epoch) ledger command ∧
    wire.submitSelection o s.selectionTag .clipboard command = .ok w

theorem Handoff.call (h : Handoff s wire m o r w) :
    s.submit wire m o r = .ok w := submit_iff.mpr ⟨h.allowed,h.checked⟩

/-- This is the same Submission predicate used by selection_observation.
Here the right hand side checks the actual inputs, ledger and wire
operation without assuming success of State.submit. -/
theorem submission_iff (ok : iteration b = .ok result) :
    Submission (b,result) ↔ ∃ wire m o r w, Handoff b.1 wire m o r w := by
  constructor
  · intro sent
    obtain ⟨_,step⟩ := iteration_slot sent.1 ok
    obtain ⟨wire,m,o,r,w,session,runtime,slot,fresh,sub,_⟩ := clipboard_submitted step sent.2
    obtain ⟨_,_,_,_,h⟩ := selected sent.1
    have same := h.session.symm.trans session
    cases same
    have same := h.runtime.symm.trans runtime
    cases same
    have same := h.slot.symm.trans slot
    cases same
    exact ⟨_,_,_,_,_,h,fresh,(submit_iff.mp sub).1,(submit_iff.mp sub).2⟩
  · rintro ⟨_,_,_,_,_,h⟩
    obtain ⟨_,step⟩ := iteration_slot h.slot.kind ok
    exact ⟨h.slot.kind,(clipboard_of_submit step h.slot.session h.slot.runtime h.slot.slot
      h.fresh h.call).1⟩

/-- A fresh request that leaves no submission observation was refused
before collection. The immediate error may still be handled successfully
by finishSelection and a later resume in the same iteration. -/
theorem Selected.refused (h : Selected b.1 wire m o r) (fresh : b.1.awaiting = false)
    (ok : iteration b = .ok result) (absent : ¬ Submission (b,result)) :
    ∃ e, b.1.submit wire m o r = .error e ∧ Refusal b.1 wire m o r e := by
  cases call : b.1.submit wire m o r with
  | error e => exact ⟨_,rfl,submit_failed call⟩
  | ok w =>
    obtain ⟨allowed,checked⟩ := submit_iff.mp call
    exact (absent ((submission_iff ok).mpr ⟨wire,m,o,r,w,h,fresh,allowed,checked⟩)).elim

/-- No logical application entry is added at submission. The serialized
decision remains in the same installed machine with the same tag. The
new session and empty host placeholder describe the entire iteration. -/
theorem multi_selection_history (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (ok : iteration b = .ok result) (sent : Submission (b,result)) :
    Callbacks profile p mode result.value.1 ∧
      Recorded profile p mode negotiated result.value.1.runtime entries ∧
      result = .yield (result.value.1,b.2.1,b.2.2.1.push (disclosed {}),b.2.2.2) ∧
      result.value.1.selectionTag = b.1.selectionTag ∧
      ∃ wire m o r w settings, Handoff b.1 wire m o r w ∧ result.value.1.session = some w ∧
        result.value.1.runtime = some m ∧ negotiated = some settings ∧
        Run profile p settings mode true m entries ∧
        (∀ cfg, profile = some cfg → ∃ cap, Capability.receipt r = some cap ∧
          cap ∈ cfg.policy.grants) := by
  obtain ⟨wire,m,o,r,w,h⟩ := (submission_iff ok).mp sent
  obtain ⟨settings,eq,run⟩ := RuntimeBudget.recorded_run prior h.slot.runtime
  obtain ⟨t,step,session,runtime,tag,_⟩ := h.slot.install h.fresh h.call
  refine ⟨callbacks.congr (iteration_bindings ok),?_⟩
  rw [ok] at step
  cases step
  refine ⟨?_,rfl,tag,wire,m,o,r,w,settings,h,session,runtime,eq,run,?_⟩
  · change Recorded profile p mode negotiated t.runtime entries
    rw [runtime,eq]
    exact .running run
  · exact fun cfg fixed => h.allowed cfg (callbacks.fixed.trans fixed)

/-! ## The completion stage before resuming the application -/

variable {after : MultiSession.State lim} {answer : Result (SelectionWire.Value lim)}
  {next : Windows.Machine σ μ ε ρ lim} {edit : Change μ lim} {failure : Option Error}

/-- An iteration that handles the slot and leaves no outstanding
submission has a matching reply or a refused fresh request. -/
theorem Selected.responded (slot : Selected b.1 wire m o r)
    (ok : iteration b = .ok result) (absent : ¬ Submission (b,result)) :
    ∃ after answer, Response b.1 wire m o r after answer := by
  cases pending : b.1.awaiting with
  | false =>
    obtain ⟨e,call,why⟩ := slot.refused pending ok absent
    exact ⟨wire,.error e,.immediate pending call why⟩
  | true =>
    rcases slot.arrival pending with bad | reply
    · rw [bad.iteration_error slot.kind] at ok
      contradiction
    · exact reply

/-- A failing iteration also has a response unless it stopped at the
address check. The final error can come from later work, distinct from
both the response and any error reported by finishSelection. -/
theorem Selected.response_failure {e : Error} (slot : Selected b.1 wire m o r)
    (failed : iteration b = .error e) :
    (Misaddressed b.1 wire o ∧ e = .protocol "X11" "misaddressed selection response") ∨
      ∃ after answer, Response b.1 wire m o r after answer := by
  cases pending : b.1.awaiting with
  | false =>
    obtain ⟨reason,call,why⟩ := slot.failed pending failed
    exact .inr ⟨wire,.error reason,.immediate pending call why⟩
  | true =>
    rcases slot.arrival pending with bad | reply
    · rw [bad.iteration_error slot.kind] at failed
      cases failed
      exact .inl ⟨bad,rfl⟩
    · exact .inr reply

/-- A logical stage at the real completion boundary, before the resume
callback. Keep the original receipt, input error, and any final error
separate. This stage does not install its intermediate machine in the
backend or emit an output. -/
structure Finished (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε)
    (after : MultiSession.State lim) (answer : Result (SelectionWire.Value lim))
    (edit : Change μ lim) (next : Windows.Machine σ μ ε ρ lim) (failure : Option Error) : Prop where
  slot : Selected s wire m o r
  response : Response s wire m o r after answer
  resolution : Completion m o r answer edit next failure
  call : finishSelection m o r answer = .ok (next,failure)
  between : Between m edit next

theorem Finished.suppressed (h : Finished s wire m o r after answer edit next failure)
    (skip : m.state.stopping = true ∨ m.state.roster.live o = false ∨ failure.isSome = true) :
    next = {m with clipboard := none} ∧ next.todo = [] := by
  have keeps := h.resolution.keeps
  have same : next = {m with clipboard := none} := by
    rcases skip with stop | gone | reason
    · exact keeps.2.2.2.2.1 stop
    · exact keeps.2.2.2.2.2 gone
    · cases h.resolution <;> first | rfl | contradiction
  exact ⟨same,by rw [same]; simpa [Windows.Machine.busy] using h.slot.idle⟩

/-- Extend the installed machine's negotiated history by the precise
completion operation, even if subsequent installation will fail.
No ledger, waiting command or pending field ticket changes here. -/
theorem multi_finish_history (prior : Recorded profile p mode negotiated s.runtime entries)
    (slot : Selected s wire m o r) (response : Response s wire m o r after answer) :
    ∃ settings edit next failure, negotiated = some settings ∧
      Finished s wire m o r after answer edit next failure ∧
      Run profile p settings mode true next (entries ++ [⟨some m,.host edit,next⟩]) ∧
      next.clipboard = none ∧ next.waiting = m.waiting ∧ next.pastes = m.pastes ∧
      ∀ owner, ledger? next owner = ledger? m owner := by
  obtain ⟨settings,eq,run⟩ := RuntimeBudget.recorded_run prior slot.runtime
  obtain ⟨edit,next,failure,resolution,call,between⟩ := slot.finish answer
  have keeps := resolution.keeps
  exact ⟨settings,edit,next,failure,eq,⟨slot,response,resolution,call,between⟩,
    run.host between,keeps.2.1,keeps.2.2.1,keeps.2.2.2.1,between.keeps.2.2.2⟩

/-! ## One complete selection iteration -/

variable {rt : Windows.Machine σ μ ε ρ lim} {raw seen : Windows.Output μ ε}
  {suffix : List (Entry σ μ ε ρ lim)} {e : Error}

/-- The logical suffix of a completed slot has one host completion
and one raw resume, followed only on exit by a host discard. -/
def replyEntries (m : Windows.Machine σ μ ε ρ lim) (edit : Change μ lim)
    (next rt : Windows.Machine σ μ ε ρ lim) (raw : Windows.Output μ ε) :=
  afterInstall raw.exit.isSome rt [⟨some m,.host edit,next⟩,⟨some next,.resume raw,rt⟩]

theorem reply_reports (m : Windows.Machine σ μ ε ρ lim) (edit : Change μ lim)
    (next rt : Windows.Machine σ μ ε ρ lim) (raw : Windows.Output μ ε) :
    (replyEntries m edit next rt raw).filterMap Entry.report? = [raw] := by
  unfold replyEntries afterInstall
  split <;> rfl

/-- A fresh handoff appends a placeholder. A reply discloses the
augmented callback output according to the installed profile. The
serialized slot of the returned machine can already hold new work. -/
inductive SlotStep (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s t : State σ μ ε ρ lim) :
    List (Entry σ μ ε ρ lim) → Windows.Output μ ε → Prop where
  | submitted {wire m o r w : _} (sent : Handoff s wire m o r w)
      (session : t.session = some w) (runtime : t.runtime = some m)
      (pending : t.awaiting = true) (tag : t.selectionTag = s.selectionTag) :
      SlotStep profile p mode s t [] (disclosed {})
  | replied {wire m o r after answer edit next failure rt raw : _}
      (finished : Finished s wire m o r after answer edit next failure)
      (call : proceed profile p next mode = (rt,raw))
      (done : Committed (released s after) rt (augmented o r failure raw) t) :
      SlotStep profile p mode s t (replyEntries m edit next rt raw)
        (visible profile (augmented o r failure raw))

/-- Every visible selection report has a precise source. The additional
denial, when present, belongs to the original command in the slot. It
is absent from the raw resume entry. -/
theorem SlotStep.reports (h : SlotStep profile p mode s t suffix seen) :
    (suffix = [] ∧ seen = disclosed {} ∧ t.awaiting = true) ∨
      ∃ m o r failure raw, s.runtime = some m ∧ m.clipboard = some (o,r) ∧
        suffix.filterMap Entry.report? = [raw] ∧ seen = visible profile (augmented o r failure raw) ∧
        t.awaiting = false ∧ t.selectionTag = s.selectionTag + 1 := by
  cases h with
  | submitted _ _ _ pending _ => exact .inl ⟨rfl,rfl,pending⟩
  | replied finished _ done =>
    obtain ⟨tag,idle,_⟩ := released_commit done
    exact .inr ⟨_,_,_,_,_,finished.slot.runtime,finished.slot.slot,reply_reports ..,rfl,idle,tag⟩

/-- The completion remains consumed even when the subsequent commit
rearms the presentation clock. An exit discards the next slot but keeps
the completion and raw resume in the history. -/
theorem SlotStep.collected (h : SlotStep profile p mode s t suffix seen)
    (pending : s.awaiting = true) :
    ∃ wire, t.session = some wire ∧ wire.selections.completion = none ∧
      t.selectionTag = s.selectionTag + 1 ∧ t.awaiting = false := by
  cases h with
  | submitted sent => simp [sent.fresh] at pending
  | replied finished _ done =>
    obtain ⟨tag,idle,wire,session,same⟩ := released_commit done
    refine ⟨wire,session,?_,tag,idle⟩
    rw [same]
    cases finished.response with
    | immediate fresh => simp [fresh] at pending
    | collected _ _ _ cleared _ => exact cleared

/-- Combine the observed slot branches over an actual successful
iteration. The caller supplies the established callbacks and history,
without a witness of submission, liveness or matching completion. -/
theorem multi_reply_history (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (kind : b.1.handlingSlot) (ok : iteration b = .ok result) :
    Callbacks profile p mode result.value.1 ∧ ∃ suffix seen,
      SlotStep profile p mode b.1 result.value.1 suffix seen ∧
      Recorded profile p mode negotiated result.value.1.runtime (entries ++ suffix) ∧
      result = .yield (result.value.1,b.2.1,b.2.2.1.push seen,b.2.2.2) := by
  refine ⟨callbacks.congr (iteration_bindings ok),?_⟩
  by_cases sent : Submission (b,result)
  · obtain ⟨_,history,got,tag,_,_,_,_,_,_,call,session,runtime,_⟩ :=
      multi_selection_history callbacks prior ok sent
    exact ⟨_,_,.submitted call session runtime sent.2 tag,by simpa using history,got⟩
  obtain ⟨wire,m,o,r,slot⟩ := selected kind
  obtain ⟨after,answer,response⟩ := slot.responded ok sent
  obtain ⟨settings,edit,next,failure,eq,finished,run,_⟩ := multi_finish_history prior slot response
  cases call : proceed profile p next mode with
  | mk rt raw =>
    obtain ⟨done,got⟩ := response.success slot finished.call
      ((callbacks.proceed next).trans call) callbacks.fixed ok
    obtain ⟨_,history⟩ := multi_commit_history done (run.resume call)
    refine ⟨_,_,.replied finished call done,?_,got⟩
    rw [eq]
    cases exit : raw.exit.isSome <;>
      simpa only [replyEntries,afterInstall,augmented_exit,exit,Bool.false_eq_true,↓reduceIte,
        List.append_assoc,List.cons_append,List.nil_append] using history

/-- On the reply branch the actual installed runtime is the callback
result with only the prescribed exit discard. The tag is advanced and
the prior operation is no longer outstanding. -/
theorem SlotStep.installed (h : SlotStep profile p mode s t suffix seen)
    (idle : t.awaiting = false) :
    ∃ m edit next rt raw, suffix = replyEntries m edit next rt raw ∧
      proceed profile p next mode = (rt,raw) ∧
      t.runtime = some (retained raw.exit.isSome rt) ∧ t.selectionTag = s.selectionTag + 1 ∧
      (raw.exit.isSome = true → t.closing = true ∧ t.waiting = [] ∧ t.inputRetired = true) := by
  cases h with
  | submitted _ _ _ pending => simp [idle] at pending
  | replied _ call done =>
    have installed := commit done
    refine ⟨_,_,_,_,_,rfl,call,?_,(released_commit done).1,?_⟩
    · simpa only [augmented_exit] using installed.runtime
    · intro exit
      obtain ⟨closed,waiting,_,_,retired⟩ := installed.exit (by rw [augmented_exit,exit])
      exact ⟨closed,waiting,retired⟩

/-- No host state is returned on failure. The attempted history ends
either before completion, on a wrong address, or at a successful raw
resume followed by failed publication. The final error is the exact
commit error in the latter case. -/
inductive SlotAttempt (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) :
    Error → Windows.Machine σ μ ε ρ lim → List (Entry σ μ ε ρ lim) → Prop where
  | misaddressed {wire m o r : _} (slot : Selected s wire m o r)
      (bad : Misaddressed s wire o) :
      SlotAttempt profile p mode s (.protocol "X11" "misaddressed selection response") m []
  | publication {wire m o r after answer edit next failure rt raw e : _}
      (finished : Finished s wire m o r after answer edit next failure)
      (call : proceed profile p next mode = (rt,raw))
      (failed : RuntimeBudget.Refused (released s after) rt (augmented o r failure raw) e) :
      SlotAttempt profile p mode s e rt [⟨some m,.host edit,next⟩,⟨some next,.resume raw,rt⟩]

theorem SlotAttempt.reports (h : SlotAttempt profile p mode s e rt suffix) :
    (suffix = [] ∧ s.runtime = some rt) ∨
      ∃ raw, suffix.filterMap Entry.report? = [raw] ∧ raw.exit = none := by
  cases h with
  | misaddressed slot _ => exact .inl ⟨rfl,slot.runtime⟩
  | publication _ _ failure =>
    exact .inr ⟨_,rfl,by simpa only [augmented_exit] using failure.noExit⟩

theorem multi_reply_failure (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode negotiated b.1.runtime entries)
    (kind : b.1.handlingSlot) (failed : iteration b = .error e) :
    (∀ result, iteration b ≠ .ok result) ∧ ∃ rt suffix,
      SlotAttempt profile p mode b.1 e rt suffix ∧
      Recorded profile p mode negotiated (some rt) (entries ++ suffix) := by
  refine ⟨fun _ ok => by rw [failed] at ok; contradiction,?_⟩
  obtain ⟨wire,m,o,r,slot⟩ := selected kind
  rcases slot.response_failure failed with ⟨bad,rfl⟩ | ⟨after,answer,response⟩
  · exact ⟨_,_,.misaddressed slot bad,by simpa [slot.runtime] using prior⟩
  obtain ⟨settings,edit,next,failure,eq,finished,run,_⟩ := multi_finish_history prior slot response
  cases call : proceed profile p next mode with
  | mk rt raw =>
    have refused := response.commit_failed slot finished.call ((callbacks.proceed next).trans call) failed
    rw [eq]
    refine ⟨_,_,.publication finished call refused,.running ?_⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using run.resume call

end SlotTransfer

/-! ## Refinement of one real iteration, including early loop stops -/

namespace Iteration

open Windows.History Installation

variable {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {entries suffix : List (Entry σ μ ε ρ lim)} {seen : List (Windows.Output μ ε)}
  {before after : Option (Runtime.Config μ lim)} {e : Error}

/-- The effects of one scheduler invocation. The two lists are the
logical entries and host outputs appended by this invocation, in order.
The configuration can change only when launch negotiates it. -/
inductive Segment (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim)) :
    Option (Runtime.Config μ lim) → Option (Runtime.Config μ lim) →
    List (Entry σ μ ε ρ lim) → List (Windows.Output μ ε) → Prop where
  | transport {before : _} (kind : Transport b.1) (same : r.value.1.runtime = b.1.runtime) :
      Segment profile p mode b r before before [] []
  | input {before stopped : _} (kind : Admission.InputWork b.1)
      (path : Admission.Deferred b.1 r.value.1 stopped) :
      Segment profile p mode b r before before (Admission.afterInput b.1 [] stopped) []
  | shutdown {before wire next : _} (kind : ShuttingDown b.1) (session : b.1.session = some wire)
      (close : wire.close = .ok next) (done : r = .yield ({b.1 with session := some next},b.2)) :
      Segment profile p mode b r before before [] []
  | drive {before suffix : _} (kind : DropGuard.Driving b.1)
      (drop : DropGuard.DropHistory b.1 r.value.1 suffix) :
      Segment profile p mode b r before before suffix []
  | start {wire settings m raw : _} (kind : Launching b.1) (session : b.1.session = some wire)
      (config : negotiatedConfig b.1 wire = .ok settings)
      (call : launch profile p settings mode true = .ok (m,raw))
      (done : Committed (prepared b.1 wire settings) m raw r.value.1) :
      Segment profile p mode b r none (some settings)
        (afterInstall raw.exit.isSome m [⟨none,.start raw,m⟩]) [disclosed raw]
  | budget {before m raw suffix : _} (kind : RuntimeBudget.Site b.1)
      (live : b.1.runtime = some m)
      (extension : RuntimeBudget.Extension profile p mode b.1 m r.value.1 raw suffix) :
      Segment profile p mode b r before before suffix [disclosed raw]
  | slot {before suffix report : _} (kind : b.1.handlingSlot)
      (step : SlotTransfer.SlotStep profile p mode b.1 r.value.1 suffix report) :
      Segment profile p mode b r before before suffix [report]

/-- Use the same append law for admission and for a deferred disconnect. -/
theorem input_append (s : State σ μ ε ρ lim) (entries : List (Entry σ μ ε ρ lim))
    (stopped : Bool) :
    Admission.afterInput s entries stopped = entries ++ Admission.afterInput s [] stopped := by
  cases stopped <;> cases hm : s.runtime <;> simp [Admission.afterInput,hm,afterInstall]

theorem Segment.fixed (h : Segment profile p mode b r before after suffix seen)
    (running : before.isSome = true) : after = before := by
  cases h <;> first | rfl | contradiction

/-- The iteration may return done or yield, and its input batch may
already contain outputs. No precondition on the selected work is needed. -/
theorem multi_iteration_history (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode before b.1.runtime entries) (ok : iteration b = .ok r) :
    Callbacks profile p mode r.value.1 ∧ ∃ after suffix seen,
      Segment profile p mode b r before after suffix seen ∧
      Recorded profile p mode after r.value.1.runtime (entries ++ suffix) ∧
      r.value.2.2.1.toList = b.2.2.1.toList ++ seen := by
  refine ⟨callbacks.iteration ok,?_⟩
  cases classify b.1 with
  | transport kind =>
    obtain ⟨same,quiet⟩ := kind.keeps ok
    exact ⟨_,_,_,.transport kind same,by simpa only [same,List.append_nil] using prior,
      by simp [quiet]⟩
  | input kind noBudget =>
    rcases Admission.multi_deferred_history kind ok prior with ⟨stopped,path,same,history⟩ | ⟨retry,_⟩
    · rw [input_append] at history
      exact ⟨_,_,_,.input kind path,history,by simp [same]⟩
    · exact (noBudget (RuntimeBudget.retry_site retry)).elim
  | shutdown kind =>
    obtain ⟨history,wire,next,session,close,done⟩ := multi_finish_history kind ok prior
    refine ⟨_,_,_,.shutdown kind session close done,by simpa using history,?_⟩
    rw [done,List.append_nil]
    rfl
  | drive kind =>
    obtain ⟨_,done,suffix,drop,history⟩ := DropGuard.multi_drop_history callbacks prior kind ok
    refine ⟨_,_,_,.drive kind drop,history,?_⟩
    rw [done,List.append_nil]
    rfl
  | launch kind =>
    rw [(launch_ready kind).1] at prior
    cases prior
    obtain ⟨raw,wire,settings,m,next,session,config,call,done,_,history,rfl⟩ :=
      launch_recorded callbacks kind ok
    exact ⟨_,_,_,.start kind session config call done,history,Array.toList_push⟩
  | budget kind =>
    obtain ⟨_,m,raw,suffix,live,done,ext,history⟩ :=
      RuntimeBudget.multi_budget_history callbacks prior kind ok
    refine ⟨_,_,_,.budget kind live ext,history,?_⟩
    rw [done]
    exact Array.toList_push
  | grant kind => exact absurd kind prior.not_granting
  | slot kind =>
    obtain ⟨_,suffix,report,step,history,done⟩ :=
      SlotTransfer.multi_reply_history callbacks prior kind ok
    refine ⟨_,_,_,.slot kind step,history,?_⟩
    rw [done]
    exact Array.toList_push

/-- Fold a segment into the host observation in its original position.
A placeholder has no raw application report. A selection response is
the only branch that can prepend a backend refusal. -/
inductive Projection (profile : Option Windows.Restricted.Profile) (s : State σ μ ε ρ lim) :
    List (Windows.Output μ ε) → List (Windows.Output μ ε) → Prop where
  | silent : Projection profile s [] []
  | placeholder : Projection profile s [] [disclosed {}]
  | ordinary (raw) : Projection profile s [raw] [disclosed raw]
  | reply {wire m o receipt session answer edit next failure raw}
      (finished : SlotTransfer.Finished s wire m o receipt session answer edit next failure) :
      Projection profile s [raw] [SlotTransfer.visible profile (SlotTransfer.augmented o receipt failure raw)]

theorem Segment.projected (h : Segment profile p mode b r before after suffix seen) :
    Projection profile b.1 (suffix.filterMap Entry.report?) seen := by
  cases h with
  | transport | shutdown => exact .silent
  | input =>
    unfold Admission.afterInput
    split
    · cases b.1.runtime <;> exact .silent
    · exact .silent
  | drive _ drop => rw [drop.silent]; exact .silent
  | start =>
    unfold afterInstall
    split <;> exact .ordinary _
  | budget _ _ ext =>
    rcases ext.reports with ⟨rfl,rfl⟩ | reports
    · exact .placeholder
    · rw [reports]; exact .ordinary _
  | slot _ step =>
    cases step with
    | submitted => exact .placeholder
    | replied finished _ _ =>
      rw [SlotTransfer.reply_reports]
      exact .reply finished

/-- Ordered external receipt projection for one iteration. All ordinary
records retain their exact owners, decisions and commands. At a selection
reply the host can prepend one denial. The restricted path also replaces
the commands of denied receipts already in the callback report. -/
theorem Projection.records {raw : List (Windows.Output μ ε)}
    (h : Projection profile s raw seen) :
    seen.flatMap (·.records.toList) = raw.flatMap (·.records.toList) ∨
      ∃ wire m o receipt session answer edit next failure report,
        SlotTransfer.Finished s wire m o receipt session answer edit next failure ∧
        raw = [report] ∧
        seen.flatMap (·.records.toList) =
          if profile.isNone then
            failure.toList.map (fun err => (o,⟨receipt.command,.denied err⟩)) ++ report.records.toList
          else
            failure.toList.map (fun err => (o,Windows.Restricted.denial err)) ++
              report.records.toList.map SlotTransfer.publicReceipt := by
  cases h with
  | silent | placeholder | ordinary => exact .inl rfl
  | reply finished =>
    refine .inr ⟨_,_,_,_,_,_,_,_,_,_,finished,rfl,?_⟩
    cases profile <;> simp [SlotTransfer.visible_ordinary,SlotTransfer.visible_restricted]

/-- A failed attempt never appends an output to the host. Its logical
history can nevertheless include a rejected callback, or a successful
callback followed by a failed commit. Only an attempted start can
create a first application history on the error path. -/
inductive Attempt (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (b : Batch σ μ ε ρ lim) (e : Error) :
    Option (Runtime.Config μ lim) → Option (Runtime.Config μ lim) →
    Option (Windows.Machine σ μ ε ρ lim) → List (Entry σ μ ε ρ lim) → Prop where
  | early {before : _} (why : EarlyFailure b e) :
      Attempt profile p mode b e before before b.1.runtime []
  | config {wire} (kind : Launching b.1) (session : b.1.session = some wire)
      (failed : negotiatedConfig b.1 wire = .error e) :
      Attempt profile p mode b e none none none []
  | launchError {wire settings} (kind : Launching b.1) (session : b.1.session = some wire)
      (config : negotiatedConfig b.1 wire = .ok settings)
      (failed : launch profile p settings mode true = .error e) :
      Attempt profile p mode b e none none none []
  | publication {wire settings m raw} (kind : Launching b.1) (session : b.1.session = some wire)
      (config : negotiatedConfig b.1 wire = .ok settings)
      (call : launch profile p settings mode true = .ok (m,raw))
      (failed : RuntimeBudget.Refused (prepared b.1 wire settings) m raw e) :
      Attempt profile p mode b e none (some settings) (some m) [⟨none,.start raw,m⟩]
  | budget {before last suffix : _} (kind : RuntimeBudget.Site b.1)
      (attempt : RuntimeBudget.Attempt profile p mode b.1 e last suffix) :
      Attempt profile p mode b e before before last suffix
  | slot {before m suffix : _} (kind : b.1.handlingSlot)
      (attempt : SlotTransfer.SlotAttempt profile p mode b.1 e m suffix) :
      Attempt profile p mode b e before before (some m) suffix

variable {last : Option (Windows.Machine σ μ ε ρ lim)}

theorem Attempt.fixed (h : Attempt profile p mode b e before after last suffix)
    (running : before.isSome = true) : after = before := by
  cases h <;> first | rfl | contradiction

/-- If an unsuccessful iteration has a raw report, it reached the
publication boundary. The application returned no exit code and the
host installed no result. Selection may have added an error record. -/
theorem Attempt.reports (h : Attempt profile p mode b e before after last suffix) :
    suffix.filterMap Entry.report? = [] ∨ ∃ host m raw report,
      suffix.filterMap Entry.report? = [raw] ∧ last = some m ∧ raw.exit = none ∧
      RuntimeBudget.Refused host m report e ∧
      (report = raw ∨ ∃ o receipt failure,
        report = SlotTransfer.augmented o receipt failure raw) := by
  cases h with
  | early | config | launchError => exact .inl rfl
  | publication _ _ _ _ failed => exact .inr ⟨_,_,_,_,rfl,rfl,failed.noExit,failed,.inl rfl⟩
  | budget _ attempt =>
    rcases attempt.reports with empty | ⟨host,m,raw,reports,final,failed⟩
    · exact .inl empty
    · exact .inr ⟨host,m,raw,raw,reports,final,failed.noExit,failed,.inl rfl⟩
  | slot _ attempt =>
    cases attempt with
    | misaddressed => exact .inl rfl
    | publication _ _ failed =>
      exact .inr ⟨_,_,_,_,rfl,rfl,by simpa only [SlotTransfer.augmented_exit] using failed.noExit,
        failed,.inr ⟨_,_,_,rfl⟩⟩

/-- Apply at the end of any admitted prefix. The logical endpoint
records the attempted history even when the backend returns only an error. -/
theorem multi_iteration_failure (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode before b.1.runtime entries) (failed : iteration b = .error e) :
    (∀ r, iteration b ≠ .ok r) ∧ ∃ after last suffix,
      Attempt profile p mode b e before after last suffix ∧
      Recorded profile p mode after last (entries ++ suffix) := by
  refine ⟨fun _ ok => by rw [failed] at ok; contradiction,?_⟩
  rcases failure_site failed with early | kind | budget | slot | granted
  · exact ⟨_,_,_,.early early,by simpa using prior⟩
  · obtain ⟨empty,_,_,wire,session,_⟩ := launch_ready kind
    rw [empty] at prior
    cases prior
    have why := launch_failed kind session failed
    rw [callbacks] at why
    rcases why with invalid | ⟨settings,config,rejected | ⟨m,raw,call,publication,_⟩⟩
    · exact ⟨_,_,_,.config kind session invalid,.empty⟩
    · exact ⟨_,_,_,.launchError kind session config rejected,.empty⟩
    · exact ⟨_,_,_,.publication kind session config call (RuntimeBudget.refused publication),
        .running (.start call)⟩
  · obtain ⟨_,last,suffix,attempt,history⟩ :=
      RuntimeBudget.multi_budget_failure callbacks prior budget failed
    exact ⟨_,last,suffix,.budget budget attempt,history⟩
  · obtain ⟨_,m,suffix,attempt,history⟩ :=
      SlotTransfer.multi_reply_failure callbacks prior slot failed
    exact ⟨_,_,suffix,.slot slot attempt,history⟩
  · exact absurd granted prior.not_granting

/-! ## Reaching a failed iteration in the bounded loop -/

variable {a : State σ μ ε ρ lim} {i : Input μ ρ} {n : Nat}
  {c d : Batch σ μ ε ρ lim} {xs : List (Edge σ μ ε ρ lim)}

/-- A possible prefix contains only yields. A done result cannot have
a later failing iteration within the same turn. -/
inductive Yields : Batch σ μ ε ρ lim → List (Edge σ μ ε ρ lim) → Batch σ μ ε ρ lim → Prop where
  | empty (b : _) : Yields b [] b
  | more {b c d xs : _} (call : iteration b = .ok (.yield c)) (tail : Yields c xs d) :
      Yields b ((b,.yield c) :: xs) d

theorem Yields.iterations (h : Yields b xs d) : Iterations xs.length b xs d := by
  induction h with
  | empty => exact .empty _
  | more call _ ih => exact .more call ih

theorem Yields.snoc (h : Yields b xs c) (call : iteration c = .ok (.yield d)) :
    Yields b (xs ++ [(c,.yield d)]) d := by
  induction h with
  | empty => exact .more call (.empty _)
  | more start _ ih => exact .more start (ih call)

theorem Yields.reached (h : Yields b xs c) (entry : Before s i b) : Before s i c := by
  induction h with
  | empty => exact entry
  | more start _ ih => exact ih (.more entry start)

theorem before_yields (h : Before s i b) :
    ∃ a xs, Admitted s i a ∧ Yields (initialBatch a) xs b := by
  induction h with
  | start got => exact ⟨_,[],got,.empty _⟩
  | more _ call ih =>
    obtain ⟨a,xs,got,tail⟩ := ih
    exact ⟨a,_,got,tail.snoc call⟩

private theorem error_prefix (ns : List Nat)
    (failed : forIn ns b (fun _ => iteration) = .error e) :
    ∃ xs d, Yields b xs d ∧ xs.length < ns.length ∧ iteration d = .error e := by
  induction ns generalizing b with
  | nil => simp [pure,Except.pure] at failed
  | cons x ns ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at failed
    cases call : iteration b with
    | error err =>
      rw [call] at failed
      cases failed
      exact ⟨[],b,.empty _,by simp,call⟩
    | ok r =>
      rw [call] at failed
      cases r with
      | done => contradiction
      | yield c =>
        obtain ⟨xs,d,steps,bound,last⟩ := ih failed
        exact ⟨_,d,.more call steps,Nat.succ_lt_succ bound,last⟩

private theorem Yields.error_loop (h : Yields b xs d) (ns : List Nat)
    (bound : xs.length < ns.length) (failed : iteration d = .error e) :
    forIn ns b (fun _ => iteration) = .error e := by
  induction h generalizing ns with
  | empty =>
    cases ns with
    | nil => simp at bound
    | cons => simp [failed,bind,Except.bind]
  | more call _ ih =>
    cases ns with
    | nil => simp at bound
    | cons x ns =>
      simp only [List.forIn_cons,bind,Except.bind,call]
      exact ih ns (Nat.succ_lt_succ_iff.mp bound) failed

/-- Exact failure correspondence, including the input guards and the
strict fuel test for the attempted edge. No error beyond a stop or after
the final unit of work is attributed to this turn. -/
theorem step_error_iff :
    step s i = .error e ↔ Admission.enter s i = .error e ∨
      ∃ a xs d, Admission.enter s i = .ok a ∧ Yields (initialBatch a) xs d ∧
        xs.length < ([:min lim.eventQueue a.cfg.quantum]).size ∧ iteration d = .error e := by
  rw [step_error]
  constructor
  · rintro (early | ⟨a,entry,failed⟩)
    · exact .inl early
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at failed
    obtain ⟨xs,d,steps,bound,last⟩ := error_prefix _ failed
    exact .inr ⟨a,xs,d,entry,steps,by simpa only [List.length_range'] using bound,last⟩
  · rintro (early | ⟨a,xs,d,entry,steps,bound,last⟩)
    · exact .inl early
    refine .inr ⟨a,entry,?_⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact steps.error_loop _ (by simpa only [List.length_range'] using bound) last

/-! ## Ordered history and report segments -/

/-- A trace over the exact edge list, with the established history at
each call. The tail starts after the head's logical entries, even when
the head contributes only a placeholder or no visible output. -/
inductive Chain (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) : Option (Runtime.Config μ lim) → List (Entry σ μ ε ρ lim) →
    List (Edge σ μ ε ρ lim) → Option (Runtime.Config μ lim) →
    List (Entry σ μ ε ρ lim) → List (Windows.Output μ ε) → Prop where
  | empty {before entries : _} : Chain profile p mode before entries [] before [] []
  | more {b r before entries middle after edits shown xs suffix seen : _}
      (ok : iteration b = .ok r) (callbacks : Callbacks profile p mode b.1)
      (prior : Recorded profile p mode before b.1.runtime entries)
      (head : Segment profile p mode b r before middle edits shown)
      (installed : Recorded profile p mode middle r.value.1.runtime (entries ++ edits))
      (appended : r.value.2.2.1.toList = b.2.2.1.toList ++ shown)
      (tail : Chain profile p mode middle (entries ++ edits) xs after suffix seen) :
      Chain profile p mode before entries ((b,r) :: xs) after (edits ++ suffix) (shown ++ seen)

/-- Per-edge projection, preserving placeholder positions and backend
refusals in order, including when two visible reports coincide. -/
inductive Aligned (profile : Option Windows.Restricted.Profile) :
    List (Edge σ μ ε ρ lim) → List (Windows.Output μ ε) → List (Windows.Output μ ε) → Prop where
  | empty : Aligned profile [] [] []
  | more {edge : Edge σ μ ε ρ lim} {xs raw shown rest seen : _}
      (head : Projection profile edge.1.1 raw shown)
      (tail : Aligned profile xs rest seen) :
      Aligned profile (edge :: xs) (raw ++ rest) (shown ++ seen)

theorem Chain.projected (h : Chain profile p mode before entries xs after suffix seen) :
    Aligned profile xs (suffix.filterMap Entry.report?) seen := by
  induction h with
  | empty => exact .empty
  | more _ _ _ head _ _ _ ih =>
    rw [List.filterMap_append]
    exact .more head.projected ih

theorem Chain.fixed (h : Chain profile p mode before entries xs after suffix seen)
    (running : before.isSome = true) : after = before := by
  induction h with
  | empty => rfl
  | more _ _ _ head _ _ _ ih =>
    have same := head.fixed running
    exact (ih (by rw [same]; exact running)).trans same

/-- Recover a particular handoff site and the installed history before
its invocation. The witness splits both logical entries and host reports
at the same edge in the trace. -/
theorem Chain.member {edge : Edge σ μ ε ρ lim}
    (h : Chain profile p mode before entries xs after suffix seen) (mem : edge ∈ xs) :
    ∃ pre post earlier edits later first shown rest start finish,
      xs = pre ++ edge :: post ∧ suffix = earlier ++ edits ++ later ∧
      seen = first ++ shown ++ rest ∧ iteration edge.1 = .ok edge.2 ∧
      Callbacks profile p mode edge.1.1 ∧
      Recorded profile p mode start edge.1.1.runtime (entries ++ earlier) ∧
      Segment profile p mode edge.1 edge.2 start finish edits shown ∧
      Recorded profile p mode finish edge.2.value.1.runtime (entries ++ earlier ++ edits) ∧
      Aligned profile pre (earlier.filterMap Entry.report?) first ∧
      Aligned profile post (later.filterMap Entry.report?) rest := by
  induction h with
  | empty => simp at mem
  | @more b r before entries middle after edits shown xs suffix seen ok fixed prior head installed _ tail ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · subst edge
      refine ⟨[],xs,[],edits,suffix,[],shown,seen,before,middle,rfl,rfl,rfl,ok,fixed,?_,head,?_,
        .empty,tail.projected⟩
      · simpa using prior
      · simpa using installed
    obtain ⟨pre,post,earlier,part,later,first,one,rest,start,finish,hx,he,ho,call,cb,old,seg,
      current,left,right⟩ := ih mem
    refine ⟨(b,r)::pre,post,edits ++ earlier,part,later,shown ++ first,one,rest,start,finish,
      ?_,?_,?_,call,cb,?_,seg,?_,?_,right⟩
    · rw [hx]; rfl
    · rw [he]; simp only [List.append_assoc]
    · rw [ho]; simp only [List.append_assoc]
    · rwa [← List.append_assoc]
    · simpa only [List.append_assoc] using current
    · rw [List.filterMap_append]
      exact .more head.projected left

/-- The real complete loop, including zero fuel and an early done.
Existing output and history prefixes are preserved. -/
theorem multi_loop_history (loop : Iterations n b xs d)
    (callbacks : Callbacks profile p mode b.1)
    (prior : Recorded profile p mode before b.1.runtime entries) :
    Callbacks profile p mode d.1 ∧ ∃ after suffix seen,
      Chain profile p mode before entries xs after suffix seen ∧
      Recorded profile p mode after d.1.runtime (entries ++ suffix) ∧
      d.2.2.1.toList = b.2.2.1.toList ++ seen := by
  induction loop generalizing before entries with
  | empty => exact ⟨callbacks,_,[],[],.empty,by simpa using prior,(List.append_nil _).symm⟩
  | stop ok =>
    obtain ⟨cb,middle,edits,shown,head,current,appended⟩ := multi_iteration_history callbacks prior ok
    refine ⟨cb,_,_,_,.more ok callbacks prior head current appended .empty,?_,?_⟩
    · simpa using current
    · simpa using appended
  | more ok _ ih =>
    obtain ⟨cb,middle,edits,shown,head,current,appended⟩ := multi_iteration_history callbacks prior ok
    obtain ⟨last,after,suffix,seen,tail,history,outputs⟩ := ih cb current
    refine ⟨last,_,_,_,.more ok callbacks prior head current appended tail,?_,?_⟩
    · rwa [← List.append_assoc]
    · exact outputs.trans ((congrArg (· ++ seen) appended).trans (List.append_assoc ..))

/-- These are the inner report fields consumed by the X11 adapter.
The outer Output.exit and display bytes have their own meanings. -/
def Stripped (report : Windows.Output μ ε) : Prop :=
  report.plan = ⟨false,none⟩ ∧ report.exit = none ∧ ∀ frame ∈ report.frames, frame.present = #[]

theorem disclosed_stripped (raw : Windows.Output μ ε) : Stripped (disclosed raw) := by
  rw [disclosed_eq]
  refine ⟨rfl,rfl,?_⟩
  intro frame mem
  obtain ⟨_,_,rfl⟩ := Array.mem_map.mp mem
  rfl

theorem Projection.stripped {raw : List (Windows.Output μ ε)}
    (h : Projection profile s raw seen) : ∀ report ∈ seen, Stripped report := by
  intro report mem
  cases h with
  | silent => contradiction
  | placeholder | ordinary | reply =>
    obtain rfl := List.mem_singleton.mp mem
    exact disclosed_stripped _

theorem Aligned.stripped {raw : List (Windows.Output μ ε)}
    (h : Aligned profile xs raw seen) : ∀ report ∈ seen, Stripped report := by
  induction h with
  | empty => simp
  | more head _ ih =>
    intro report mem
    exact (List.mem_append.mp mem).elim (head.stripped report) (ih report)

/-! ## Admission and finish bookends -/

/-- The host may discard the serialized slot while admitting a
disconnect. This precedes all logical entries of the scheduler. -/
def admissionEntries (s : State σ μ ε ρ lim) (i : Input μ ρ) :=
  Admission.afterInput s [] (Admission.disconnects i)

theorem admission_silent (s : State σ μ ε ρ lim) (i : Input μ ρ) :
    (admissionEntries s i).filterMap Entry.report? = [] := by
  unfold admissionEntries Admission.afterInput
  split
  · cases s.runtime <;> rfl
  · rfl

/-- What has actually been accumulated after admission and some number
of successful iterations. The report array can still be private to a
failing turn. -/
structure Accumulated (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) (i : Input μ ρ)
    (before : Option (Runtime.Config μ lim)) (entries : List (Entry σ μ ε ρ lim))
    (a : State σ μ ε ρ lim) (xs : List (Edge σ μ ε ρ lim)) (d : Batch σ μ ε ρ lim)
    (after : Option (Runtime.Config μ lim)) (edits : List (Entry σ μ ε ρ lim)) : Prop where
  admitted : Admitted s i a
  accepted : Admission.Accepted s a i
  initial : Recorded profile p mode before a.runtime (entries ++ admissionEntries s i)
  chain : Chain profile p mode before (entries ++ admissionEntries s i) xs after edits d.2.2.1.toList
  callbacks : Callbacks profile p mode d.1
  history : Recorded profile p mode after d.1.runtime (entries ++ (admissionEntries s i ++ edits))

theorem Accumulated.aligned (h : Accumulated profile p mode s i before entries a xs d after suffix) :
    Aligned profile xs ((admissionEntries s i ++ suffix).filterMap Entry.report?) d.2.2.1.toList := by
  rw [List.filterMap_append,admission_silent,List.nil_append]
  exact h.chain.projected

theorem accumulate (callbacks : Callbacks profile p mode s)
    (prior : Recorded profile p mode before s.runtime entries)
    (got : Admitted s i a) (loop : Iterations n (initialBatch a) xs d) :
    ∃ after edits, Accumulated profile p mode s i before entries a xs d after edits := by
  obtain ⟨accepted,initial⟩ := Admission.multi_admission_history got prior
  rw [input_append] at initial
  obtain ⟨fixed,after,edits,shown,chain,history,outputs⟩ :=
    multi_loop_history loop (callbacks.admitted got) initial
  change d.2.2.1.toList = shown at outputs
  subst shown
  exact ⟨after,edits,got,accepted,initial,chain,fixed,by rwa [← List.append_assoc]⟩

/-- The existing Before relation also permits prefixes beyond the
fuel limit or without the outer checks. The same invariant holds there. -/
theorem multi_prefix_history (callbacks : Callbacks profile p mode s)
    (prior : Recorded profile p mode before s.runtime entries) (pre : Before s i d) :
    ∃ a xs after edits, Yields (initialBatch a) xs d ∧
      Accumulated profile p mode s i before entries a xs d after edits := by
  obtain ⟨a,xs,got,steps⟩ := before_yields pre
  obtain ⟨after,edits,acc⟩ := accumulate callbacks prior got steps.iterations
  exact ⟨a,xs,after,edits,steps,acc⟩

/-- Keep the exact checked entrance, fuel, ordered edges, logical edits
and output projection of a successful bounded turn together. -/
structure Completed (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) (i : Input μ ρ)
    (before : Option (Runtime.Config μ lim)) (entries : List (Entry σ μ ε ρ lim))
    (xs : List (Edge σ μ ε ρ lim)) (t : State σ μ ε ρ lim) (out : Output μ ε)
    (after : Option (Runtime.Config μ lim)) (suffix : List (Entry σ μ ε ρ lim)) : Prop where
  trace : Trace s i xs t out
  loop : ∃ a d edits, Admission.enter s i = .ok a ∧
    Iterations ([:min lim.eventQueue a.cfg.quantum]).size (initialBatch a) xs d ∧
    Accumulated profile p mode s i before entries a xs d after edits ∧
    completeBatch d = .ok (t,out) ∧ suffix = admissionEntries s i ++ edits
  callbacks : Callbacks profile p mode t
  history : Recorded profile p mode after t.runtime (entries ++ suffix)
  aligned : Aligned profile xs (suffix.filterMap Entry.report?) out.outputs.toList

theorem multi_turn_history (callbacks : Callbacks profile p mode s)
    (prior : Recorded profile p mode before s.runtime entries) (trace : Trace s i xs t out) :
    ∃ after suffix, Completed profile p mode s i before entries xs t out after suffix := by
  obtain ⟨ok,a,got,d,loop,done⟩ := id trace
  obtain ⟨after,edits,acc⟩ := accumulate callbacks prior got loop
  obtain ⟨same,outputs⟩ := complete_presence done
  exact ⟨after,_,trace,⟨a,d,edits,entered_step ok got,loop,acc,done,rfl⟩,
    acc.callbacks.congr (complete_bindings done),by rw [same]; exact acc.history,
    by rw [outputs]; exact acc.aligned⟩

theorem multi_step_history (callbacks : Callbacks profile p mode s)
    (prior : Recorded profile p mode before s.runtime entries) (ok : step s i = .ok (t,out)) :
    ∃ xs after suffix, Completed profile p mode s i before entries xs t out after suffix := by
  obtain ⟨xs,trace⟩ := step_trace ok
  exact ⟨xs,multi_turn_history callbacks prior trace⟩

/-! ## Terminal attempts following successful prefixes -/

/-- A terminal attempt after an admitted prefix. The internal output
array belongs only to the successful yields. No prefix output becomes
the return value of the failed step. -/
structure Interrupted (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) (i : Input μ ρ)
    (before : Option (Runtime.Config μ lim)) (entries : List (Entry σ μ ε ρ lim))
    (a : State σ μ ε ρ lim) (xs : List (Edge σ μ ε ρ lim)) (d : Batch σ μ ε ρ lim)
    (e : Error) (after : Option (Runtime.Config μ lim))
    (last : Option (Windows.Machine σ μ ε ρ lim)) (suffix : List (Entry σ μ ε ρ lim)) : Prop where
  steps : Yields (initialBatch a) xs d
  failed : iteration d = .error e
  split : ∃ middle edits attempted,
    Accumulated profile p mode s i before entries a xs d middle edits ∧
    Attempt profile p mode d e middle after last attempted ∧
    suffix = (admissionEntries s i ++ edits) ++ attempted
  history : Recorded profile p mode after last (entries ++ suffix)

/-- A logical report beyond the successful prefix can only come from
a failed publication, including one annotated with a selection error.
It is kept separate from every earlier report in the output array. -/
theorem Interrupted.reports (h : Interrupted profile p mode s i before entries a xs d e after last suffix) :
    ∃ earlier attempted, suffix = earlier ++ attempted ∧
      Aligned profile xs (earlier.filterMap Entry.report?) d.2.2.1.toList ∧
      (attempted.filterMap Entry.report? = [] ∨ ∃ host m raw report,
        attempted.filterMap Entry.report? = [raw] ∧ last = some m ∧ raw.exit = none ∧
        RuntimeBudget.Refused host m report e ∧
        (report = raw ∨ ∃ o receipt failure,
          report = SlotTransfer.augmented o receipt failure raw)) := by
  obtain ⟨_,edits,attempted,acc,attempt,eq⟩ := h.split
  exact ⟨_,attempted,eq,acc.aligned,attempt.reports⟩

theorem interrupted (callbacks : Callbacks profile p mode s)
    (prior : Recorded profile p mode before s.runtime entries)
    (got : Admitted s i a) (steps : Yields (initialBatch a) xs d) (failed : iteration d = .error e) :
    ∃ after last suffix, Interrupted profile p mode s i before entries a xs d e after last suffix := by
  obtain ⟨middle,edits,acc⟩ := accumulate callbacks prior got steps.iterations
  obtain ⟨_,after,last,attempted,attempt,history⟩ :=
    multi_iteration_failure acc.callbacks acc.history failed
  exact ⟨after,last,_,steps,failed,⟨middle,edits,attempted,acc,attempt,rfl⟩,
    by rwa [← List.append_assoc]⟩

theorem multi_prefix_failure (callbacks : Callbacks profile p mode s)
    (prior : Recorded profile p mode before s.runtime entries)
    (pre : Before s i d) (failed : iteration d = .error e) :
    ∃ a xs after last suffix,
      Interrupted profile p mode s i before entries a xs d e after last suffix := by
  obtain ⟨a,xs,got,steps⟩ := before_yields pre
  exact ⟨a,xs,interrupted callbacks prior got steps failed⟩

/-- Recover the exact bounded error path from step itself. The error
may precede admission. Otherwise a successful checked entrance and a
strictly shorter sequence of yields led to the failed operation. -/
theorem multi_turn_failure (callbacks : Callbacks profile p mode s)
    (prior : Recorded profile p mode before s.runtime entries) (failed : step s i = .error e) :
    (∀ returned, step s i ≠ .ok returned) ∧
      ((Admission.enter s i = .error e ∧ ∀ a, Admission.enter s i ≠ .ok a) ∨
        ∃ a xs d after last suffix, Admission.enter s i = .ok a ∧
          xs.length < ([:min lim.eventQueue a.cfg.quantum]).size ∧ Before s i d ∧
          Interrupted profile p mode s i before entries a xs d e after last suffix) := by
  refine ⟨fun _ ok => by rw [failed] at ok; contradiction,?_⟩
  rcases step_error_iff.mp failed with early | ⟨a,xs,d,entry,steps,bound,err⟩
  · exact .inl ⟨early,(Admission.rejected early).2⟩
  have got := Admission.entered entry
  obtain ⟨after,last,suffix,h⟩ := interrupted callbacks prior got steps err
  exact .inr ⟨a,xs,d,after,last,suffix,entry,bound,steps.reached (.start got),h⟩

/-- Consecutive turns preserve the order of every edge and projection. -/
theorem Aligned.append {ys : List (Edge σ μ ε ρ lim)} {raw rest more : List (Windows.Output μ ε)}
    (left : Aligned profile xs raw seen) (right : Aligned profile ys rest more) :
    Aligned profile (xs ++ ys) (raw ++ rest) (seen ++ more) := by
  induction left with
  | empty => exact right
  | more head _ ih =>
    rw [List.cons_append,List.append_assoc,List.append_assoc]
    exact .more head ih

theorem Completed.fixed (h : Completed profile p mode s i before entries xs t out after suffix)
    (running : before.isSome = true) : after = before := by
  obtain ⟨_,_,_,_,_,acc,_⟩ := h.loop
  exact acc.chain.fixed running

theorem Interrupted.fixed (h : Interrupted profile p mode s i before entries a xs d e after last suffix)
    (running : before.isSome = true) : after = before := by
  obtain ⟨_,_,_,acc,attempt,_⟩ := h.split
  have same := acc.chain.fixed running
  exact (attempt.fixed (by rw [same]; exact running)).trans same


/-! ## Initialized runs of the connection -/

/-- Each link keeps its actual input and output, including turns that
produced no window reports. The entries index is cumulative. Discovery
starts without a machine and only a checked turn can extend the path. -/
inductive Path (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) :
    List (Windows.Output μ ε) → List (Edge σ μ ε ρ lim) → State σ μ ε ρ lim →
    Option (Runtime.Config μ lim) → List (Entry σ μ ε ρ lim) → Prop where
  | initial (callbacks : Callbacks profile p mode s) (empty : s.runtime = none) :
      Path profile p mode s [] [] s none []
  | more {seen xs t before entries i ys u out after suffix : _}
      (prior : Path profile p mode s seen xs t before entries)
      (turn : Completed profile p mode t i before entries ys u out after suffix) :
      Path profile p mode s (seen ++ out.outputs.toList) (xs ++ ys) u after (entries ++ suffix)

variable {u : State σ μ ε ρ lim} {ys : List (Edge σ μ ε ρ lim)}

theorem Path.execution (run : Path profile p mode s seen xs t before entries) :
    Execution s seen xs t := by
  induction run with
  | initial => exact .empty _
  | more _ turn ih => exact .more ih turn.trace

theorem Path.callbacks (run : Path profile p mode s seen xs t before entries) :
    Callbacks profile p mode t := by
  cases run with
  | initial cb => exact cb
  | more _ turn => exact turn.callbacks

theorem Path.history (run : Path profile p mode s seen xs t before entries) :
    Recorded profile p mode before t.runtime entries := by
  cases run with
  | initial _ empty => rw [empty]; exact .empty
  | more _ turn => exact turn.history

theorem Path.running {m : Windows.Machine σ μ ε ρ lim}
    (run : Path profile p mode s seen xs t before entries) (live : t.runtime = some m) :
    ∃ settings, before = some settings ∧ Run profile p settings mode true m entries := by
  have h := run.history
  rw [live] at h
  cases h with
  | running r => exact ⟨_,rfl,r⟩

theorem Path.aligned (run : Path profile p mode s seen xs t before entries) :
    Aligned profile xs (entries.filterMap Entry.report?) seen := by
  induction run with
  | initial => exact .empty
  | more _ turn ih =>
    rw [List.filterMap_append]
    exact ih.append turn.aligned

/-- Keep the history prefix when the driver supplies another input,
including a retry, a continuation with no new input, or disconnect. -/
theorem Path.extend (run : Path profile p mode s seen xs t before entries)
    (ok : step t i = .ok (u,out)) :
    ∃ ys after suffix, Completed profile p mode t i before entries ys u out after suffix ∧
      Path profile p mode s (seen ++ out.outputs.toList) (xs ++ ys) u after (entries ++ suffix) := by
  obtain ⟨_,_,_,turn⟩ := multi_step_history run.callbacks run.history ok
  exact ⟨_,_,_,turn,.more run turn⟩

/-- A chosen execution fixes every internal edge, including edges
that generated no publicly observable report. -/
theorem multi_execution_history (start : Discovering profile p cfg mode now ime s out)
    (run : Execution s seen xs t) :
    ∃ after entries, Path profile p mode s seen xs t after entries := by
  induction run with
  | empty => exact ⟨none,[],.initial start.callbacks start.runtime⟩
  | more _ trace ih =>
    obtain ⟨_,_,prior⟩ := ih
    obtain ⟨_,_,turn⟩ := multi_turn_history prior.callbacks prior.history trace
    exact ⟨_,_,.more prior turn⟩

/-- No trace, ledger equality, or application invariant is assumed.
The endpoint can still be discovering the display, or already stopped. -/
theorem multi_run_history (start : Discovering profile p cfg mode now ime s out)
    (run : Turns s seen t) :
    ∃ xs after entries, Path profile p mode s seen xs t after entries := by
  induction run with
  | refl => exact ⟨[],none,[],.initial start.callbacks start.runtime⟩
  | step _ ok ih =>
    obtain ⟨_,_,_,prior⟩ := ih
    obtain ⟨_,_,_,_,path⟩ := prior.extend ok
    exact ⟨_,_,_,path⟩

/-! ### What the history says about the clock of the display -/

private theorem mute_step {s : State σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}
    {m next : Windows.Machine σ μ ε ρ lim} {i : Windows.Input μ ρ} {out : Windows.Output μ ε}
    (known : Attended s.monitor entries)
    (mute : ∀ o raw, i = .native o raw → ∀ now, SecureAction.reading now raw = none) :
    Attended s.monitor (entries ++ [⟨some m,.step i out,next⟩]) := by
  obtain ⟨same,quiet⟩ := Windows.Machine.mute (m := m) (a := s.monitor) mute
  have h := known.input (m := m) (next := next) (i := i) (out := out) quiet
  rwa [same] at h

private theorem quiet_install (clear : Bool) (m : Windows.Machine σ μ ε ρ lim)
    {a : Option SecureAction.Arrival} {entries : List (Entry σ μ ε ρ lim)} (known : Attended a entries) :
    Attended a (afterInstall clear m entries) := by
  unfold afterInstall
  split
  · exact known.quiet fun e mem => by cases List.mem_singleton.mp mem; rfl
  · exact known

/-- A budget of the queue keeps the monitor of the loop and the history together. -/
theorem _root_.LeanGtk.X11.Multi.RuntimeBudget.Extension.attended {s t : State σ μ ε ρ lim}
    {m : Windows.Machine σ μ ε ρ lim} {report : Windows.Output μ ε} {entries suffix : List (Entry σ μ ε ρ lim)}
    (h : RuntimeBudget.Extension profile p mode s m t report suffix) (known : Attended s.monitor entries) :
    Attended t.monitor (entries ++ suffix) := by
  have joined (clear : Bool) (m : Windows.Machine σ μ ε ρ lim) (xs : List (Entry σ μ ε ρ lim)) :
      entries ++ afterInstall clear m xs = afterInstall clear m (entries ++ xs) := by
    cases clear <;> simp [afterInstall]
  cases h with
  | ignored _ path =>
    rw [List.append_nil]
    generalize eq : (none : Option (Windows.Input μ ρ)) = i at path
    cases path <;> exact known
  | stale _ _ dead =>
    obtain ⟨_,_,_,rfl,_⟩ := dead
    rw [List.append_nil]
    exact known
  | resume _ _ done =>
    unfold RuntimeBudget.resumeEntries
    rw [Hearing.commit done,joined]
    exact quiet_install _ _ (known.quiet fun e mem => by cases List.mem_singleton.mp mem; rfl)
  | step path _ done =>
    rw [Hearing.commit done,joined,← List.append_assoc]
    refine quiet_install _ _ ?_
    cases path with
    | tick kind =>
      have same : (Pacing.clearTick (s.timed m (s.now - s.epoch)).1).monitor = s.monitor := Hearing.timed _
      have known := known.quiet (more := Pacing.afterDrive [] m (s.timed m (s.now - s.epoch)).2
        (Pacing.source s (.clock (s.now - s.epoch)))) (by
          unfold Pacing.afterDrive
          split
          · simp
          · intro e mem; cases List.mem_singleton.mp mem; rfl)
      rw [← same] at known
      exact mute_step known fun _ _ no => nomatch no
    | @queued x skipped atRun picked current =>
      refine Hearing.input (s := Taking.consumed s x) (m := x.start m) (known.quiet ?_) x.input _ _
      dsimp only [Taking.beforeDelivery]
      unfold Pacing.afterDrive Taking.afterLate Taking.afterSkip
      repeat' split
      all_goals intro e mem
      all_goals simp only [List.nil_append,List.mem_append,List.mem_singleton,List.not_mem_nil,or_assoc] at mem
      all_goals
        first
          | (rcases mem with rfl | rfl | rfl <;> rfl)
          | (rcases mem with rfl | rfl <;> rfl)
          | (rcases mem with rfl; rfl)
    | adapter ready path =>
      rw [List.append_nil]
      generalize eq : some _ = i at path
      cases path with
      | inputMethod _ _ drained =>
        subst eq
        refine mute_step (s := {s with ime := some _}) known fun o raw same now => ?_
        obtain ⟨_,_,_,_,_,_,kind⟩ := InputMethod.State.drain_current drained
        rcases kind with ⟨_,_,_,_,_,key⟩ | ⟨_,text⟩
        · cases same.symm.trans key; rfl
        · cases same.symm.trans text; rfl
      | scale =>
        split at eq
        · cases eq
          exact mute_step (s := {s with session := some _}) known fun _ _ no => nomatch no
        · cases eq

private theorem quiet_input (s : State σ μ ε ρ lim) (stopped : Bool) {a : Option SecureAction.Arrival}
    {entries : List (Entry σ μ ε ρ lim)} (known : Attended a entries) :
    Attended a (entries ++ Admission.afterInput s [] stopped) := by
  rw [← input_append]
  unfold Admission.afterInput
  split
  · cases s.runtime
    · exact known
    · exact quiet_install _ _ known
  · exact known

/-- So does every step of the scheduler. -/
theorem Segment.attended (h : Segment profile p mode b r before after suffix seen) (ok : iteration b = .ok r)
    (known : Attended b.1.monitor entries) : Attended r.value.1.monitor (entries ++ suffix) := by
  have still (other : ¬ RuntimeBudget.Site b.1 ∧ ¬ b.1.granting) : Attended r.value.1.monitor entries := by
    rw [Hearing.iteration other.1 other.2 ok]
    exact known
  have join (clear : Bool) (m : Windows.Machine σ μ ε ρ lim) (xs : List (Entry σ μ ε ρ lim))
      (h : Attended r.value.1.monitor (entries ++ xs)) :
      Attended r.value.1.monitor (entries ++ afterInstall clear m xs) := by
    have eq : entries ++ afterInstall clear m xs = afterInstall clear m (entries ++ xs) := by
      cases clear <;> simp [afterInstall]
    rw [eq]
    exact quiet_install _ _ h
  cases h with
  | transport kind =>
    rw [List.append_nil]
    exact still (Hearing.others (.inl kind))
  | input kind path =>
    rw [Hearing.deferred path]
    exact quiet_input _ _ known
  | shutdown kind => rw [List.append_nil]; exact still (Hearing.others (.inr (.inr (.inl kind))))
  | drive kind drop =>
    refine (still (Hearing.others (.inr (.inr (.inr (.inl kind)))))).quiet fun e mem => ?_
    cases drop with
    | quiet => cases mem
    | completed => cases List.mem_singleton.mp mem; rfl
  | start kind =>
    refine join _ _ _ ((still (Hearing.others (.inr (.inl kind)))).quiet fun e mem => ?_)
    cases List.mem_singleton.mp mem; rfl
  | budget kind live extension => exact extension.attended known
  | slot kind step =>
    have known := still (Hearing.others (.inr (.inr (.inr (.inr kind)))))
    cases step with
    | submitted => rw [List.append_nil]; exact known
    | replied =>
      refine join _ _ _ (known.quiet fun e mem => ?_)
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · cases List.mem_singleton.mp mem; rfl

theorem Chain.attended (h : Chain profile p mode before entries xs after suffix seen)
    {b d : Batch σ μ ε ρ lim} {n : Nat} (loop : Iterations n b xs d)
    (known : Attended b.1.monitor entries) : Attended d.1.monitor (entries ++ suffix) := by
  induction h generalizing b n with
  | empty => cases loop; rw [List.append_nil]; exact known
  | more ok _ _ head _ _ rest ih =>
    rw [← List.append_assoc]
    cases loop with
    | stop => cases rest; rw [List.append_nil]; exact head.attended ok known
    | more _ tail => exact ih tail (head.attended ok known)

/-- An accepted input and any number of steps after it. -/
theorem Accumulated.attended {n : Nat} (h : Accumulated profile p mode s i before entries a xs d after suffix)
    (loop : Iterations n (initialBatch a) xs d) (known : Attended s.monitor entries) :
    Attended d.1.monitor (entries ++ (admissionEntries s i ++ suffix)) := by
  have start : Attended a.monitor (entries ++ admissionEntries s i) := by
    rw [Hearing.admitted h.admitted]
    exact quiet_input _ _ known
  rw [← List.append_assoc]
  exact h.chain.attended loop start

/-- In every run the monitor of the loop is the replay of the history, and the history has no late press. -/
theorem Path.attended (run : Path profile p mode s seen xs t before entries) (deaf : s.monitor = none) :
    Attended t.monitor entries := by
  induction run with
  | initial => rw [deaf]; exact .nil
  | more _ turn ih =>
    obtain ⟨a,d,edits,_,loop,acc,done,rfl⟩ := turn.loop
    rw [complete_monitor done]
    exact acc.attended loop ih

/-- Specialize to the actual initializers and host switches, including
the socket-only restricted connection. Startup itself adds no report. -/
theorem multi_host_history (opened : Opened p cfg name data mode now profile ime s out)
    (requested available paced latched : Bool)
    (run : Turns (((s.share (if profile.isSome then false else requested && available)).pace
      paced).latch latched) seen t) :
    out.outputs = #[] ∧ ∃ xs after entries,
      Path profile p mode (((s.share (if profile.isSome then false else requested && available)).pace
        paced).latch latched) seen xs t after entries ∧
      launches xs = t.runtime.isSome.toNat ∧ launches xs ≤ 1 ∧
      Recorded profile p mode after t.runtime entries ∧
      Aligned profile xs (entries.filterMap Entry.report?) seen := by
  have start := opened.host requested available paced latched
  obtain ⟨xs,after,entries,path⟩ := multi_run_history start run
  have count := launch_once opened _ paced latched path.execution
  exact ⟨start.reports,xs,after,entries,path,count.1,count.2,path.history,path.aligned⟩

/-- Recover the installed history at any scheduler edge. The visible
and logical reports on either side remain aligned across turn boundaries.
The admission edit (disconnect) can occur before the first edge, even
in a zero-fuel turn, and never contributes a report. -/
theorem Path.member {edge : Edge σ μ ε ρ lim}
    (run : Path profile p mode s seen xs t after entries) (mem : edge ∈ xs) :
    ∃ pre post earlier edits later first shown rest start finish,
      xs = pre ++ edge :: post ∧ entries = earlier ++ edits ++ later ∧
      seen = first ++ shown ++ rest ∧ iteration edge.1 = .ok edge.2 ∧
      Callbacks profile p mode edge.1.1 ∧
      Recorded profile p mode start edge.1.1.runtime earlier ∧
      Segment profile p mode edge.1 edge.2 start finish edits shown ∧
      Recorded profile p mode finish edge.2.value.1.runtime (earlier ++ edits) ∧
      Aligned profile pre (earlier.filterMap Entry.report?) first ∧
      Aligned profile post (later.filterMap Entry.report?) rest := by
  induction run with
  | initial => simp at mem
  | @more seen xs t before entries i ys u out after suffix prior turn ih =>
    rcases List.mem_append.mp mem with old | recent
    · obtain ⟨pre,post,earlier,edits,later,first,shown,rest,start,finish,hx,he,ho,call,cb,
        initial,seg,current,left,right⟩ := ih old
      refine ⟨pre,post ++ ys,earlier,edits,later ++ suffix,first,shown,rest ++ out.outputs.toList,
        start,finish,?_,?_,?_,call,cb,initial,seg,current,left,?_⟩
      · rw [hx,List.append_assoc,List.cons_append]
      · rw [he,List.append_assoc]
      · rw [ho,List.append_assoc]
      · rw [List.filterMap_append]
        exact right.append turn.aligned
    obtain ⟨a,d,part,_,_,acc,done,rfl⟩ := turn.loop
    obtain ⟨pre,post,earlier,edits,later,first,shown,rest,start,finish,hx,he,ho,call,cb,
      initial,seg,current,left,right⟩ := acc.chain.member recent
    refine ⟨xs ++ pre,post,_,edits,later,seen ++ first,shown,rest,start,finish,
      ?_,?_,?_,call,cb,initial,seg,current,?_,right⟩
    · rw [hx,List.append_assoc]
    · rw [he]; simp only [List.append_assoc]
    · rw [(complete_presence done).2,ho]; simp only [List.append_assoc]
    · rw [List.filterMap_append,List.filterMap_append,admission_silent,List.append_nil]
      exact prior.aligned.append left

/-- An admitted prefix, even when no result has yet been returned.
The second list of reports is private to this invocation. -/
theorem Path.admitted (run : Path profile p mode s seen xs t before entries)
    (pre : Before t i d) :
    ∃ a ys after edits, Yields (initialBatch a) ys d ∧
      Accumulated profile p mode t i before entries a ys d after edits ∧
      Aligned profile (xs ++ ys)
        ((entries ++ (admissionEntries t i ++ edits)).filterMap Entry.report?)
        (seen ++ d.2.2.1.toList) := by
  obtain ⟨_,_,_,_,steps,acc⟩ := multi_prefix_history run.callbacks run.history pre
  exact ⟨_,_,_,_,steps,acc,by rw [List.filterMap_append]; exact run.aligned.append acc.aligned⟩

/-- Also at every point within the next turn. -/
theorem Path.attended_before (run : Path profile p mode s seen xs t before entries) (deaf : s.monitor = none)
    (pre : Before t i d) :
    ∃ settings all, ∃ ys : List (Edge σ μ ε ρ lim), Recorded profile p mode settings d.1.runtime all ∧ Attended d.1.monitor all ∧
      Aligned profile ys (all.filterMap Entry.report?) (seen ++ d.2.2.1.toList) := by
  obtain ⟨_,_,_,_,steps,acc,aligned⟩ := run.admitted pre
  exact ⟨_,_,_,acc.history,acc.attended steps.iterations (run.attended deaf),aligned⟩

/-- Error classification from a reached state is exact. An early error
does not reach the loop. A late one has a strictly fuel-bounded prefix
and a final attempt, whose logical reports are described by
`Interrupted.reports`. No failed step supplies a new state or reports
to the driver. A fresh invocation on the old state uses `Path.extend`. -/
theorem Path.failure (run : Path profile p mode s seen xs t before entries) :
    step t i = .error e ↔
      ((Admission.enter t i = .error e ∧ ∀ a, Admission.enter t i ≠ .ok a) ∨
        ∃ a ys d after last suffix, Admission.enter t i = .ok a ∧
          ys.length < ([:min lim.eventQueue a.cfg.quantum]).size ∧ Before t i d ∧
          Interrupted profile p mode t i before entries a ys d e after last suffix) := by
  constructor
  · intro failed
    exact (multi_turn_failure run.callbacks run.history failed).2
  · rintro (early | ⟨a,ys,d,_,_,_,got,bound,_,attempt⟩)
    · exact step_error_iff.mpr (.inl early.1)
    exact step_error_iff.mpr (.inr ⟨a,ys,d,got,attempt.steps,bound,attempt.failed⟩)

end Iteration

namespace SlotTransfer

open Windows.History Installation WindowRoster

variable {entries : List (Entry σ μ ε ρ lim)} {m n : Windows.Machine σ μ ε ρ lim}
  {settings : Runtime.Config μ lim} {x : Owner × Commands.Receipt μ ε}
  {o : Owner} {r : Commands.Receipt μ ε}

/-- The most recent acquisition of this exact slot. Every later call
begins and ends with the same owner and receipt, so a cleared and reused
slot cannot borrow a witness from its previous occupant. -/
def Held (entries : List (Entry σ μ ε ρ lim)) (x : Owner × Commands.Receipt μ ε) : Prop :=
  ∃ pre entry post, entries = pre ++ entry :: post ∧ x ∈ entry.slots ∧
    ∀ e ∈ post, (e.prior.bind (·.clipboard)) = some x ∧ e.result.clipboard = some x

private theorem Held.extend (stage : Stage μ ε ρ lim) (current : n.clipboard = some x)
    (retained : ∀ y, m.clipboard = some y → n.clipboard = some y)
    (ih : m.clipboard = some x → Held entries x) :
    Held (entries ++ [⟨some m,stage,n⟩]) x := by
  cases old : m.clipboard with
  | none =>
    exact ⟨entries,_,[],rfl,by simp [Entry.slots,old,current],by simp⟩
  | some y =>
    cases Option.some.inj ((retained y old).symm.trans current)
    obtain ⟨pre,entry,post,rfl,took,kept⟩ := ih old
    refine ⟨pre,entry,post ++ [⟨some m,stage,n⟩],by simp, took,?_⟩
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact kept e earlier
    cases List.mem_singleton.mp last
    exact ⟨old,current⟩

private theorem host_slot {change : Change μ lim} (h : Between m change n)
    (current : n.clipboard = some x) : n.clipboard = m.clipboard := by
  cases h with
  | clipboard ok => rw [(Windows.completeClipboard_ok ok).2.2.2] at current; contradiction
  | paste ok => rw [(Windows.completePaste_ok ok).2.2.2.2.1] at current; contradiction
  | drop ok =>
    simp only [Windows.Machine.fileDrop,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    all_goals cases ok; rfl
  | discard => contradiction
  | drive | interrupt => rfl

/-- Initialization and preservation for every actual serialized run,
including rejected inputs and host-only transitions. -/
theorem held_slot (run : Run profile p settings mode true m entries)
    (slot : m.clipboard = some x) : Held entries x := by
  induction run with
  | start ok => exact ⟨[],_,[],rfl,by simp [Entry.slots,slot],by simp⟩
  | step _ ok ih =>
    obtain ⟨_,_,_,same,released⟩ := advance_release ok
    exact .extend _ slot (fun y old => released.retained y (same.trans old)) ih
  | @resume prior _ _ _ _ ok ih =>
    have released := proceed_release profile mode p prior
    rw [ok] at released
    exact .extend _ slot (fun y old =>
      released.retained y ((stage_channels profile mode p prior).2.trans old)) ih
  | host _ change ih =>
    exact .extend _ slot (fun _ old => (host_slot change slot).trans old) ih
  | rejected _ _ ih => exact .extend _ slot (fun _ old => old) ih

/-- The original application-side checks at the exact last acquisition.
Keep the staged queue, output, profile and every subsequent retention. -/
def WriteOrigin (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (entries : List (Entry σ μ ε ρ lim)) (o : Owner) (r : Commands.Receipt μ ε)
    (token : UserActivation) (text : String) : Prop :=
  r.request = .privileged token (.clipboardWrite text) ∧ r.command = .clipboardWrite token text ∧
    ∃ pre entry post input out,
      entries = pre ++ entry :: post ∧ (o,r) ∈ entry.slots ∧
      (∀ e ∈ post, e.prior.bind (·.clipboard) = some (o,r) ∧ e.result.clipboard = some (o,r)) ∧
      entry.budget? p settings true = some input ∧ entry.report? = some out ∧
      let source := (staged profile mode p input).1
      Released profile source entry.result out ∧ (o,r.command) ∈ source.waiting ∧
      (∀ cfg, profile = some cfg → Capability.command r.command ∈ cfg.policy.grants) ∧
      source.state.roster.live o = true ∧
      ∃ w, source.state.windows[o]? = some w ∧ w.host.route.activation.accepts lim token = true

variable {token : UserActivation} {op : Privileged} {text : String}
  {wire w : MultiSession.State lim}

/-- In particular, an arbitrary privileged receipt found in an occupied
slot is a write. Its command cannot differ from the queued token or text. -/
theorem write_origin (run : Run profile p settings mode true m entries)
    (slot : m.clipboard = some (o,r)) (ask : r.request = .privileged token op) :
    ∃ text, op = .clipboardWrite text ∧ WriteOrigin profile p settings mode entries o r token text := by
  obtain ⟨pre,entry,post,split,took,kept⟩ := held_slot run slot
  have mem : entry ∈ entries := by rw [split]; simp
  obtain ⟨input,out,source,report,released,checked,kind⟩ :=
    run.release_checked mem (x := (o,r)) (.inr took) ask
  obtain ⟨text,rfl⟩ := kind took
  obtain ⟨command,waiting,granted,live,stored⟩ := checked _ _ ask
  exact ⟨text,rfl,ask,command,pre,entry,post,input,out,split,took,kept,source,report,
    released,waiting,granted,live,stored⟩

/-- Rechecking the stored ledger at submission recovers an actual validated
mint, with its original timestamp and the larger of both clock samples. -/
theorem checked_mint {ledger : Activation.State} {now : Instant}
    (run : Run profile p settings mode true m entries) (stored : ledger? m o = some ledger)
    (accepted : (ledger.tick lim now).accepts lim token = true) :
    ∃ issued, ValidatedMint profile mode p settings true entries o token issued ∧
      issued ≤ ledger.now ∧ max ledger.now now ≤ issued + lim.activationWindow := by
  obtain ⟨issued,record,_,deadline⟩ := (Activation.State.accepts_iff ..).mp accepted
  have initial := ledger.tick_recorded lim now record
  have replay := run.ledger_eq stored
  rw [replay] at initial
  have mint := Activation.Trace.recorded initial
  have live : ledger.accepts lim token = true := by
    rw [replay,mint.accepts_iff,← replay]
    exact Nat.le_trans (Nat.le_max_left _ _) deadline
  obtain ⟨stamp,valid,bound,_⟩ := (run.accepts_iff_validated stored token).mp live
  cases mint.same_time valid.mint
  exact ⟨_,valid,bound,deadline⟩

/-- Evidence for one selected write at the X11 submission boundary. -/
def VerifiedClaim (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (entries : List (Entry σ μ ε ρ lim)) (s : State σ μ ε ρ lim)
    (wire : MultiSession.State lim) (m : Windows.Machine σ μ ε ρ lim)
    (o : Owner) (r : Commands.Receipt μ ε) (w : MultiSession.State lim)
    (token : UserActivation) (op : Privileged) : Prop :=
    ∃ text ledger payload issued, op = .clipboardWrite text ∧
      WriteOrigin profile p settings mode entries o r token text ∧
      m.state.roster.live o = true ∧ ledger? m o = some ledger ∧
      (ledger.tick lim (s.now-s.epoch)).accepts lim token = true ∧
      ValidatedMint profile mode p settings true entries o token issued ∧
      issued ≤ ledger.now ∧ max ledger.now (s.now-s.epoch) ≤ issued + lim.activationWindow ∧
      payload.text = text ∧ payload.bytes = Utf8.encode text ∧
      wire.submitSelection o s.selectionTag .clipboard (.claim payload) = .ok w

/-- After any intervening host edits and budgets, an actual privileged
handoff is a claim for exactly the UTF-8 text authorized at acquisition.
The wire accepted it under the same full window generation and tag. -/
theorem Handoff.privileged (sent : Handoff s wire m o r w)
    (run : Run profile p settings mode true m entries) (ask : r.request = .privileged token op) :
    VerifiedClaim profile p settings mode entries s wire m o r w token op := by
  obtain ⟨text,rfl,origin⟩ := write_origin run sent.slot.slot ask
  obtain ⟨ledger,command,checked,call⟩ := sent.checked
  rcases checked.classified with ⟨payload,rfl,_⟩ | ⟨rfl,_⟩
  · obtain ⟨other,actual,_,req,_,accepted,_,_,_,exactText,bytes⟩ := checked.write
    have same := ask.symm.trans req
    injection same with sameToken sameOp
    cases sameToken
    cases sameOp
    obtain ⟨issued,valid,bounds⟩ := checked_mint run checked.stored accepted
    exact ⟨text,ledger,payload,issued,rfl,origin,checked.live,checked.stored,accepted,valid,
      bounds.1,bounds.2,exactText,bytes,call⟩
  · rcases checked.read with ⟨⟨_,eq⟩,_⟩ | ⟨⟨_,eq⟩,_⟩ <;> rw [ask] at eq <;> contradiction

variable {seen : List (Windows.Output μ ε)} {xs : List (Edge σ μ ε ρ lim)}
  {after : Option (Runtime.Config μ lim)} {edge : Edge σ μ ε ρ lim}

/-- Start from the scheduler's submission observation, without assuming a
slot, policy grant or replay equality. Recover the installed history prefix
and classify the actual operation. Only a write has a gesture requirement. -/
theorem path_submission (path : Iteration.Path profile p mode s seen xs t after entries)
    (mem : edge ∈ xs) (sent : Submission edge) :
    ∃ earlier settings wire m o r w, earlier <+: entries ∧
      Run profile p settings mode true m earlier ∧ Handoff edge.1.1 wire m o r w ∧
      edge.2.value.1.session = some w ∧ edge.2.value.1.runtime = some m ∧
      edge.2.value.1.selectionTag = edge.1.1.selectionTag ∧
      (∀ cfg, profile = some cfg → ∃ cap, Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants) ∧
      ((∃ token text, VerifiedClaim profile p settings mode earlier edge.1.1 wire m o r w
          token (.clipboardWrite text)) ∨
       ((∃ k, r.request = .clipboardRead k) ∨ (∃ ticket, r.request = .fieldPaste ticket)) ∧
          wire.submitSelection o edge.1.1.selectionTag .clipboard (.read .utf8) = .ok w) := by
  obtain ⟨_,_,earlier,edits,later,_,_,_,_,_,_,order,_,ok,callbacks,prior,_⟩ :=
    path.member mem
  obtain ⟨_,_,_,tag,wire,m,o,r,w,settings,hit,session,runtime,_,run,grant⟩ :=
    multi_selection_history callbacks prior ok sent
  refine ⟨earlier,settings,wire,m,o,r,w,⟨edits ++ later,by rw [order,List.append_assoc]⟩,
    run,hit,session,runtime,tag,grant,?_⟩
  obtain ⟨_,_,checked,wireCall⟩ := hit.checked
  rcases checked.classified with ⟨payload,rfl,_⟩ | ⟨rfl,_⟩
  · obtain ⟨token,text,_,req,_⟩ := checked.write
    exact .inl ⟨token,text,hit.privileged run req⟩
  · exact .inr ⟨checked.read.imp And.left And.left,wireCall⟩

/-- A later successful claim cannot use a stale gesture, including when
a different gesture now authorizes the same text. -/
theorem Selected.expired {issued : Instant}
    (slot : Selected s wire m o r) (run : Run profile p settings mode true m entries)
    (fresh : s.awaiting = false) (ask : r.request = .privileged token op)
    (valid : ValidatedMint profile mode p settings true entries o token issued)
    (late : issued + lim.activationWindow < s.now-s.epoch) :
    ∃ e, s.submit wire m o r = .error e ∧ Refusal s wire m o r e := by
  cases call : s.submit wire m o r with
  | error e => exact ⟨e,rfl,submit_failed call⟩
  | ok w =>
    obtain ⟨allow,checked⟩ := submit_iff.mp call
    have sent : Handoff s wire m o r w := ⟨slot,fresh,allow,checked⟩
    obtain ⟨_,ledger,_,time,_,_,_,_,_,mint,_,deadline,_⟩ := sent.privileged run ask
    rw [← valid.mint.same_time mint.mint] at deadline
    exact absurd (Nat.le_trans (Nat.le_max_right _ _) deadline) (Nat.not_le.mpr late)

/-- Write completion, immediate or delayed, never injects a paste or
message. Any subsequent resume starts with the exact slot-free machine.
The original error and completion error can differ after retirement. -/
theorem Finished.write_cleanup {answer : Result (SelectionWire.Value lim)}
    {edit : Change μ lim} {failure : Option Error}
    (done : Finished s wire m o r w answer edit n failure)
    (ask : r.request = .privileged token (.clipboardWrite text)) :
    edit = .clipboard o none ∧ n = {m with clipboard := none} ∧ n.todo = [] ∧
    ((answer = .ok .owned ∧ m.state.roster.live o = true ∧ failure = none) ∨
     ∃ e, failure = some e ∧ Rejection m o r answer e) := by
  have idle : m.todo = [] := by simpa [Windows.Machine.busy] using done.slot.idle
  cases done.resolution with
  | rejected why =>
    exact ⟨by simp [emptyEdit,ask,Commands.Request.ticket?],rfl,idle,
      .inr ⟨_,congrArg some (Clipboard.told_program (by rw [ask]; rfl) _),why⟩⟩
  | owned live _ => exact ⟨rfl,rfl,idle,.inl ⟨rfl,live,rfl⟩⟩
  | read _ eq | field _ eq => rw [ask] at eq; contradiction

/-- Every completed write branch outside a submission has a real previous
acquisition. Immediate refusals feed the actual failure into completion.
Collected answers must match the full owner, transaction and channel. The
next budget may fill a new slot, so clearing is stated before that budget. -/
theorem path_write_cleanup (path : Iteration.Path profile p mode s seen xs t after entries)
    (mem : edge ∈ xs) (kind : edge.1.1.handlingSlot) (absent : ¬ Submission edge)
    (observed : edge.1.1.runtime.bind (·.clipboard) = some (o,r))
    (ask : r.request = .privileged token op) :
    ∃ earlier settings wire m session answer failure text rt raw,
      earlier <+: entries ∧ Run profile p settings mode true m earlier ∧
      op = .clipboardWrite text ∧ WriteOrigin profile p settings mode earlier o r token text ∧
      Finished edge.1.1 wire m o r session answer (.clipboard o none)
        {m with clipboard := none} failure ∧
      proceed profile p {m with clipboard := none} mode = (rt,raw) ∧
      Committed (released edge.1.1 session) rt (augmented o r failure raw) edge.2.value.1 ∧
      edge.2.value.1.selectionTag = edge.1.1.selectionTag + 1 ∧ edge.2.value.1.awaiting = false ∧
      ((edge.1.1.awaiting = false ∧ failure.isSome = true ∧
        ∃ e, answer = .error e ∧ edge.1.1.submit wire m o r = .error e ∧ Refusal edge.1.1 wire m o r e) ∨
       (edge.1.1.awaiting = true ∧ ∃ c installed, wire.selections.completion = some c ∧
        Addressed edge.1.1 o c ∧ c.result = answer ∧ edge.2.value.1.session = some installed ∧
        installed.selections.completion = none)) := by
  obtain ⟨_,_,earlier,edits,later,_,_,_,_,_,_,order,_,ok,callbacks,prior,_⟩ :=
    path.member mem
  obtain ⟨_,_,_,slot,_,_⟩ := multi_reply_history callbacks prior kind ok
  cases slot with
  | submitted _ _ _ pending => exact absurd ⟨kind,pending⟩ absent
  | @replied wire m owner receipt session answer edit next failure rt raw done resume commit =>
    rw [done.slot.runtime,Option.bind_some,done.slot.slot] at observed
    cases observed
    obtain ⟨settings,_,run⟩ := RuntimeBudget.recorded_run prior done.slot.runtime
    obtain ⟨text,rfl,origin⟩ := write_origin run done.slot.slot ask
    obtain ⟨rfl,rfl,_,outcome⟩ := done.write_cleanup ask
    obtain ⟨tag,idle,installed,linked,same⟩ := released_commit commit
    refine ⟨earlier,settings,wire,m,session,answer,failure,text,rt,raw,
      ⟨edits ++ later,by rw [order,List.append_assoc]⟩,run,rfl,origin,done,resume,commit,tag,idle,?_⟩
    cases done.response with
    | immediate fresh call refused =>
      refine .inl ⟨fresh,?_,_,rfl,call,refused⟩
      rcases outcome with ⟨eq,_⟩ | ⟨_,rfl,_⟩
      · contradiction
      · rfl
    | collected pending found _ cleared address =>
      exact .inr ⟨pending,_,installed,found,address,rfl,linked,by rw [same,cleared]⟩

/-- A privileged receipt observed at a particular submission has a
checked origin and a live gesture in the actual history ending before
that edge. No handoff or ledger correspondence is required as input. -/
theorem path_privileged (path : Iteration.Path profile p mode s seen xs t after entries)
    (mem : edge ∈ xs) (sent : Submission edge)
    (observed : edge.1.1.runtime.bind (·.clipboard) = some (o,r))
    (ask : r.request = .privileged token op) :
    ∃ earlier settings wire m w, earlier <+: entries ∧
      Run profile p settings mode true m earlier ∧ Handoff edge.1.1 wire m o r w ∧
      edge.2.value.1.session = some w ∧ edge.2.value.1.runtime = some m ∧
      edge.2.value.1.selectionTag = edge.1.1.selectionTag ∧
      VerifiedClaim profile p settings mode earlier edge.1.1 wire m o r w token op := by
  obtain ⟨earlier,settings,wire,m,owner,receipt,w,pre,run,hit,session,runtime,tag,_⟩ :=
    path_submission path mem sent
  rw [hit.slot.runtime,Option.bind_some,hit.slot.slot] at observed
  cases observed
  exact ⟨earlier,settings,wire,m,w,pre,run,hit,session,runtime,tag,hit.privileged run ask⟩

end SlotTransfer
end LeanGtk.X11.Multi

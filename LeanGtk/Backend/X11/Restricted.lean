import LeanGtk.Backend.X11.Multi

/-! # Logical X11 handoffs (Plan.md §4.11 C-0, C-5, review/PLAN.md §1b)

The transport can submit a request, handle its completion and submit another
one in a single call. A comparison of the two endpoint slots would miss work.
These witnesses follow the actual loop, including early stops. No trace is
stored in the program. Incoming selection traffic and outgoing protocol
replies do not in themselves mean the application submitted a request.
-/

namespace LeanGtk.X11.Multi

variable {σ μ ε ρ : Type} {lim : Limits}

/-- A proof witness for one iteration, including the accumulator on each side. -/
abbrev Edge (σ μ ε ρ : Type) (lim : Limits) :=
  Batch σ μ ε ρ lim × ForInStep (Batch σ μ ε ρ lim)

/-- Exact iteration order, stopping immediately on a done result. -/
inductive Iterations : Nat → Batch σ μ ε ρ lim → List (Edge σ μ ε ρ lim) →
    Batch σ μ ε ρ lim → Prop where
  | empty (b) : Iterations 0 b [] b
  | stop {n b c} (ok : iteration b = .ok (.done c)) :
      Iterations (n+1) b [(b,.done c)] c
  | more {n b c d xs} (ok : iteration b = .ok (.yield c)) (tail : Iterations n c xs d) :
      Iterations (n+1) b ((b,.yield c) :: xs) d

/-- An accepted input, every internal iteration, and the actual returned
batch. The step equality includes the outer checks before admission. -/
def Trace (s : State σ μ ε ρ lim) (i : Input μ ρ) (xs : List (Edge σ μ ε ρ lim))
    (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  step s i = .ok (t,out) ∧ ∃ a, Admitted s i a ∧ ∃ last,
    Iterations ([:min lim.eventQueue a.cfg.quantum]).size
      (a,ByteArray.empty,#[],#[],[],#[]) xs last ∧ completeBatch last = .ok (t,out)

private theorem iterations_of_loop (ns : List Nat) (b last : Batch σ μ ε ρ lim)
    (ok : forIn ns b (fun _ => iteration) = .ok last) :
    ∃ xs, Iterations ns.length b xs last := by
  induction ns generalizing b with
  | nil =>
    simp only [List.forIn_nil,pure,Except.pure] at ok
    cases ok
    exact ⟨_,.empty _⟩
  | cons x ns ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at ok
    cases h : iteration b with
    | error e => simp [h] at ok
    | ok r =>
      rw [h] at ok
      cases r with
      | done c => cases ok; exact ⟨_,.stop h⟩
      | yield c =>
        obtain ⟨xs,tail⟩ := ih c ok
        exact ⟨_,.more h tail⟩

/-- Every successful step admits a complete trace of all its iterations. -/
theorem step_trace {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : ∃ xs, Trace s i xs t out := by
  obtain ⟨a,admitted,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  obtain ⟨xs,history⟩ := iterations_of_loop _ _ _ loop
  exact ⟨xs,ok,a,admitted,last,by simpa only [List.length_range'] using history,done⟩

/-- Every recorded edge actually executed and still has the original host bindings. -/
theorem Iterations.member {n : Nat} {b last : Batch σ μ ε ρ lim}
    {xs : List (Edge σ μ ε ρ lim)} {e : Edge σ μ ε ρ lim}
    (run : Iterations n b xs last) (mem : e ∈ xs) :
    iteration e.1 = .ok e.2 ∧ e.1.1.bindings = b.1.bindings := by
  induction run with
  | empty => simp at mem
  | stop ok =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨ok,rfl⟩
  | more ok _ ih =>
    rcases List.mem_cons.mp mem with h | h
    · subst e; exact ⟨ok,rfl⟩
    · obtain ⟨call,same⟩ := ih h
      exact ⟨call,same.trans (iteration_bindings ok)⟩

/-- A slot transition that left an outstanding transfer. Other transport
iterations, including unrelated incoming selection events, are distinct. -/
def Submission (e : Edge σ μ ε ρ lim) : Prop :=
  e.1.1.handlingSlot ∧ e.2.value.1.awaiting = true

/-- Every such occurrence in the trace came from the live submission
function. The slot's actual decision passed the policy fixed on entry. -/
theorem Trace.submission {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    {xs : List (Edge σ μ ε ρ lim)} {e : Edge σ μ ε ρ lim} {cfg : Windows.Restricted.Profile}
    (h : Trace s i xs t out) (profile : s.profile? = some cfg)
    (mem : e ∈ xs) (sent : Submission e) :
    let before := e.1.1
    let after := e.2.value.1
    ∃ wire rt o r w cap, before.session = some wire ∧ before.runtime = some rt ∧
      rt.clipboard = some (o,r) ∧ before.awaiting = false ∧
      before.submit wire rt o r = .ok w ∧ after.session = some w ∧
      Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants := by
  obtain ⟨_,a,admitted,last,run,_⟩ := h
  obtain ⟨call,same⟩ := run.member mem
  have fixed : e.1.1.profile? = some cfg :=
    (congrArg (fun b => b.2.1) (same.trans (admitted_bindings admitted))).trans profile
  obtain ⟨_,ok⟩ := iteration_slot sent.1 call
  obtain ⟨wire,rt,o,r,w,session,runtime,slot,idle,sub,after⟩ := clipboard_submitted ok sent.2
  obtain ⟨cap,kind,allowed⟩ := (submit_checked fixed sub).1
  exact ⟨wire,rt,o,r,w,cap,session,runtime,slot,idle,sub,after,kind,allowed⟩

/-- All three entry points for the chosen program, including initial
commands before its first frame. The clipboard is serialized from startup. -/
def Configured (s : State σ μ ε ρ lim) (cfg : Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) : Prop :=
  s.bindings = ((fun m input => Windows.Restricted.stepMachine cfg p m input mode),
    some cfg,(fun settings => do
      let (session,first) ← Windows.Restricted.start cfg p settings mode true
      pure (session.machine,first)),(fun m => Windows.Restricted.resumeMachine cfg p m mode))

/-- Initialization installs the selected profile before discovery and
starts without an application machine or any submitted transfer. -/
theorem startRestricted_profile {cfg : Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {config : Backend.Config μ lim} {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : startRestricted cfg p config name data mode now = .ok (s,out)) :
    Configured s cfg p mode ∧ s.profile? = some cfg ∧ s.runtime = none ∧ s.awaiting = false ∧ out.outputs = #[] := by
  simp only [startRestricted,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v normal
  cases ok
  simp only [start,bind,Except.bind,pure,Except.pure] at normal
  repeat' split at normal
  all_goals first | contradiction | (cases normal; exact ⟨rfl,rfl,rfl,rfl,rfl⟩)

/-- A step never swaps the profile, even on shutdown or a lost connection. -/
theorem step_profile {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : t.profile? = s.profile? :=
  congrArg (fun b => b.2.1) (step_bindings ok)

/-- A successful call through the actual stored launch binding returns the
machine and output of restricted startup with clipboard serialization. -/
theorem Configured.launch {s : State σ μ ε ρ lim} {cfg : Windows.Restricted.Profile}
    {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {settings : Runtime.Config μ lim}
    {m : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (fixed : Configured s cfg p mode)
    (call : s.bindings.2.2.1 settings = .ok (m,out)) :
    ∃ session, Windows.Restricted.start cfg p settings mode true = .ok (session,out) ∧
      session.machine = m := by
  rw [fixed] at call
  simp only [bind,Except.bind,pure,Except.pure] at call
  split at call
  · contradiction
  rename_i v ok
  obtain ⟨session,first⟩ := v
  cases call
  exact ⟨session,ok,rfl⟩

/-- A prefix at which iteration may be attempted. This overapproximates
the turn by dropping the fuel bound and the outer input guards. Each
individual transition is genuine. No successful return of the enclosing
step is assumed, so failed turns are covered as well. -/
inductive Before (s : State σ μ ε ρ lim) (i : Input μ ρ) : Batch σ μ ε ρ lim → Prop where
  | start {a} (got : Admitted s i a) : Before s i (a,ByteArray.empty,#[],#[],[],#[])
  | more {b c} (prefixOK : Before s i b) (call : iteration b = .ok (.yield c)) : Before s i c

/-- Every intermediate call in the exact production trace has such a prefix. -/
theorem Iterations.before {s : State σ μ ε ρ lim} {i : Input μ ρ}
    {n : Nat} {b last : Batch σ μ ε ρ lim} {xs : List (Edge σ μ ε ρ lim)}
    {e : Edge σ μ ε ρ lim} (run : Iterations n b xs last)
    (start : Before s i b) (mem : e ∈ xs) : Before s i e.1 := by
  induction run with
  | empty => simp at mem
  | stop => cases List.mem_singleton.mp mem; exact start
  | more ok _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact start
    · exact ih (.more start ok) tail

/-- A retry, even before a failed iteration, keeps the selected bindings
and all earlier decisions. The slot belongs to the same fixed profile. -/
theorem Before.allowed {s : State σ μ ε ρ lim} {i : Input μ ρ}
    {cfg : Windows.Restricted.Profile} {b : Batch σ μ ε ρ lim}
    (run : Before s i b) (entry : Authority.Entries cfg s) (slot : Authority.Slot cfg s) :
    b.1.bindings = s.bindings ∧ Authority.BatchAllowed cfg b := by
  induction run with
  | start got => exact ⟨admitted_bindings got,Authority.admitted slot got,by simp⟩
  | more _ call ih =>
    refine ⟨(iteration_bindings call).trans ih.1,Authority.iteration_allowed ?_ ih.2 call⟩
    unfold Authority.Entries
    rw [ih.1]
    exact entry

/-- Each successful iteration of a trace has permitted accumulator entries
on both sides, including internal actions that do not finish the step. -/
theorem Trace.allowed {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    {xs : List (Edge σ μ ε ρ lim)} {e : Edge σ μ ε ρ lim} {cfg : Windows.Restricted.Profile}
    (h : Trace s i xs t out) (entry : Authority.Entries cfg s) (slot : Authority.Slot cfg s)
    (mem : e ∈ xs) :
    e.1.1.bindings = s.bindings ∧ e.2.value.1.bindings = s.bindings ∧
      Authority.BatchAllowed cfg e.1 ∧ Authority.BatchAllowed cfg e.2.value := by
  obtain ⟨_,_,got,_,run,_⟩ := h
  obtain ⟨fixed,old⟩ := (run.before (.start got) mem).allowed entry slot
  have ok := (run.member mem).1
  refine ⟨fixed,(iteration_bindings ok).trans fixed,old,Authority.iteration_allowed ?_ old ok⟩
  unfold Authority.Entries
  rw [fixed]
  exact entry

end LeanGtk.X11.Multi

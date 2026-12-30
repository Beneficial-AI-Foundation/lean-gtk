import LeanGtk.App.ActivationReplay
import LeanGtk.App.Windows
import LeanGtk.App.Fast.Latency

/-!
# Initialized window histories (Plan.md §4.11 C-0, C-1, review/PLAN.md §3a)

A logical record of calls at the window machine boundary. No driver accumulates
this list. A budget retains its input and full result before the backend strips
frames, prepends errors or starts transfers. An output is a decision, not a
witness that the host acted on it.

The program, mode, profile and startup arguments stay fixed. A host can offer
arbitrary inputs at this boundary. Which calls a particular transport makes,
including the origin of a callback and when it stops, requires a refinement
from that transport. There is no transition for installing a supplied ledger.
-/

namespace LeanGtk.Windows.History
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The two production launches, with the restricted session unpacked as in the
X11 adapter. An error creates no machine and hence no initialized history. -/
def launch (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool) :
    Result (Machine σ μ ε ρ lim × Output μ ε) :=
  match profile with
  | none => Windows.start p cfg mode serialize
  | some policy => do
    let (session,out) ← Restricted.start policy p cfg mode serialize
    return (session.machine,out)

/-- Input admission and its first budget, including clock, reopen and quit.
Busy and stale input errors come from the chosen implementation. -/
def advance (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (input : Input μ ρ) (mode : Runtime.Mode μ) :
    Result (Machine σ μ ε ρ lim × Output μ ε) :=
  match profile with
  | none => Windows.step p m input mode
  | some policy => Restricted.stepMachine policy p m input mode

/-- The backend can also resume after an idle clipboard completion. -/
def proceed (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) : Machine σ μ ε ρ lim × Output μ ε :=
  match profile with
  | none => Windows.resume p m mode
  | some policy => Restricted.resumeMachine policy p m mode

/-- Machine updates performed outside a message budget. A clipboard callback
carries the message supplied to the machine, not a claim of permission. -/
inductive Change (μ : Type) (lim : Limits) where
  | clipboard (owner : Owner) (message : Option μ)
  | paste (owner : Owner) (text : Option String)
  | drop (owner : Owner) (files : FileDrop.Drop lim)
  | drive (source : Scheduler.Drive)
  | interrupt (owner : Owner)
  | discard

/-- The successful completion and drop calls, frame scheduling, latch reset
and slot clearing on stop or exit. Even a departure still in the window map
is protected against arbitrary edits. -/
inductive Between (m : Machine σ μ ε ρ lim) : Change μ lim → Machine σ μ ε ρ lim → Prop where
  | clipboard {o msg next} : m.completeClipboard o msg = .ok next → Between m (.clipboard o msg) next
  | paste {o text next} : m.completePaste o text = .ok next → Between m (.paste o text) next
  | drop {o d next} : m.fileDrop o d = some next → Between m (.drop o d) next
  | drive (source) : Between m (.drive source) {m with drive := source}
  | interrupt (o) : Between m (.interrupt o)
      {m with state.windows := m.state.windows.modify o Runtime.Latency.interrupt}
  | discard : Between m .discard {m with clipboard := none}

/-- Attempts that can fail without returning a machine. A drop can be
ignored without an error value. -/
inductive Failure (μ ρ : Type) (lim : Limits) where
  | input (input : Input μ ρ) (error : Error)
  | clipboard (owner : Owner) (message : Option μ) (error : Error)
  | paste (owner : Owner) (text : Option String) (error : Error)
  | drop (owner : Owner) (files : FileDrop.Drop lim)

/-- Evidence for a failed call, distinct from a successful budget whose
output contains denied receipts or error reports. -/
inductive Rejected (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) : Failure μ ρ lim → Prop where
  | input {i e} : advance profile p m i mode = .error e → Rejected profile p mode m (.input i e)
  | clipboard {o msg e} : m.completeClipboard o msg = .error e →
      Rejected profile p mode m (.clipboard o msg e)
  | paste {o text e} : m.completePaste o text = .error e → Rejected profile p mode m (.paste o text e)
  | drop {o d} : m.fileDrop o d = none → Rejected profile p mode m (.drop o d)

/-- Full budget results retain processed messages, events, frames, removed
and added lifetimes, decisions, scheduling, errors and exit status. -/
inductive Stage (μ ε ρ : Type) (lim : Limits) where
  | start (out : Output μ ε)
  | step (input : Input μ ρ) (out : Output μ ε)
  | resume (out : Output μ ε)
  | host (change : Change μ lim)
  | rejected (failure : Failure μ ρ lim)

/-- Both sides of a call. The prior machine and input allow recovery of the
admitted work, serial reservation and validation before publication, even
when a window disappears or the released receipt is redacted. -/
structure Entry (σ μ ε ρ : Type) (lim : Limits) where
  prior : Option (Machine σ μ ε ρ lim)
  stage : Stage μ ε ρ lim
  result : Machine σ μ ε ρ lim

/-- Budgets only. Host actions do not contribute a fictitious output. -/
def Entry.report? (e : Entry σ μ ε ρ lim) : Option (Output μ ε) :=
  match e.stage with
  | .start out | .step _ out | .resume out => some out
  | .host _ | .rejected _ => none

/-- The separately serialized decision, counted only on acquisition. -/
def Entry.slots (e : Entry σ μ ε ρ lim) : List (Owner × Commands.Receipt μ ε) :=
  if (e.prior.bind (·.clipboard)).isNone then e.result.clipboard.toList else []

/-- The stored ledger indexed by the full lifetime, including any retained
departure. Presence in storage alone does not establish liveness. -/
def ledger? (m : Machine σ μ ε ρ lim) (owner : Owner) : Option Activation.State :=
  (m.state.windows[owner]?).map (·.host.route.activation)

/-- Observe one generation across the entire history. Keep absent samples
to distinguish retirement from continued presence, and retain the global
serial even when this generation had no turn. -/
def lifetime (owner : Owner) (entries : List (Entry σ μ ε ρ lim)) :
    List (Nat × Bool × Option Activation.State) :=
  entries.map fun e =>
    (e.result.state.serial,e.result.state.roster.live owner,ledger? e.result owner)

/-- Chronological prefixes beginning with an actual launch. No failed
attempt supplies a new state. Any prefix may be the last committed one. -/
inductive Run (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool) :
    Machine σ μ ε ρ lim → List (Entry σ μ ε ρ lim) → Prop where
  | start {m out} : launch profile p cfg mode serialize = .ok (m,out) →
      Run profile p cfg mode serialize m [⟨none,.start out,m⟩]
  | step {m entries i next out} : Run profile p cfg mode serialize m entries →
      advance profile p m i mode = .ok (next,out) →
      Run profile p cfg mode serialize next (entries ++ [⟨some m,.step i out,next⟩])
  | resume {m entries next out} : Run profile p cfg mode serialize m entries →
      proceed profile p m mode = (next,out) →
      Run profile p cfg mode serialize next (entries ++ [⟨some m,.resume out,next⟩])
  | host {m entries change next} : Run profile p cfg mode serialize m entries →
      Between m change next →
      Run profile p cfg mode serialize next (entries ++ [⟨some m,.host change,next⟩])
  | rejected {m entries failure} : Run profile p cfg mode serialize m entries →
      Rejected profile p mode m failure →
      Run profile p cfg mode serialize m (entries ++ [⟨some m,.rejected failure,m⟩])

/-- Every host-only change preserves the global reservation counter, clock,
roster and every stored ledger, including the interrupted window's. -/
theorem Between.keeps {m next : Machine σ μ ε ρ lim} {change : Change μ lim}
    (h : Between m change next) :
    next.state.serial = m.state.serial ∧ next.state.global.clock = m.state.global.clock ∧
    next.state.roster = m.state.roster ∧ ∀ o, ledger? next o = ledger? m o := by
  have unchanged (eq : next.state = m.state) :
      next.state.serial = m.state.serial ∧ next.state.global.clock = m.state.global.clock ∧
      next.state.roster = m.state.roster ∧ ∀ o, ledger? next o = ledger? m o := by
    simp only [ledger?,eq,true_and,implies_true]
  cases h with
  | clipboard ok => exact unchanged (completeClipboard_ok ok).2.1
  | paste ok => exact unchanged (completePaste_ok ok).2.1
  | drop ok => exact unchanged (Machine.fileDrop_queued _ _ _ _ ok).1
  | drive | discard => exact unchanged rfl
  | interrupt o =>
    refine ⟨rfl,rfl,rfl,fun k => ?_⟩
    simp only [ledger?,Std.HashMap.getElem?_modify]
    split
    · rename_i same
      rw [eq_of_beq same]
      cases m.state.windows[k]? <;> rfl
    · rfl

/-- Nor does it change what the program said, the windows that it declared, their scale or the commands that wait. The
transfer slot stays or becomes free. -/
theorem Between.said {m next : Machine σ μ ε ρ lim} {change : Change μ lim} (h : Between m change next) :
    next.state.model = m.state.model ∧ next.state.declared = m.state.declared ∧
    next.state.cfg.context.scale = m.state.cfg.context.scale ∧ next.waiting = m.waiting ∧
    (next.clipboard = m.clipboard ∨ next.clipboard = none) := by
  cases h with
  | clipboard ok =>
    obtain ⟨_,eq,wait,slot⟩ := completeClipboard_ok ok
    rw [eq]
    exact ⟨rfl,rfl,rfl,wait,.inr slot⟩
  | paste ok =>
    obtain ⟨_,eq,wait,_,slot,_⟩ := completePaste_ok ok
    rw [eq]
    exact ⟨rfl,rfl,rfl,wait,.inr slot⟩
  | drop ok =>
    obtain ⟨_,targets,msg,found,delivered,_⟩ := Machine.fileDrop_queued _ _ _ _ ok
    simp [Machine.fileDrop,found,delivered] at ok
    subst next
    exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  | drive | interrupt => exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  | discard => exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩

/-- The ledger passed to an actual drain uses the trace reservation operation.
It starts at or above the current application serial, without importing grants.
No bound on the incoming window or equality to a trace is required. -/
theorem single_reserves (m : Machine σ μ ε ρ lim) (w : WindowState μ lim) :
    let old := w.host.route.activation
    let next := (m.single w).host.route.activation
    next = Activation.Trace.advance lim old (.reserve m.state.serial) ∧
    m.state.serial ≤ next.issued ∧ old.issued ≤ next.issued ∧
    (old.issued ≤ m.state.serial → next.issued = m.state.serial) ∧
    ∀ token, next.accepts lim token = old.accepts lim token :=
  ⟨rfl,Nat.le_max_right _ _,Nat.le_max_left _ _,fun h => Nat.max_eq_right h,fun _ => rfl⟩

/-- Both launch adapters evaluate the same checked initialization before
their first budget. The projection also preserves the precise error. -/
theorem launch_seed (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool) :
    launch profile p cfg mode serialize = (seed p cfg serialize).map
      (fun m => proceed profile p m mode) := by
  cases profile with
  | none => exact start_seed _ _ _ _
  | some policy =>
    simp only [launch,restricted_seed]
    cases seed p cfg serialize <;> rfl

/-- Recover the exact batch of initial commands before either policy
classifies the head. A successful opening also supplies a first owner. -/
theorem seed_commands {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
    {serialize : Bool} {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) :
    m.state.model = p.init.1 ∧ m.serializeClipboard = serialize ∧ m.clipboard = none ∧
    m.pastes = [] ∧ ∃ first, m.added.head? = some first ∧
      m.waiting = p.init.2.map (first,·) := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i first head
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl,rfl,rfl,first,head,by simp [Machine.waiting]⟩

/-- A failed startup has no reachable prefix, even one consisting only
of rejected calls. Those attempts require an already initialized machine. -/
theorem launch_failed {profile : Option Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ} {serialize : Bool} {err : Error}
    (bad : launch profile p cfg mode serialize = .error err) :
    seed p cfg serialize = .error err ∧
    ∀ m entries, ¬ Run profile p cfg mode serialize m entries := by
  refine ⟨?_,?_⟩
  · rw [launch_seed] at bad
    cases init : seed p cfg serialize <;> rw [init] at bad
    · cases bad; rfl
    · contradiction
  · intro m entries run
    induction run with
    | start ok => rw [bad] at ok; contradiction
    | _ => assumption

end LeanGtk.Windows.History

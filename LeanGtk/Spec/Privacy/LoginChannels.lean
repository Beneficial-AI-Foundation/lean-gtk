import LeanGtk.App.Login
import LeanGtk.App.LoginObserver

/-! # The channels of the sign-in program (Plan.md §4.9 X-6, §4.11 C-2, C-5, review/PLAN.md §4a)

`LoginObserver.observe` says what an entry of a window history shows. These statements say that it leaves
out nothing but what `App/LoginObserver.lean` names, and that a restricted run of the sign-in program has
no channel to the outside but its windows, its wish for further turns, its end and the request for a paste.

**Not said.** That two runs with different passwords have equal observations. That is the aim of the
milestone, and these statements prepare it.
-/

namespace LeanGtk.Spec

open Windows LoginObserver

/-- PRIMARY SPEC
C-2, C-5. The sign-in program asks for nothing by itself. It starts signed out and without a command, no
message makes one, it has no subscription, and it ignores the answers to effects. This holds for every
account and every check. -/
def login_no_commands : Prop :=
  ∀ (account : String) (check : String → Login.Outcome),
    let p := Login.program account check
    p.init = ({},[]) ∧ (∀ msg m, p.update msg m = (Login.step check msg m,[])) ∧
    (∀ m, p.subscriptions m = []) ∧ ∀ id reply, p.onEffect id reply = none

/-- PRIMARY SPEC
C-5, X-6. The channels that a run of the sign-in program with its profile does not have. Take any inputs,
any answers of the host and any settings. No decision, and no request that waits for the clipboard, is an
application effect, a task, a write or read of the clipboard, an address to open, a notification, a dialog, a
drag or an announcement. No task is cancelled. So the observer sees every request in full: what remains is
a paste with its ticket, a focus, a scroll, a time, the end, or a refusal with its reason.

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_channels : Prop :=
  ∀ (lim : Limits) (account : String) (check : String → Login.Outcome) (cfg : Runtime.Config Login.Msg lim)
    (mode : Runtime.Mode Login.Msg) (serialize : Bool)
    (m : Machine Login.Model Login.Msg Empty Unit lim) (entries : List (History.Entry Login.Model Login.Msg Empty Unit lim)),
    History.Run (some Login.profile) (Login.program account check) cfg mode serialize m entries →
    ∀ e ∈ entries,
      (∀ x ∈ (observe e).records, ∀ kind, x.2 ≠ .other kind) ∧
      (∀ x ∈ (observe e).slot, ∀ kind, x.2 ≠ .other kind) ∧
      (observe e).cancelled = []

/-- PRIMARY SPEC
X-6. The observer misses nothing of an output but the messages, the events and the content of requests
of the classes above. If two outputs look the same, their pictures, windows, pointer shapes, cancelled
tasks, plans, exit status, errors, refusals and failures are equal, and the numbers of messages and of
decisions. Every decision that is not `other` is the same request. -/
def login_observer_complete : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (c d : Call) (a b : Windows.Output μ ε) (m n : Machine σ μ ε ρ lim),
    look c a m = look d b n →
    a.frames = b.frames ∧ a.added = b.added ∧ a.removed = b.removed ∧ a.pointers = b.pointers ∧
    a.cancelTasks = b.cancelTasks ∧ a.plan = b.plan ∧ a.exit = b.exit ∧ a.errors = b.errors ∧
    a.refused = b.refused ∧ a.failures = b.failures ∧ a.processed.length = b.processed.length ∧
    a.records.size = b.records.size ∧
    (∀ x ∈ a.records.toList.zip b.records.toList, x.1.1 = x.2.1 ∧
      (x.1.2.request = x.2.2.request ∨ ∃ kind, Request.of x.1.2.request = .other kind)) ∧
    m.busy = n.busy ∧ m.state.roster.owners = n.state.roster.owners

/-- SECONDARY SPEC
X-6. The other way round: what the observer leaves out makes no difference to him. Outputs that differ in
their events and in the content of equally many messages look the same. -/
def login_observer_trusted : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (c : Call) (out : Windows.Output μ ε) (m : Machine σ μ ε ρ lim)
    (events : List (WindowRoster.Owner × Event)) (messages : List (WindowRoster.Owner × μ)),
    messages.length = out.processed.length →
    look c {out with events,processed := messages} m = look c out m

end LeanGtk.Spec

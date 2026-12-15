import LeanGtk.App.Program

/-! # User activation and closed commands (Plan.md §4.11 C-1, C-2) -/

namespace LeanGtk.Spec

open Activation

/-- PRIMARY SPEC
C-1. A genuine gesture issues a usable activation with the next serial number.
Synthetic events and other non-activating inputs leave the ledger unchanged. -/
def activation_mint : Prop :=
  ∀ (s : State) (lim : Limits) (e : Event),
    let out := s.observe e
    (genuine e = true → out.1.issued = s.issued + 1 ∧
      ∃ token, out.2 = some token ∧ token.serial = s.issued ∧ out.1.accepts lim token = true) ∧
    (genuine e = false → out = (s,none)) ∧
    (e.synthetic = true → out = (s,none))

/-- PRIMARY SPEC
C-1. For clipboard writes, URI opening, notification changes, dialogs and drag
starts, the gate checks the token against the runtime's own timestamp at
execution. Unknown, future or expired activations are explicitly refused.
The deadline itself is inclusive. -/
def activation_gate : Prop :=
  ∀ (μ ε : Type) lim (s : State) token op,
    (s.accepts lim token = true ↔ ∃ time, s.Recorded token time ∧
      time ≤ s.now ∧ s.now ≤ time + lim.activationWindow) ∧
    Cmd.execute lim s (Cmd.guarded token op : Cmd μ ε) =
      if s.accepts lim token then .ok (.privileged token op) else .error Cmd.denied

/-- PRIMARY SPEC
C-1 over traces. Given any earlier history of inputs, clock readings and arbitrary
application commands, each successful guarded dispatch follows a matching mint at
an earlier genuine event in this history within the activation window. Every
earlier clock reading is at most the execution time. -/
def activation_trace : Prop :=
  ∀ (μ ε : Type) lim (history : List (Action μ ε)) (cmd : Cmd μ ε) token op,
    cmd.execute lim (replay lim history) = .ok (.privileged token op) →
    cmd = Cmd.guarded token op ∧
    (∀ t, Action.clock t ∈ history → t ≤ (replay lim history).now) ∧
    ∃ time, Issued lim history token time ∧ time ≤ (replay lim history).now ∧
      (replay lim history).now ≤ time + lim.activationWindow

/-- PRIMARY SPEC
C-2. Application effects are forwarded unchanged to the host and cannot come
from toolkit commands. A simple application emits no commands. -/
def commands_closed : Prop :=
  (∀ (μ ε : Type) lim s (cmd : Cmd μ ε) (e : ε),
    cmd.execute lim s = .ok (.app e) ↔ cmd = .app e) ∧
  ∀ (σ : Type) (init : σ) (view : σ → View (Update σ)) title,
    let p := App.simple init view title
    p.init = (init,[]) ∧ ∀ msg s, p.update msg s = (msg s,[])

end LeanGtk.Spec

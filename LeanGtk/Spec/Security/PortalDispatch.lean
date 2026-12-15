import LeanGtk.Backend.Portal.Dispatch

/-! # Fresh activation for portal emission (Plan.md §4.11 C-1) -/

namespace LeanGtk.Spec
open Portal.Dispatch

/-- PRIMARY SPEC
C-1. Every portal emission is one exact checked method call for the pending
receipt from a live window generation. Its token and operation agree with
both halves of the receipt, its response match is installed when needed,
and the activation window includes the current clock sample. -/
def portal_emit : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (d : Decision μ ε lim), s.emit windows now = some d →
    ∃ j w r tag, s.job = some j ∧ live windows j.owner = some w ∧
      j.receipt.command = Cmd.guarded r.token r.operation ∧
      j.receipt.request = .privileged r.token r.operation ∧
      Portal.Commands.Prepared.Matches lim j.peer r ∧ s.active = ruleFor r.payload ∧
      d.commands = #[.send tag (.call (method r.payload))] ∧ d.model.job = some j ∧
      d.model.firstByte windows now = true ∧
      (ledger windows now w).accepts lim r.token = true

/-- PRIMARY SPEC
C-1 over window histories. Each successful first-byte check, including
after a delayed retry, requires the original lifetime to remain live. A
genuine local input minted the token still within its window, even with
serial reservations from other windows and arbitrary clock changes. -/
def portal_first_byte : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant), s.firstByte windows now = true →
    ∃ j w r, s.job = some j ∧ live windows j.owner = some w ∧
      Portal.Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧
      s.active = ruleFor r.payload ∧
      ∀ history, w.host.route.activation = replay lim history →
      ∃ t, Mint lim history r.token t ∧ t ≤ (ledger windows now w).now ∧
        (ledger windows now w).now ≤ t + lim.activationWindow ∧ now ≤ t + lim.activationWindow

end LeanGtk.Spec

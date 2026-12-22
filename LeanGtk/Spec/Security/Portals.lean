import LeanGtk.Backend.Portal.Commands

/-! # Checked creation of desktop requests (Plan.md §4.9, §4.10, §4.11 C-1) -/

namespace LeanGtk.Spec
open Activation

/-- PRIMARY SPEC
C-1. Even for a fabricated receipt, preparing an OpenURI, AddNotification
or RemoveNotification request requires a matching genuine gesture in the
current history within the activation window. The original command, runtime
decision and validated portal payload all agree. -/
def portal_creation : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (history : List (Action μ ε)) (peer : Portal.Commands.Peer)
    (receipt : Commands.Receipt μ ε) (r : Portal.Commands.Prepared),
    let ledger := replay lim history
    Portal.Commands.prepare lim ledger peer receipt = .ok r →
    receipt.command = Cmd.guarded r.token r.operation ∧
    receipt.request = .privileged r.token r.operation ∧ r.Matches lim peer ∧
    ∃ time, Issued lim history r.token time ∧ time ≤ ledger.now ∧
      ledger.now ≤ time + lim.activationWindow

/-- PRIMARY SPEC
C-1. For an actual runtime batch, any portal request prepared after an
arbitrary delay comes from a command in that batch. Its activation was
already valid at issue and must still be valid after the delay. -/
def portal_source : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (history delay : List (Action μ ε))
    (session : Lifecycle.Session μ) (owner : Option Lifecycle.Owner)
    (state : Commands.State μ lim) (batch : List (Cmd μ ε))
    (peer : Portal.Commands.Peer) (receipt : Commands.Receipt μ ε) (r : Portal.Commands.Prepared),
    let before := replay lim history
    let after := replay lim (history ++ delay)
    receipt ∈ (Commands.run before session state batch owner).records →
    Portal.Commands.prepare lim after peer receipt = .ok r →
    Cmd.guarded r.token r.operation ∈ batch ∧
    before.accepts lim r.token = true ∧ after.accepts lim r.token = true

end LeanGtk.Spec

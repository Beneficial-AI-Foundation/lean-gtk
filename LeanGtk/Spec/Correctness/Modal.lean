import LeanGtk.App.Host
import LeanGtk.Widgets.Alert
import LeanGtk.Spec.Security.SecureActions

/-! # Modal containment and default button eligibility (Plan.md §4.6 H-5, H-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The sheet's window traversal contains precisely the eligible identities
of its front panel. Every such control is reachable within one cycle,
and after any number of traversal, repair and focus requests the owner
is still in that panel or absent. Restoration cannot revive stale focus (H-5). -/
def modal_focus : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (accept : Retained μ → Bool),
    let scope := Sheet.scope root accept
    let panel := ModalScope.panel (Sheet.front root) accept
    (∀ id, id ∈ scope.order ↔ id ∈ panel.order) ∧
    (∀ a ∈ panel.order, ∀ b ∈ panel.order,
      ∃ n < scope.order.length, scope.tabSteps n (some a) = some b) ∧
    ∀ owner, panel.Valid (ModalScope.restore scope owner) ∧
      ∀ actions, panel.Valid (ModalScope.run scope owner actions)

/-- PRIMARY SPEC
Presenting an open sheet with its focus policy immediately clears owners
outside the front panel, before any further input is dispatched (H-5). -/
def modal_present : Prop :=
  ∀ (μ α : Type) (lim : Limits) (root : LaidOut μ lim) (cfg : Route.Config μ lim α) s time fresh,
    let policy := {cfg with focusable := Sheet.focusable root cfg.focusable}
    (ModalScope.panel (Sheet.front root) cfg.focusable).Valid
      (Route.present policy s time root fresh).state.focus

/-- PRIMARY SPEC
A press on an alert default allowed by host routing requires an uninterrupted
trace of topmost, enabled, visible observations of the same live button,
starting at least the secure delay before the press (H-8). -/
def alert_secure : Prop :=
  ∀ (μ : Type) (lim : Limits) (cfg : Host.Config μ lim) subs
    (a : Alert.Action μ) path (xs : List (SecureAction.Sample μ lim)) ctx
    (s : Route.State μ lim SecureAction.State) target p,
    target.id = (Alert.primary a).idAt path → s.gate = SecureAction.run xs →
    Route.allowed (Host.routing cfg subs) ctx s target p →
    ∃ (o : Lifecycle.Owner) (pre : List (SecureAction.Sample μ lim))
        (first : SecureAction.Sample μ lim) (rest : List (SecureAction.Sample μ lim)),
      target.id = o.id ∧ SecureAt ⟨ctx,s.activation.now,some p⟩ o ∧
      xs = pre ++ first :: rest ∧ first.time + lim.secureDelay ≤ s.activation.now ∧
      ∀ x ∈ first :: rest, SecureAt x o ∧ first.time ≤ x.time ∧ x.time ≤ s.activation.now

end LeanGtk.Spec

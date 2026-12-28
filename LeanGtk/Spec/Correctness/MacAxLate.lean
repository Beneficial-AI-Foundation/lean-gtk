import LeanGtk.Backend.Mac.Backend

/-! # Accessibility actions of an older tree on macOS (Plan.md §4.1 S-7, §4.10 B-6; docs/menu-choice-plan.md §5.6)

An action waits in the queue of the shim while frames are drawn, and each frame has a new tree. These
statements say what a turn of the backend does with the record of such an action. That the loop hands every
record to `step` and adds `refused` to `Loop.Stats` is outside them, and so is the shim. `State.tree` is the
tree that was published last. -/

namespace LeanGtk.Spec
open Mac Mac.Backend

/-- PRIMARY SPEC
S-7, B-6. Take a window with accessibility whose earlier input is done, and the record of an action.
If the action names an older tree, the turn is one of two things. If `late` finds a delivery, the turn
carries it out and refuses nothing; the delivery is what the action policy answers for the view with that
handle in the tree of now. That view may have another name or message since; `late` does not compare
them. If `late` finds nothing, or finds an error, the turn is the ordinary turn of
the unchanged window with exactly one refusal, which has the reason, so it succeeds exactly if a turn
without any input does. An action that names the tree of now, or a tree of the future, is treated as
`current` says: its delivery is carried out, and its error is the error of the turn. A record that
cannot be read is an error, too. -/
def mac_ax_late : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : State σ μ ε ρ lim) (b : ByteArray),
    s.services.accessibility = true → s.drained = true → Service.isAction b = true →
    let refusal := fun why => (step s .pump).map fun r => (r.1.refusing [why],r.2)
    (∀ q, Ax.Request.decode lim b = .ok q → q.revision < s.tree.revision →
      (∀ d, s.tree.late s.runtime b = .ok (some d) →
        step s (.display b) = s.act d ∧ (∀ r, step s (.display b) = .ok r → r.1.refused = []) ∧
        ∃ root id reply animation, s.tree.view? q.handle = some id ∧
          s.runtime.host.route.root = some root ∧
          A11y.performTransaction root id q.action s.runtime.accessibilityPolicy = .ok (reply,animation) ∧
          match d with
          | .message p => reply = .message p.message
          | .focus i => reply = .focus i) ∧
      (s.tree.late s.runtime b = .ok none →
        s.tree.view? q.handle = none ∧
          step s (.display b) = refusal (.notFound "view of an accessibility action")) ∧
      ∀ e, s.tree.late s.runtime b = .error e → step s (.display b) = refusal e) ∧
    (∀ q, Ax.Request.decode lim b = .ok q → ¬ q.revision < s.tree.revision →
      (∃ d, s.tree.current s.runtime b = .ok (some d) ∧ step s (.display b) = s.act d) ∨
      ∃ e, s.tree.current s.runtime b = .error e ∧ step s (.display b) = .error e) ∧
    ∀ e, Ax.Request.decode lim b = .error e → step s (.display b) = .error e

end LeanGtk.Spec

import LeanGtk.Backend.Win.Loop

/-! # Accessibility on Windows (Plan.md §4.9 X-1, X-8, §4.10 B-9; docs/windows.md)

The statements end at the shim, which answers screen readers from a copy of the tree. The tree itself
is the one of `Runtime.State.accessibility`, whose laws are in `Accessibility.lean`.
-/

namespace LeanGtk.Spec
open Win Win.Loop

/-- PRIMARY SPEC
X-1, B-9. The shim gets a tree for screen readers only after a program has asked the window for one.
Until then nothing is made: a step of the program leaves this part of the state alone. -/
def win_uia_asked : Prop :=
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) t tree next,
    s.plan t = .ok (.publish tree next) → s.uia.wanted = true) ∧
  ∀ (σ μ : Type) (lim : Limits) (s : Uia.State lim) (rt : Runtime.State σ μ lim) published,
    s.wanted = false → s.follow rt published = .ok (s, none)

/-- PRIMARY SPEC
X-1. After a new picture the shim gets a new tree, or an empty one with the reason. So a screen reader
never reads a tree that is older than the picture: whenever the program has been asked for a
tree, is not closing and has shown a new picture, the tree for the shim was made from this picture. If the window
has no view any more, because it was withdrawn (`presentation_withdrawn`), the shim gets an empty tree. -/
def win_uia_fresh : Prop :=
  (∀ (σ μ : Type) (lim : Limits) (s n : Uia.State lim) (rt : Runtime.State σ μ lim) broken,
    s.wanted = true → rt.closed = false → rt.closing = false → rt.front.isSome = true →
    s.follow rt true = .ok (n, broken) →
      (broken = none ∧ n.shown = true ∧
        ∃ tree, s.snapshot.prepare rt = .ok (n.snapshot, tree) ∧ n.publication = some tree) ∨
      (broken.isSome = true ∧ n.shown = false ∧ ∀ tree, n.publication = some tree → tree.rows = #[])) ∧
  ∀ (σ μ : Type) (lim : Limits) (s n : Uia.State lim) (rt : Runtime.State σ μ lim) broken,
    s.wanted = true → rt.host.route.root = none → s.follow rt false = .ok (n, broken) →
      n.shown = false ∧ ∀ tree, n.publication = some tree → tree.rows = #[]

/-- PRIMARY SPEC
X-8. What a screen reader does goes the same way as everywhere else: the message or the new focus is
the answer of the action policy for the tree on the screen, asked for the view whose handle the
request names there. The request may have been made for an older tree, because Windows moves the focus
to a control before it presses it. A handle belongs to one lifetime of one view, so a request
never reaches another one; if its view is gone, it does nothing. -/
def win_uia_actions : Prop :=
  ∀ (σ μ : Type) (lim : Limits) (s : Uia.State lim) (rt : Runtime.State σ μ lim) bytes d,
    s.action rt bytes = .ok (some d) →
      ∃ q root id reply animation, Mac.Ax.Request.decode lim bytes = .ok q ∧
        q.revision ≤ s.snapshot.revision ∧ s.snapshot.view? q.handle = some id ∧ rt.closed = false ∧ rt.closing = false ∧
        rt.host.route.root = some root ∧
        A11y.performTransaction root id q.action rt.accessibilityPolicy = .ok (reply, animation) ∧
        match d with
        | .message p => reply = .message p.message
        | .focus i => reply = .focus i ∧ rt.host.route.scope.request i = some i

end LeanGtk.Spec

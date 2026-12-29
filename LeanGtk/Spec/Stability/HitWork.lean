import LeanGtk.Event.HitWork
import LeanGtk.App.Publication

/-! # The work of pointer targets (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

Reconciliation is counted in `LeanGtk/Spec/Correctness/LinearSiblings.lean`. It is linear if no block of
siblings has children with a key beside children without one (`reconcile_linear`). For the others there is only
`reconcile_steps`, with a factor of two for every such block on a path. No linear bound is claimed for them. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-6. The counted hit test has the answer of the real one, for every tree, point and acceptance policy, for a
hit and for a miss. It puts every node into a list once and calls the acceptance policy once at most for each
of them. It asks a node or an ancestor if it lets the pointer through at most as often as the tree has levels,
for each node that it tries. So all steps are at most the nodes times the levels and two more. -/
def hit_work_bound : Prop :=
  ∀ {μ : Type} {lim : Limits} (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool),
    let counted := HitTarget.counted t p accept
    counted.1 = hitTest t p accept ∧ counted.2.visited = Nested.nodes t ∧
      counted.2.tried ≤ Nested.nodes t ∧ counted.2.asked ≤ counted.2.tried * Nested.depth t ∧
      (hitTest t p accept = none → counted.2.tried = Nested.nodes t) ∧
      counted.2.total ≤ (Nested.depth t + 2) * Nested.nodes t

/-- PRIMARY SPEC
S-4, S-6. In every initialized run of one window and of a set of windows, ordinary or restricted, the tree
that pointer input is tested against has at most `nodes` nodes, and one hit test takes at most
`treeDepth / 2 + 2` steps for each of them. -/
def hit_work_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    let bounded (s : Host.State μ lim) : Prop := ∀ root, s.route.root = some root → ∀ at' accept,
      Nested.nodes root ≤ lim.nodes ∧
        (HitTarget.counted root at' accept).2.total ≤ (lim.treeDepth / 2 + 2) * Nested.nodes root
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries →
      bounded s.host) ∧
    ∀ profile serialize (m : Windows.Machine σ μ ε ρ lim) entries,
      Windows.History.Run profile p cfg mode serialize m entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → bounded w.host

end LeanGtk.Spec

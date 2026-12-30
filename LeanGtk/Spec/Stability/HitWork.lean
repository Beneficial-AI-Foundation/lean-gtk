import LeanGtk.Event.HitWork
import LeanGtk.App.Publication
import LeanGtk.Spec.Stability.TreeDepth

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

/-- The tree that pointer input is tested against has at most `nodes` nodes, and one hit test takes at most
`treeDepth / 2 + 2` steps for each of them, wherever the pointer is and whatever accepts it. -/
def HitBounded {μ : Type} {lim : Limits} (s : Host.State μ lim) : Prop :=
  ∀ root, s.route.root = some root → ∀ at' accept, Nested.nodes root ≤ lim.nodes ∧
    (HitTarget.counted root at' accept).2.total ≤ (lim.treeDepth / 2 + 2) * Nested.nodes root

/-- PRIMARY SPEC
S-4, S-6. The work of a hit test is bounded (`HitBounded`) in every initialized run of one window and of a set of
windows, ordinary or with a profile that allows kinds of requests. `kept_hit_work` is about the launch with a grant
for each transfer and about Wayland, Win32 and AppKit. -/
def hit_work_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries →
      HitBounded s.host) ∧
    ∀ profile serialize (m : Windows.Machine σ μ ε ρ lim) entries,
      Windows.History.Run profile p cfg mode serialize m entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → HitBounded w.host

/-- PRIMARY SPEC
S-4, S-6. The same in every state that a host can reach: for every window of a set of windows, after every start of
the X11 host, also the one with a grant for each clipboard transfer, and for the one window of Wayland, Win32 and
AppKit, also after the last output. -/
def kept_hit_work : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (m : Windows.Machine σ μ ε ρ lim), KeptWindows m →
    ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → HitBounded w.host) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) running (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p running rt waiting left → HitBounded rt.host

/-- SECONDARY SPEC
S-4, S-6. Wherever the tree on the screen is within the limits (`TreeBounded`), a hit test is. So the starts in
`accepted_tree_depth_hosts`, such as an embedded session, have this bound too. -/
def tree_hit_work : Prop :=
  ∀ {μ : Type} {lim : Limits} (s : Host.State μ lim), TreeBounded s → HitBounded s

end LeanGtk.Spec

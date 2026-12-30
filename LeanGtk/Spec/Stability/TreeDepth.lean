import LeanGtk.App.EmbedHistory
import LeanGtk.Backend.HeadlessHistory
import LeanGtk.Backend.X11.History
import LeanGtk.Backend.X11.SingleHistory
import LeanGtk.App.Publication
import LeanGtk.Spec.Stability.AppKeptBounds

/-! # Levels of every tree (Plan.md §4.1 S-4, review/PLAN.md §7c)

A recursion over a tree uses stack for each level. `Nested.depth` counts the levels and `Nested.nodes` the
nodes, for each of the types that a view passes through. `Nested.Fits lim t` says that `t` has at most
`treeDepth` levels and `nodes` nodes.

What the application does with its description before this check, and what a window stores between two frames, is
in `LeanGtk/Spec/Stability/Recursion.lean`. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-4. The check of a declared tree accepts only a tree within the limits. A tree with more levels or nodes is
refused with an error that names a limit, the size found and the largest accepted one, whatever tree was
shown before. The answer is the same if everything more than one level below the limit is cut off
(`Node.cut`), so nothing descends into it, not even the check. -/
def deep_tree_refused : Prop :=
  ∀ {μ : Type} (lim : Limits) (n : Node μ),
    (n.validate lim = .ok () → Nested.Fits lim n) ∧
    (¬Nested.Fits lim n → ∃ k actual most, n.validate lim = .error (.limitExceeded k actual most) ∧
      ∀ old, Snapshot.keyed lim old (.emit n) = .error (.limitExceeded k actual most)) ∧
    (n.cut lim.treeDepth).validate lim = n.validate lim ∧
    Nested.depth (n.cut lim.treeDepth) ≤ lim.treeDepth + 1

/-- PRIMARY SPEC
S-4. Reconciliation of an accepted view gives a retained tree within the limits, for every previous tree. It
has exactly the levels of the declaration. A view with local state is checked while its bodies are expanded:
the result is within the limits too. A later edit of a local state changes neither levels nor nodes. -/
def reconcile_depth : Prop :=
  ∀ {μ : Type} (lim : Limits),
    (∀ old (view : View μ) r, Snapshot.keyed lim old view = .ok r →
      Nested.Fits lim r ∧ Nested.depth r = Nested.depth view.one) ∧
    (∀ old (view : View (LocalMsg μ)) r, Snapshot.stateful lim old view = .ok r → Nested.Fits lim r) ∧
    ∀ (r next : Retained (LocalMsg μ)) owner v, LocalState.write r owner v = .ok next →
      Nested.depth next = Nested.depth r ∧ Nested.nodes next = Nested.nodes r

/-- PRIMARY SPEC
S-4. Measuring accepts a retained tree only within the limits, whatever made it. The measured tree, the nodes
that the layout pass descends, the placed tree and an animated presentation of it have at most its levels. An
overlay, a background, a scroll view and a grid add none. -/
def layout_depth : Prop :=
  ∀ {μ : Type} {lim : Limits} (r : Retained μ) (fonts : LayoutFonts lim) (env : Env)
    (m : MeasuredTree μ lim), r.toLayout fonts env = .ok m →
    Nested.Fits lim r ∧ Nested.depth m = Nested.depth r ∧ Nested.depth m.node ≤ Nested.depth r ∧
    ∀ c origin clip out, m.place c origin clip = .ok out →
      Nested.depth out.root ≤ Nested.depth r ∧ Nested.nodes out.root ≤ Nested.nodes r ∧
      ∀ samples ancestor, Nested.depth (out.root.present samples ancestor) = Nested.depth out.root ∧
        Nested.nodes (out.root.present samples ancestor) = Nested.nodes out.root

/-- PRIMARY SPEC
S-4. The painted nodes have the shape of the layout. The display list has two levels for each of them, the
clip and the group, and one more for partial opacity, besides the levels `k` of what a view draws itself. It
is accepted only within the limits, so an accepted view has at most half of `treeDepth` levels. A frame with
entering and leaving transitions is accepted only within the limits as well. -/
def paint_depth : Prop :=
  ∀ {μ : Type} {lim : Limits},
    (∀ (t : LaidOut μ lim) scale input samples out, t.paint scale input samples = .ok out →
      Nested.depth out.root = Nested.depth t ∧ Nested.nodes out.root = Nested.nodes t ∧
      2 * Nested.depth t ≤ out.displayList.depth ∧ out.displayList.depth ≤ lim.treeDepth ∧
      out.displayList.nodes ≤ lim.nodes ∧
      ∀ k, (∀ n, Nested.Part out.root n → ∀ d ∈ n.own, d.depth ≤ k) →
        out.displayList.depth ≤ 3 * Nested.depth t + k) ∧
    ∀ (s : Transitions.State) (src : Transitions.Source μ lim) time viewport reduce out,
      src.painted.displayList.WellFormed lim → s.paint src time viewport reduce = .ok out →
      out.displayList.depth ≤ lim.treeDepth ∧ out.displayList.nodes ≤ lim.nodes

/-- PRIMARY SPEC
S-4. A pointer target lies on a path of the tree: with all its ancestors, and with everything below it, it has
at most the levels of the tree. There are as many possible targets as nodes. -/
def hit_depth : Prop :=
  ∀ {μ : Type} {lim : Limits} (t : LaidOut μ lim),
    (HitTarget.paintOrder t).length = Nested.nodes t ∧
    ∀ p accept n, hitTest t p accept = some n →
      n.ancestors.length + Nested.depth n.node ≤ Nested.depth t

/-- What a window keeps for input is within the limits: the tree that input is tested against, with two
display levels for each of its own, and the retained tree that is registered with the session. -/
def TreeBounded {μ : Type} {lim : Limits} (s : Host.State μ lim) : Prop :=
  ∀ root, s.route.root = some root →
    2 * Nested.depth root ≤ lim.treeDepth ∧ Nested.nodes root ≤ lim.nodes ∧ Nested.Fits lim root.source

/-- PRIMARY SPEC
S-4. No scene of a program puts a tree beyond the limits into a session: in every initialized run of one
window and of a set of windows, after every input, failure and retry, the installed
tree and the retained tree in the session are within them. A set of windows is ordinary or has a profile that allows
kinds of requests. `kept_tree_depth` is about the launch with a grant for each transfer and about Wayland, Win32 and
AppKit. For one window the tree that the next view is
reconciled with is so too, after local edits and scrolling. `area_view_exists` and `first_view_exists` show
that such runs do install trees. -/
def accepted_tree_depth : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries →
      TreeBounded s.host ∧ ∀ r, s.tree = some r → Nested.Fits lim r) ∧
    ∀ profile serialize (m : Windows.Machine σ μ ε ρ lim) entries,
      Windows.History.Run profile p cfg mode serialize m entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → TreeBounded w.host

/-- PRIMARY SPEC
S-4. The same after any calls of an embedded session, of the headless hosts, of the X11 host with one window and of
the X11 host with several, if it was started without a grant for each transfer. The other starts are in
`kept_tree_depth`. -/
def accepted_tree_depth_hosts : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    (∀ model initial s log, Embed.Calls p cfg model initial s log → TreeBounded s.state.host) ∧
    (∀ m, Headless.Calls p cfg mode (.ok m) → TreeBounded m.state.host) ∧
    (∀ script r, Headless.Multi.replay p cfg script mode = .ok r →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), r.machine.state.windows[o]? = some w → TreeBounded w.host) ∧
    (∀ (config : X11.Backend.Config μ lim) (s : X11.Backend.State σ μ ε ρ lim) reports rt,
      X11.Backend.Calls p config mode s reports → s.runtime = some rt → TreeBounded rt.host) ∧
    (∀ profile negotiated (m : Windows.Machine σ μ ε ρ lim) entries,
      X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → TreeBounded w.host)

/-- PRIMARY SPEC
S-4. The same in every state that a host can reach: for every window of a set of windows, after every start of the
X11 host, also the one with a grant for each clipboard transfer, and for the one window of Wayland, Win32 and
AppKit, also after the last output. The tree that the next view is reconciled with is within the limits too. -/
def kept_tree_depth : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (m : Windows.Machine σ μ ε ρ lim), KeptWindows m →
    ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w →
      TreeBounded w.host ∧ ∀ r, w.tree = some r → Nested.Fits lim r) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) running (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p running rt waiting left →
      TreeBounded rt.host ∧ ∀ r, rt.tree = some r → Nested.Fits lim r

end LeanGtk.Spec

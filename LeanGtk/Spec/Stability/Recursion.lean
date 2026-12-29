import LeanGtk.App.EmbedHistory
import LeanGtk.App.Snapshot
import LeanGtk.App.Stored
import LeanGtk.Backend.HeadlessHistory
import LeanGtk.Backend.X11.History
import LeanGtk.Backend.X11.SingleHistory
import LeanGtk.View.Environment
import LeanGtk.Widgets.Disclosure

/-! # Recursion that a check of the limits does not cover (Plan.md §4.1 S-4, S-6, §6.3, review/PLAN.md §7c)

`LeanGtk/Spec/Stability/TreeDepth.lean` bounds the levels of every tree that was accepted. The statements here
are about what runs before that check, about trees and drawings that a window stores between frames, and about
loops over the payload of a drawing. That a compiled loop uses no stack for each round is a property of the
compiler's output. `Tests/Core/Recursion.lean` reads it, and `core.stress` runs the loops with a small stack. -/

namespace LeanGtk.Spec

/-! ## What an application does with a view before it is checked (7c.rec.view) -/

/-- PRIMARY SPEC
S-4. Mapping the messages of a view keeps its levels, its nodes and what the check of the limits says. So a
mapped view beyond the limits is refused with an error that names a limit, the size found and the largest
accepted one, whatever tree was shown before. -/
def mapped_view_refused : Prop :=
  ∀ {μ ν : Type} (f : μ → ν) (n : Node μ),
    Nested.depth (n.mapMessages f) = Nested.depth n ∧ Nested.nodes (n.mapMessages f) = Nested.nodes n ∧
    ∀ lim, (n.mapMessages f).validate lim = n.validate lim ∧
      (¬Nested.Fits lim n → ∃ k actual most, ∀ old,
        Snapshot.keyed lim old (View.map f (.emit n)) = .error (.limitExceeded k actual most))

/-- PRIMARY SPEC
S-4. The walks that run before the check of the limits keep their unfinished nodes in a list. Each has exactly
the result of the plain recursion: the general fold for every kind of tree, the map over messages, the
environments of a view, and the rows of an outline. -/
def unchecked_walks : Prop :=
  (∀ {α β : Type} (s : Walk.Shape α) (make : α → Array β → β) a, Walk.run s make a = Walk.fold s make a) ∧
  (∀ {μ ν : Type} (f : μ → ν) (n : Node μ), n.mapWalk f = n.mapMessages f) ∧
  (∀ {μ : Type} (n : Node μ) (e : Env), n.propagateWalk e = n.propagate e) ∧
  ∀ {μ α κ : Type} [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ),
    OutlineGroup.rowsWalk roots key title expanded onLeaf = OutlineGroup.rows roots key title expanded onLeaf

/-- PRIMARY SPEC
S-4, S-6. An outline of any depth becomes a flat list with at most one row for each entry. So its depth cannot
exceed the levels of a window, and the number of its rows is checked with the other children. -/
def outline_rows_bounded : Prop :=
  ∀ {μ α κ : Type} [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ),
    (OutlineGroup.rows roots key title expanded onLeaf).size ≤ (roots.toList.map Nested.nodes).sum

/-- SECONDARY SPEC
S-4. A `for` loop in a view builder runs on the array of nodes, and has the result of the library's loop, for
lists, arrays and ranges of numbers. -/
def builder_loops : Prop :=
  (∀ {μ α β : Type} (xs : List α) (init : β) (f : α → β → ViewM μ (ForInStep β)),
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      List.instForIn'InferInstanceMembershipOfMonad).forIn xs init f) ∧
  (∀ {μ α β : Type} (xs : Array α) (init : β) (f : α → β → ViewM μ (ForInStep β)),
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      Array.instForIn'InferInstanceMembershipOfMonad).forIn xs init f) ∧
  ∀ {μ β : Type} (xs : Std.Legacy.Range) (init : β) (f : Nat → β → ViewM μ (ForInStep β)),
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad).forIn xs init f

/-! ## What a window stores between two frames (7c.rec.frame) -/

/-- PRIMARY SPEC
S-4, S-6. In every initialized run of one window and of a set of windows, ordinary or restricted, after every
input, failure and retry, everything that the next frame walks is within the limits: the retained tree, the
drawing on the screen, the paint kept for views that may depart, the drawings of all departed views together,
and the records of the animations and of the controls (`Runtime.State.Stored`). This covers the full screen
and a view that was refused. `area_view_exists` and `first_view_exists` show that such runs do store a view. -/
def stored_frames_bounded : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries → s.Stored) ∧
    ∀ profile serialize (m : Windows.Machine σ μ ε ρ lim) entries,
      Windows.History.Run profile p cfg mode serialize m entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w →
        Runtime.State.Stored w

/-- PRIMARY SPEC
S-4, S-6. The same after any calls of an embedded session, of the headless hosts and of both X11 hosts. -/
def stored_frames_bounded_hosts : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    (∀ model initial s log, Embed.Calls p cfg model initial s log → s.state.Stored) ∧
    (∀ m, Headless.Calls p cfg mode (.ok m) → m.state.Stored) ∧
    (∀ script r, Headless.Multi.replay p cfg script mode = .ok r → r.machine.state.Stored) ∧
    (∀ (config : X11.Backend.Config μ lim) (s : X11.Backend.State σ μ ε ρ lim) reports rt,
      X11.Backend.Calls p config mode s reports → s.runtime = some rt → rt.Stored) ∧
    ∀ profile negotiated (m : Windows.Machine σ μ ε ρ lim) entries,
      X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries → m.state.Stored

/-- PRIMARY SPEC
S-4. The end of a window leaves nothing of the old drawings behind: a closed window stores no tree, no drawing
and no transition. A change of the views is stored only if the tracks
and the departed drawings of the old and the new transitions together are within the limits. -/
def transitions_bounded : Prop :=
  (∀ {σ μ : Type} {lim : Limits} (s : Runtime.State σ μ lim),
    let ended := (Runtime.shutdown s).state
    ended.tree = none ∧ ended.front.isNone ∧ ended.transitions.ghosts = #[] ∧
      ended.transitions.incoming = #[]) ∧
  ∀ {μ : Type} {lim : Limits} (old current : Transitions.Source μ lim) (prior out : Transitions.State) time
    explicit reduce, Transitions.update old current prior time explicit reduce = .ok out →
      out.Bounded lim ∧ ∀ later stop, (out.advance later stop).Bounded lim

end LeanGtk.Spec

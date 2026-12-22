import LeanGtk.App.Animation

/-! # Window animation guarantees (Plan.md §3.3, §4.8, §4.9 X-7) -/

namespace LeanGtk.Spec
open WindowAnimation

/-- PRIMARY SPEC
A-6 and X-7. An owner survives publication exactly when it has a matching
transaction and at least one active updated channel. Lookup uses the full
owner including birth. Global reduce motion retires all owners. -/
def window_tracks : Prop :=
  ∀ (s : State) (lim : Limits) (current : Transactions.Snapshot)
    (owner : Lifecycle.Owner) (t : Anim.Tracks),
    (owner,t) ∈ (s.stage lim current).1.tracks ↔
      (s.forceReduce = false ∧ ∃ old, s.targets = some old ∧ ∃ tx,
        (owner,tx) ∈ Transactions.compute old current s.pending ∧
        t = Anim.Tracks.update lim s.clock.animation tx (s.tracks.lookup owner)) ∧
      t.active s.clock.animation = true

/-- PRIMARY SPEC
A-7. A successful animation publication remembers only unprojected model
targets, consumes pending animation, and preserves the application batch,
retained tree and identity of every layout path. Idle publication returns
the identical target frame. Otherwise paint uses the sampled dispatch tree. -/
def window_animation : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (s : State) (cfg : Snapshot.Context lim)
    (session : Lifecycle.Session μ) (target : Snapshot.Frame σ μ ε lim)
    (out : Output σ μ ε lim), s.publish cfg session target = .ok out →
    (∃ current, Transactions.snapshot session target.layout.root cfg.controls = .ok current ∧
      out.state.targets = some current ∧ s.stage lim current = (out.state,out.errors)) ∧
    out.state.pending = none ∧ out.frame.toBatch = target.toBatch ∧
    out.frame.tree = target.tree ∧
    (∀ path, (out.frame.layout.root.locate path).map LaidOut.id =
      (target.layout.root.locate path).map LaidOut.id) ∧
    (if out.state.tracks.isEmpty then out.frame = target else
      out.frame.layout.root = target.layout.root.present (out.state.samples session) cfg.clip ∧
      out.frame.layout.root.paint cfg.scale cfg.controls = .ok out.frame.painted)

/-- PRIMARY SPEC
A-5. Window animation adds a frame exactly when at least one owner has
a live channel. No tracks leave the host plan entirely unchanged. -/
def window_animation_demand : Prop :=
  ∀ (s : State) (interval : Nat) (host : Scheduler.Plan),
    ((s.plan interval host).frame = true ↔ host.frame = true ∨
      ∃ item ∈ s.tracks, item.2.active s.clock.animation = true) ∧
    (s.tracks = [] → s.plan interval host = host)

/-- SECONDARY SPEC
A-6. Splitting accepted messages across retries yields the same pending
request as their concatenation, including plain or empty suffixes. -/
def window_animation_retry : Prop :=
  ∀ (μ : Type) (s : State) (xs ys : List (μ × Option Animation)),
    (s.accept xs).accept ys = s.accept (xs ++ ys) ∧
    (s.pending = none → (s.accept xs).pending = Anim.Transaction.latest xs)

end LeanGtk.Spec

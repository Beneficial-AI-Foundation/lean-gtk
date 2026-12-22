import LeanGtk.App.Runtime

/-! # Runtime presentation and animation (Plan.md §4.7 V-5, §4.8 A-5…A-7 and §4.9 X-7) -/

namespace LeanGtk.Spec
open LeanGtk.Runtime

/-- PRIMARY SPEC
A-5. The actual step requests a frame exactly for host demand or some
active matched owner, transition, scroll or control. No idle host wake is postponed by animation. -/
def animation_runtime_plan : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let n := (stepWith mode p s e cs).1
    let out := (stepWith mode p s e cs).2
    let host := Host.plan n.cfg.host n.subscriptions n.host n.dirty (!out.retry.isEmpty)
    (out.frame = true ↔ host.frame = true ∨
      (∃ item ∈ n.animation.tracks, item.2.active n.animation.clock.animation = true) ∨
      Scheduler.running n.animation.clock (WindowAnimation.transitionDeadlines n.transitions) = true ∨
      Scheduler.running n.animation.clock (n.animation.scroll.deadlines n.animation.clock.animation) = true ∨
      (∃ m ∈ n.animation.controls.live, m.active n.animation.clock.animation = true)) ∧
    ∀ t, host.wakeAt = some t → ∃ w, out.wakeAt = some w ∧ w ≤ t

/-- PRIMARY SPEC
A-6. Every deferred message budget keeps the exact request accumulated
from the live, accepted portion. No rejected callback supplies an animation. -/
def animation_runtime_pending : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let incoming := receiveInput p s e
    let part := Host.drain incoming.state
    let next := (stepWith mode p s e cs).1
    (!(incoming.retry.isEmpty && part.state.queue.items.isEmpty)) →
      next.animation.pending = (s.animation.accept part.transactions).pending

/-- PRIMARY SPEC
A-6 and X-7. Successful publication retains precisely active channels of
matching transactions using the accepted requests and old model targets.
Host reduction clears every track, including on an appearance event. -/
def animation_runtime_tracks : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let part := Host.drain (receiveInput p s e).state
    let req := (s.animation.accept part.transactions).pending
    let staged := (animate s e part.transactions).1
    let n := (stepWith mode p s e cs).1
    let out := (stepWith mode p s e cs).2
    out.published →
      n.animation.pending = none ∧
      (∀ v, e = .appearance v → v.reduceMotion = true → n.animation.tracks = []) ∧
      ∃ current, n.animation.targets = some current ∧ ∀ owner t,
        (owner,t) ∈ n.animation.tracks ↔
        (staged.forceReduce = false ∧ ∃ old, s.animation.targets = some old ∧ ∃ tx,
          (owner,tx) ∈ Transactions.compute old current req ∧
          t = Anim.Tracks.update lim staged.clock.animation tx (s.animation.tracks.lookup owner)) ∧
        t.active staged.clock.animation = true

/-- PRIMARY SPEC
A-7 and V-5. On every actual publication, the installed routing geometry,
accessibility bounds with current policy, and displayed reference pixels
all refer to the same sampled frame. Its paths keep the model identities.
The matched base is repainted with the live control samples. Only the
transition compositor may transform those pixels or add retiring paint.
Reduction and disabled interaction animation clear the control registry. -/
def animation_runtime_frame : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let w := update mode p s (receiveInput p s e) cs e
    let n := (stepWith mode p s e cs).1
    let out := (stepWith mode p s e cs).2
    let cfg := w.state.cfg.context
    let routing := Host.routing n.cfg.host n.subscriptions
    out.published →
      ∃ (target : Snapshot.Frame σ μ ε lim) (a : Prepared σ μ ε lim),
        let frame := a.frame w.state
        Snapshot.buildWith mode.prepare cfg p w.state.tree ⟨n.model,[]⟩ = .ok target ∧
        n.host.route.root = some frame.layout.root ∧
        n.accessibility = some (A11y.derive frame.layout.root n.host.route.focus
          ⟨routing.focusable,routing.secure⟩) ∧
        (∀ path, (frame.layout.root.locate path).map LaidOut.id =
          (target.layout.root.locate path).map LaidOut.id) ∧
        a.base.frame.layout.root.paint cfg.scale cfg.controls = .ok a.base.frame.painted ∧
        n.animation.controls = a.controls.state ∧
        w.state.animation.controls.stage w.state.cfg.controlMotion w.state.animation.forceReduce
          w.state.animation.clock.animation (prospective w.state target.tree) cfg.controls
          target.layout.root = .ok (a.controls.state,a.controls.errors) ∧
        (w.state.animation.forceReduce = true ∨ w.state.cfg.controlMotion = false →
          n.animation.controls.live = []) ∧
        a.base.frame.layout.root.paint cfg.scale cfg.controls
          (ControlMotion.lookup n.animation.controls.live (prospective w.state target.tree)
            w.state.animation.clock.animation) = .ok (a.source cfg).painted ∧
        n.transitions = a.layers ∧
        w.state.prepare target = .ok a ∧
        a.layers.paint (a.source cfg) w.state.animation.clock.animation w.state.viewport
          w.state.animation.forceReduce = .ok frame.painted ∧
        ∃ b, n.front = some b ∧
          b.surface = Presentation.fresh w.state.cfg.target frame.displayList

end LeanGtk.Spec

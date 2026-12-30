import LeanGtk.App.Route

/-! # Pure native input routing (Plan.md §3.3, §4.6 H-3–H-5, §4.7 V-2, §4.11 C-1) -/

namespace LeanGtk.Spec

open Route

/-- PRIMARY SPEC
Every native batch follows the validated event order. The resulting messages
and errors match ordered appends, preserving handler and subscription order.
Only validated events enter activation history. Input alone cannot advance the
committed task lifetimes (H-3, V-2, C-1). -/
def routing_order : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α)
      (now : Instant) (raw : List RawEvent),
    let out := batch cfg s now raw
    out = reference cfg s now raw ∧
    out.events = (Validator.run lim s.stream raw).events ∧
    Validator.Valid lim s.stream out.events out.state.stream ∧
    out.state.session = s.session ∧
    out.state.activation = out.events.foldl (fun a e => (a.observe e).1)
      (s.activation.tick lim now)

/-- PRIMARY SPEC
One commit advances the lifecycle session exactly once, repairs keyboard focus
in the new presentation and cancels any expired pointer owner. Closing the
window removes the presentation, grab, editor and focus (V-2, H-4, H-5). -/
def routing_present : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α)
      (now : Instant) (root : LaidOut μ lim) (fresh : Bool),
    let out := (present cfg s now root fresh).state
    let ended := (Route.close cfg s).state
    let session := (Lifecycle.step s.session (some root.source)).1
    let ctx : Grab.Context μ lim := { root, session, accept := cfg.accept }
    out.root = some root ∧ out.session = session ∧
    out.focus = (Focus.Scope.ofTree root cfg.focusable).repair s.focus ∧
    ((Grab.repair ctx s.grab).state = none → out.grab = none) ∧
    ended.session = (Lifecycle.step s.session none).1 ∧ ended.root = none ∧
    ended.grab = none ∧ ended.editor = none ∧ ended.focus = none

/-- PRIMARY SPEC
An admitted press cannot bubble to a protected ancestor. Protected controls
require explicit gate approval. A live grab with continuing authorization
survives the new frame with its current route, if a protected holder is not covered there and shows the texts that it showed when
it was pressed (H-4, H-8). -/
def routing_grab : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α)
      (now : Instant) (root : LaidOut μ lim) (fresh : Bool),
    let session := (Lifecycle.step s.session (some root.source)).1
    let ctx : Grab.Context μ lim := { root, session, accept := cfg.accept }
    (∀ t p, allowed cfg ctx s t p →
      (∀ a ∈ t.ancestors, cfg.secure a.id = false) ∧
      (cfg.secure t.id → cfg.permit s.gate ctx s.activation.now t p = true)) ∧
    ∀ held, (Grab.repair ctx s.grab).state = some held →
      (∀ a ∈ held.recipient.target.ancestors, cfg.secure a.id = false) →
      (cfg.secure held.recipient.target.id → s.approved = some held.recipient.owner ∧
        cfg.clear root held.recipient.target.id = true ∧
        ∀ p, held.recipient.press = some p → held.recipient.target.node.words = p.words) →
      (present cfg s now root fresh).state.grab = some held

end LeanGtk.Spec

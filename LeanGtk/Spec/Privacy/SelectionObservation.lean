import LeanGtk.Backend.X11.Restricted

/-! # Observing X11 submissions (Plan.md §4.11 C-0, C-5, review/PLAN.md §1b)

These observations concern the backend's acceptance of an application
operation. A local paste may complete without sending a single X11 packet.
-/

namespace LeanGtk.Spec
open X11 X11.Multi WindowRoster

/-- The selected branch and its actual arguments before the iteration,
including a successful return from the submission function. -/
def SelectionCall {σ μ ε ρ : Type} {lim : Limits} (s : Multi.State σ μ ε ρ lim)
    (wire : MultiSession.State lim) (rt : Windows.Machine σ μ ε ρ lim)
    (o : Owner) (r : Commands.Receipt μ ε) (w : MultiSession.State lim) : Prop :=
  s.handlingSlot ∧ s.session = some wire ∧ s.runtime = some rt ∧
    rt.clipboard = some (o,r) ∧ s.awaiting = false ∧ s.submit wire rt o r = .ok w

/-- The live slot's checked payload or paste request determines exactly
what the wire accepted under this owner and transaction identifier. -/
def SelectionAccepted {σ μ ε ρ : Type} {lim : Limits} (wire : MultiSession.State lim)
    (rt : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε)
    (tag now : Nat) (w : MultiSession.State lim) : Prop :=
  ∃ win, rt.state.windows[o]?.filter (fun _ => rt.state.roster.live o) = some win ∧
    let checked := Clipboard.request lim (win.host.route.activation.tick lim now) r.request
    ((∃ p, checked = .ok (some (.copy p)) ∧
        wire.submitSelection o tag .clipboard (.claim p) = .ok w) ∨
      (((∃ k, checked = .ok (some (.paste k))) ∨
        (∃ ticket, checked = .ok (some (.fieldPaste ticket)))) ∧
        wire.submitSelection o tag .clipboard (.read .utf8) = .ok w))

/-- PRIMARY SPEC
C-0, C-5. In every successful iteration the trace predicate detects exactly
the accepted slot calls. Each installs the changed session with the same
runtime and consumes wire availability, even for an immediate local result.
Incoming selection messages and receipt turns alone do not qualify. -/
def selection_observation : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (e : Edge σ μ ε ρ lim), iteration e.1 = .ok e.2 →
    let s := e.1.1
    let t := e.2.value.1
    (Submission e ↔ ∃ wire rt o r w, SelectionCall s wire rt o r w) ∧
    ∀ wire rt o r w, SelectionCall s wire rt o r w →
      t.session = some w ∧ t.runtime = some rt ∧ wire ≠ w ∧
      wire.selections.available = true ∧ w.selections.available = false ∧
      beginSelection wire rt o r s.selectionTag (s.now-s.epoch) = .ok w ∧
      SelectionAccepted wire rt o r s.selectionTag (s.now-s.epoch) w

end LeanGtk.Spec

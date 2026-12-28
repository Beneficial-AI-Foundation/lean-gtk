import LeanGtk.App.History

/-! # Window histories and the host boundary (Plan.md §4.11 C-1, §4.7 V-10)

Projection transfers properties already proved for ordinary runs. It cannot transfer a
claim about the origin of a gesture from the old host rule. A restricted budget can
change decisions and is deliberately kept separate in the projection. -/

namespace LeanGtk.Spec
open Windows WindowRoster

/-- PRIMARY SPEC
V-10, C-1. Every initialized ordinary window history gives an old run ending at
the same machine, with exactly its processed messages, output receipts and newly
occupied clipboard slots, each in order. Rejections contribute none of these. -/
def window_history_projection : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run none p cfg mode serialize m entries →
    Windows.Run p mode m
      ((entries.filterMap History.Entry.report?).flatMap (·.processed))
      ((entries.filterMap History.Entry.report?).flatMap (·.records.toList))
      (entries.flatMap History.Entry.slots)

/-- PRIMARY SPEC
C-1. In ordinary and restricted histories every host-only update preserves the
global serial, clock and roster, and the exact stored ledger for each window lifetime.
This includes a window awaiting retirement and a window whose dwell gate is reset.
A failed call leaves the entire prior machine in place. -/
def window_host_ledgers : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run profile p cfg mode serialize m entries →
    ∀ e ∈ entries,
      (∀ change, e.stage = .host change → ∃ prior, e.prior = some prior ∧
        e.result.state.serial = prior.state.serial ∧
        e.result.state.global.clock = prior.state.global.clock ∧
        e.result.state.roster = prior.state.roster ∧
        ∀ o, History.ledger? e.result o = History.ledger? prior o) ∧
      (∀ failure, e.stage = .rejected failure → e.prior = some e.result)

/-- SECONDARY SPEC
C-1. Negative control for the old rule. At any stored window of an initialized
ordinary history, edit only its activation ledger as if a mouse menu choice had
occurred. The new ledger accepts the issued token. The old run relation allows
this with the very same transcripts, but no host-only change in the new relation
can perform the edit. This is a limitation of the old rule, not a backend call. -/
def window_host_counterexample : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run none p cfg mode serialize m entries →
    ∀ (o : Owner) w, m.state.windows[o]? = some w →
      let chosen := w.host.route.activation.choose .mouse
      let edited := {w with host.route.activation := chosen.1}
      let next := {m with state.windows := m.state.windows.insert o edited}
      (∃ token, chosen.2 = some token ∧ chosen.1.accepts lim token = true) ∧
      History.ledger? next o = some chosen.1 ∧ History.ledger? next o ≠ History.ledger? m o ∧
      Windows.Run p mode next
        ((entries.filterMap History.Entry.report?).flatMap (·.processed))
        ((entries.filterMap History.Entry.report?).flatMap (·.records.toList))
        (entries.flatMap History.Entry.slots) ∧
      ∀ change, ¬ History.Between m change next

end LeanGtk.Spec

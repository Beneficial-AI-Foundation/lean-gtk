import LeanGtk.App.History
import LeanGtk.App.HistoryLedger
import LeanGtk.App.HistoryUnique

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

/-- SECONDARY SPEC
C-1. Each nonempty prefix of a window history reaches its recorded machine
from startup, with ordered clocks, generations and reservation bounds. -/
def window_history_prefix : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run profile p cfg mode serialize m entries →
    ∀ pre (last : History.Entry σ μ ε ρ lim), pre ++ [last] <+: entries →
      History.Run profile p cfg mode serialize last.result (pre ++ [last]) ∧
      History.Fresh last.result (pre ++ [last])
        (History.traceActions profile mode p cfg serialize (pre ++ [last]))

/-- PRIMARY SPEC
C-1. At every initialized prefix, each stored ledger, including one awaiting
retirement, equals replay. Acceptance means an unexpired validated gesture
at the same index in validator and window output. This identifies a modeled
gesture and leaves physical origin and consent to an action open. -/
def live_ledger_replay : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run profile p cfg mode serialize m entries →
    (∀ o, (Activation.Trace.replay lim
      (History.traceActions profile mode p cfg serialize entries o)).issued ≤ m.state.serial) ∧
    ∀ (o : Owner) w, m.state.windows[o]? = some w →
      let ledger := w.host.route.activation
      ledger = Activation.Trace.replay lim
        (History.traceActions profile mode p cfg serialize entries o) ∧
      ledger.issued ≤ m.state.serial ∧
      ∀ token, ledger.accepts lim token = true ↔
        ∃ t, History.ValidatedMint profile mode p cfg serialize entries o token t ∧
          t ≤ ledger.now ∧ ledger.now ≤ t + lim.activationWindow ∧
          ∃ pos, History.Position.Issues profile mode p cfg serialize entries o token t pos ∧
            ∃ prior raw source out, pos.call.prior = some prior ∧
              prior.state.windows[o]? = some source ∧ pos.call.report? = some out ∧
              ((pos.call.stage = .step (.native o raw) out ∧ prior.state.roster.live o = true) ∨
               (pos.call.stage = .resume out ∧ prior.turn? = some (o,.native raw,source))) ∧
              (Validator.run lim source.host.route.stream [raw]).events[pos.eventIndex]? =
                some pos.event ∧ out.events[pos.eventIndex]? = some (o,pos.event)

/-- PRIMARY SPEC
C-1. Every mint lies below the global counter. Equal serials in any two
prefixes identify one full owner, token, time, call and event position,
even after expiry or retirement and reuse of a window key. -/
def serial_unique_across_windows : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run profile p cfg mode serialize m entries →
    (∀ o token t, Activation.Trace.Mint lim
      (History.traceActions profile mode p cfg serialize entries o) token t →
      token.serial < m.state.serial ∧
      ∃ pos, History.Position.Issues profile mode p cfg serialize entries o token t pos) ∧
    ∀ left right, left <+: entries → right <+: entries →
      ∀ o q a b t u pos other,
        History.Position.Issues profile mode p cfg serialize left o a t pos →
        History.Position.Issues profile mode p cfg serialize right q b u other →
        a.serial = b.serial →
        o = q ∧ a = b ∧ t = u ∧ pos.before = other.before ∧ pos.call = other.call ∧
          pos.left = other.left ∧ pos.event = other.event ∧ pos.right = other.right ∧
          pos.eventIndex = other.eventIndex

/-- SECONDARY SPEC
C-1. An issued token remains acceptable to a stored ledger exactly for the
issuing generation through the inclusive deadline. A command can still face
additional policy checks. -/
def window_mint_scope : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run profile p cfg mode serialize m entries →
    ∀ earlier, earlier <+: entries → ∀ o token t pos,
      History.Position.Issues profile mode p cfg serialize earlier o token t pos →
      ∀ (target : Owner) w, m.state.windows[target]? = some w →
        (w.host.route.activation.accepts lim token = true ↔
          o = target ∧ w.host.route.activation.now ≤ t + lim.activationWindow)

end LeanGtk.Spec

import LeanGtk.App.History
import LeanGtk.App.HistoryLedger
import LeanGtk.App.HistoryUnique
import LeanGtk.Backend.X11.AuthorizedHistory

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

open Driver.XHost.Source
open Portal.Dispatch (live ledger method)

/-- PRIMARY SPEC
C-0, C-1. Extend the window history guarantee to two X11 handoffs.
For a desktop portal method allowed to start, recover its original output
record, live owner generation, validated mint, matching checked operation,
serialized payload and reply serial. The inclusive deadline applies at
each new first-byte check. For every privileged clipboard submission in
any completed turn, recover the same lifetime's validated mint and exact
UTF-8 claim at wire acceptance. This concerns validated inputs and pure
handoffs. Physical consent and native delivery remain outside the claim. -/
def handoff_has_mint : Prop :=
  (∀ {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (config : X11.Backend.Config μ .default) (name data : ByteArray) (now : Instant)
      (address : DBus.Address) (complete : Portal.Dispatch.Completion → Option μ)
      (uid : UInt32) (requested available vsync latching : Bool)
      (first bus : Driver.Loop.Service (Model μ ε) σ μ ε)
      (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε)
      (stop : Option Duration) (current : Driver.XHost.Batch (Model μ ε) σ μ ε ρ)
      (host : Driver.Loop.State (Model μ ε) σ μ ε ρ) ready scheduled sample bytes msg,
    let initial := desktop address complete first x out requested available vsync latching
    Driver.Loop.start (Driver.Loop.portals σ μ ε address complete).config uid now
      (Driver.Loop.portals σ μ ε address complete).hooks = .ok first →
    X11.Multi.start p config name data mode now = .ok (x,out) →
    Driver.XHost.Batch.Reached stop initial current → Boundary stop current bus →
    ObservedStart current host bus ready scheduled sample bytes msg →
    let time := sample - current.display.epoch
    ∃ cfg entries past earlier suffix prior u o d job req w m window issued,
      Evidence address complete uid first bus none p mode initial current (some cfg) entries past ∧
      Emission address complete uid first bus none p mode (some cfg) entries past bytes 0
        earlier suffix prior u o d job req w ∧
      (∃ entry ∈ entries, ∃ input report route,
        entry.budget? p cfg true = some input ∧ entry.report? = some report ∧
        (job.owner,job.receipt) ∈ report.records.toList ∧
        input.judge p job.owner = some route ∧ route.activation.accepts .default req.token = true) ∧
      job.receipt.command = Cmd.guarded req.token req.operation ∧
      job.receipt.request = .privileged req.token req.operation ∧
      prior.model.emit u.windows u.now = some d ∧ d.model.firstByte u.windows u.now = true ∧
      (∃ origin, live u.windows job.owner = some origin ∧
        (ledger u.windows u.now origin).accepts .default req.token = true) ∧
      Driver.Loop.Settled current.display current.out m ∧ History.Run none p cfg mode true m entries ∧
      bus.pump.model.job = some job ∧ live m.state job.owner = some window ∧
      Portal.Commands.prepare .default (ledger m.state time window) job.peer job.receipt = .ok req ∧
      req.Matches .default job.peer ∧ bus.pump.model.pending? = some req.payload ∧
      DBus.Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
      bytes = w.bytes ∧ msg.serial = w.serial ∧ bus.pump.model.Tracks msg.serial ∧
      bus.pump.model.firstByte m.state time = true ∧
      History.ValidatedMint none mode p cfg true entries job.owner req.token issued ∧
      Portal.Dispatch.Mint .default
        ((History.traceActions none mode p cfg true entries job.owner).map
          Portal.Dispatch.History.translate) req.token issued ∧
      issued ≤ (ledger m.state time window).now ∧
      (ledger m.state time window).now ≤ issued + Limits.default.activationWindow ∧
      time ≤ issued + Limits.default.activationWindow ∧
      ∀ later, issued + Limits.default.activationWindow < later - current.display.epoch →
        host.permit current.display current.out later = false) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ lim) name data now profile ime s out
      (requested available paced latched : Bool) seen edges final,
    X11.Multi.Opened p cfg name data mode now profile ime s out →
    let initial := ((s.share (if profile.isSome then false else requested && available)).pace
      paced).latch latched
    X11.Multi.Installation.Execution initial seen edges final →
    ∀ edge ∈ edges, X11.Multi.Submission edge →
      ∀ owner receipt token op,
      edge.1.1.runtime.bind (·.clipboard) = some (owner,receipt) →
      receipt.request = .privileged token op →
      let state := edge.1.1
      let time := state.now - state.epoch
      ∃ after entries earlier settings wire m next text activation payload issued,
        X11.Multi.Iteration.Path profile p mode initial seen edges final after entries ∧
        earlier <+: entries ∧ History.Run profile p settings mode true m earlier ∧
        X11.Multi.SlotTransfer.Handoff state wire m owner receipt next ∧
        edge.2.value.1.session = some next ∧ edge.2.value.1.runtime = some m ∧
        edge.2.value.1.selectionTag = state.selectionTag ∧
        op = .clipboardWrite text ∧ receipt.command = .clipboardWrite token text ∧
        X11.Multi.SlotTransfer.WriteOrigin profile p settings mode earlier owner receipt token text ∧
        m.state.roster.live owner = true ∧ History.ledger? m owner = some activation ∧
        (activation.tick lim time).accepts lim token = true ∧
        History.ValidatedMint profile mode p settings true earlier owner token issued ∧
        issued ≤ activation.now ∧ max activation.now time ≤ issued + lim.activationWindow ∧
        payload.text = text ∧ payload.bytes = Utf8.encode text ∧
        wire.submitSelection owner state.selectionTag .clipboard (.claim payload) = .ok next)

/-- SECONDARY SPEC
C-0, C-1. At every scheduled desktop service write, a pending method
call is observed exactly for a protected emission. Every attempt at
zero checks its own sample. A positive cursor continues the original
message. A reported write error retires the service even on close error.
An acknowledgment alone makes no claim about native delivery. -/
def portal_handoff_coverage : Prop :=
  ∀ {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (config : X11.Backend.Config μ .default) (name data : ByteArray) (now : Instant)
      (address : DBus.Address) (complete : Portal.Dispatch.Completion → Option μ)
      (uid : UInt32) (requested available vsync latching : Bool)
      (first bus : Driver.Loop.Service (Model μ ε) σ μ ε)
      (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε)
      (stop : Option Duration) (current : Driver.XHost.Batch (Model μ ε) σ μ ε ρ)
      (host : Driver.Loop.State (Model μ ε) σ μ ε ρ) ready scheduled bytes offset,
    let initial := desktop address complete first x out requested available vsync latching
    Driver.Loop.start (Driver.Loop.portals σ μ ε address complete).config uid now
      (Driver.Loop.portals σ μ ε address complete).hooks = .ok first →
    X11.Multi.start p config name data mode now = .ok (x,out) →
    Driver.XHost.Batch.Reached stop initial current → Boundary stop current bus →
    host.service = some bus →
    host.work current.display current.out ready scheduled = .ok (.write bytes offset) →
    ∃ settings entries past,
      Evidence address complete uid first bus none p mode initial current settings entries past ∧
      Handoff address complete uid first bus none p mode settings entries past bytes offset ∧
      ((∃ msg, PendingCall bus bytes msg) ↔
        ∃ earlier suffix prior u o d job req w,
          Emission address complete uid first bus none p mode settings entries past bytes offset
            earlier suffix prior u o d job req w) ∧
      (∀ msg, PendingCall bus bytes msg →
        ∃ earlier suffix prior u o d job req w,
          Emission address complete uid first bus none p mode settings entries past bytes offset
            earlier suffix prior u o d job req w ∧
          DBus.Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
          msg.serial = w.serial ∧
          ∀ sample, Attempt none p mode settings entries current host bus job req w
            bytes offset suffix sample) ∧
      ∀ err closed, (Driver.XHost.peerClosed (Driver.XHost.serviceResult host scheduled
        (.ok (.write bytes offset)) (.error err)) closed).service = none

/-- SECONDARY SPEC
C-0, C-1. At each admitted clipboard submission attempt, even before
a later failure, the slot traces to a checked write in this history.
A successful claim has a validated mint and the exact payload. A refusal
has the actual policy, authorization or wire failure. The prefix relation
drops the outer fuel bound and retains each real iteration. -/
def clipboard_handoff_prefix : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ lim) name data now profile ime s out
      (requested available paced latched : Bool) seen edges final,
    X11.Multi.Opened p cfg name data mode now profile ime s out →
    let initial := ((s.share (if profile.isSome then false else requested && available)).pace
      paced).latch latched
    X11.Multi.Installation.Execution initial seen edges final →
    ∀ i b, X11.Multi.Before final i b → b.1.handlingSlot → b.1.awaiting = false →
      ∀ owner receipt token op,
      b.1.runtime.bind (·.clipboard) = some (owner,receipt) →
      receipt.request = .privileged token op →
      ∃ before entries a xs edits settings wire m text,
        X11.Multi.Iteration.Path profile p mode initial seen edges final before entries ∧
        X11.Multi.Iteration.Accumulated profile p mode final i before entries a xs b (some settings) edits ∧
        let prefixEntries := entries ++ (X11.Multi.Iteration.admissionEntries final i ++ edits)
        History.Run profile p settings mode true m prefixEntries ∧
        X11.Multi.SlotTransfer.Selected b.1 wire m owner receipt ∧ op = .clipboardWrite text ∧
        X11.Multi.SlotTransfer.WriteOrigin profile p settings mode prefixEntries owner receipt token text ∧
        ((∃ next result, b.1.submit wire m owner receipt = .ok next ∧
          X11.Multi.iteration b = .ok result ∧ X11.Multi.Submission (b,result) ∧
          result.value.1.session = some next ∧
          X11.Multi.SlotTransfer.VerifiedClaim profile p settings mode prefixEntries
            b.1 wire m owner receipt next token op) ∨
         ∃ e, b.1.submit wire m owner receipt = .error e ∧
           X11.Multi.SlotTransfer.Refusal b.1 wire m owner receipt e)

end LeanGtk.Spec

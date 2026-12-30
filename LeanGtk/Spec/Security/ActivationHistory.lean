import LeanGtk.Backend.HeadlessHistory
import LeanGtk.Backend.Wayland.LoopHistory
import LeanGtk.Backend.Wayland.TransferHistory
import LeanGtk.App.History
import LeanGtk.Backend.Win.TransferHistory
import LeanGtk.Backend.Mac.TransferHistory
import LeanGtk.App.EmbedHistory
import LeanGtk.Backend.X11.SingleHistory
import LeanGtk.App.HistoryLedger
import LeanGtk.App.HistoryUnique
import LeanGtk.Backend.X11.AuthorizedHistory
import LeanGtk.Backend.X11.ClaimHistory
import LeanGtk.Backend.X11.Scoped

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
A failed call leaves the entire prior machine in place.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_host_ledgers`. -/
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
from startup, with ordered clocks, generations and reservation bounds.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_history_prefix`. -/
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
gesture and leaves physical origin and consent to an action open.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_ledger_replay`. -/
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
even after expiry or retirement and reuse of a window key.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_serial_unique`. -/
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
additional policy checks.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_mint_scope`. -/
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

open Runtime.History

/-- PRIMARY SPEC
C-1. From the single-window start in either mode, a token is accepted exactly
when a validated native gesture issued it and its inclusive deadline still holds.
A qualifying event at the next idle input actually issues a fresh, accepted token. -/
def single_token_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (model : σ) (initial : List (Cmd μ ε)) (s : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (entries : List (Entry σ μ ε ρ lim)),
    Run p cfg mode model initial s out entries →
    (∀ token, s.host.route.activation.accepts lim token = true ↔
      ∃ t, ValidatedMint p entries token t ∧ t ≤ s.host.clock.now ∧
        s.host.clock.now ≤ t + lim.activationWindow) ∧
    (Runtime.continuation (ρ := ρ) s out = none →
      ∀ (raw : RawEvent) (before after : List Event) (event : Event),
      (Validator.run lim s.host.route.stream [raw]).events = before ++ event :: after →
      Activation.genuine event = true →
      let result := Runtime.stepWith mode p s (.native raw) out.retryCommands
      let history := entries ++ [Entry.mk s (.native raw) out.retryCommands result.1 result.2]
      Run p cfg mode model initial result.1 result.2 history ∧
      ∃ token, s.host.route.activation.issued ≤ token.serial ∧
        result.1.host.route.activation.accepts lim token = true ∧
        ValidatedMint p history token s.host.clock.now)

/-- PRIMARY SPEC
C-0, C-1. Single-window command decisions plus the still pending suffix exactly
reconstruct the original order. Each privileged receipt at any position has
the same checked command and payload, with a validated mint already live at
that decision. This concerns the receipt, before a host acts on it. -/
def single_receipt_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (model : σ) (initial : List (Cmd μ ε)) (s : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (entries : List (Entry σ μ ε ρ lim)),
    Run p cfg mode model initial s out entries →
    entries.flatMap Entry.decided ++ out.retryCommands =
      initial ++ entries.flatMap (Entry.created mode p) ∧
    ∀ (pre post : List (Entry σ μ ε ρ lim)) (entry : Entry σ μ ε ρ lim)
      (before after : List (Commands.Receipt μ ε)) (r : Commands.Receipt μ ε)
      (token : UserActivation) (op : Privileged),
      entries = pre ++ entry :: post → entry.output.records = before ++ r :: after →
      r.request = .privileged token op →
      r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
      r.command ∈ initial ++ (pre ++ [entry]).flatMap (Entry.created mode p) ∧
      initial ++ entries.flatMap (Entry.created mode p) =
        (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token op ::
          ((Commands.commanded after).map Commands.Receipt.command ++
            post.flatMap Entry.decided ++ out.retryCommands) ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ∃ t, ValidatedMint p (pre ++ [entry]) token t ∧ t ≤ entry.result.host.clock.now ∧
        entry.result.host.clock.now ≤ t + lim.activationWindow

/-- PRIMARY SPEC
C-0, C-1. A guarded retry in either initialized mode stays in its precise
position behind backpressure or receives one fresh decision. A previous
mint retains its original inclusive deadline, even on a backward sample.
Without a live validated mint at issue the receipt is an explicit denial.
A queued command can have been supplied by the host before the gesture. -/
def single_retry_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (model : σ) (initial : List (Cmd μ ε)) (s : Runtime.State σ μ lim)
    (last : HostOutput μ ε) (entries : List (Entry σ μ ε ρ lim)) (i : HostInput μ ρ)
    (before after : List (Cmd μ ε)) (token : UserActivation) (op : Privileged),
    Run p cfg mode model initial s last entries →
    (Runtime.continuation (ρ := ρ) s last = none ∨ Runtime.continuation s last = some i) →
    last.retryCommands = before ++ Cmd.guarded token op :: after →
    let result := Runtime.stepWith mode p s i last.retryCommands
    let history := entries ++ [Entry.mk s i last.retryCommands result.1 result.2]
    let records := Commands.commanded result.2.records
    let cmd : Cmd μ ε := Cmd.guarded token op
    let tail := after ++ Runtime.History.offered mode p s i []
    let live := (Runtime.History.issueLedger s i).accepts lim token = true
    Run p cfg mode model initial result.1 result.2 history ∧
    (live ↔ ∃ t, ValidatedMint p history token t ∧ t ≤ Runtime.History.inputNow s i ∧
      Runtime.History.inputNow s i ≤ t + lim.activationWindow) ∧
    (∀ t, ValidatedMint p entries token t →
      (live ↔ Runtime.History.inputNow s i ≤ t + lim.activationWindow)) ∧
    ((∃ waiting, waiting ≠ [] ∧ before = records.map Commands.Receipt.command ++ waiting ∧
      result.2.retryCommands = waiting ++ cmd :: tail) ∨
     (∃ (left : List (Commands.Receipt μ ε)), ∃ r right, records = left ++ r :: right ∧ left.map Commands.Receipt.command = before ∧
      r.command = cmd ∧ right.map Commands.Receipt.command ++ result.2.retryCommands = tail ∧
      (¬live → r.request = .denied Cmd.denied) ∧
      (live → r.request = match cmd.check with
        | .ok () => .privileged token op
        | .error reason => .denied reason)))

/-- PRIMARY SPEC
C-0, C-1. Trace a simulated clipboard value in a fixed-mode Headless
script to the last authorized write, including repetitions of the same text.
The script starts with the program's own initialization and makes no direct
edits to the machine. Its native input may be simulated by the test. -/
def headless_write_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (m : Headless.Machine σ μ ε lim) (text : String),
    Headless.Calls p cfg mode (.ok m) → m.clipboard = some text →
    ∃ entries last pre e post before r after token,
      Run p cfg mode p.init.1 p.init.2 m.state last entries ∧
      Runtime.continuation (ρ := ρ) m.state last = none ∧ m.pending = last.retryCommands ∧
      entries = pre ++ e :: post ∧ e.output.records = before ++ r :: after ∧
      r.request = .privileged token (.clipboardWrite text) ∧
      Headless.NoWrite after ∧ (∀ d ∈ post, Headless.NoWrite d.output.records) ∧
      r.command = Cmd.guarded token (.clipboardWrite text) ∧ r.command.check = .ok () ∧
      r.command ∈ p.init.2 ++ (pre ++ [e]).flatMap (Entry.created mode p) ∧
      e.result.host.route.activation.accepts lim token = true ∧
      ∃ t, ValidatedMint p (pre ++ [e]) token t ∧ t ≤ e.result.host.clock.now ∧
        e.result.host.clock.now ≤ t + lim.activationWindow

/-- SECONDARY SPEC
C-1. A failed Headless script used its entire continuation allowance, or the limits refused its last
budget (`headless_admission`). Its internal steps form an initialized prefix, in the first case still
awaiting continuation. The failed call returns no machine. -/
def headless_exhaustion_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (err : Error),
    Headless.Calls p cfg mode (.error err) →
      Headless.Exhaustion p cfg mode err ∨ Headless.Refusal p cfg mode err

/-- SECONDARY SPEC
C-0, C-1. Neither a host-supplied model nor startup commands can seed
authority in the first budget. This includes startWith by choosing p.init.
Unissued commands remain subject to a new decision at retry. -/
def single_initial_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (model : σ) (initial : List (Cmd μ ε)),
    let result := Runtime.startOwned p cfg model initial mode
    let e := Entry.mk (Runtime.History.seed cfg model) (.pump : HostInput μ ρ)
      initial result.1 result.2
    Run p cfg mode model initial result.1 result.2 [e] ∧
    ∀ (token : UserActivation) (op : Privileged),
      result.1.host.route.activation.accepts lim token = false ∧
      (∀ r ∈ result.2.records, r.request ≠ .privileged token op) ∧
      ∀ r ∈ Commands.commanded result.2.records,
        r.command = Cmd.guarded token op → r.request = .denied Cmd.denied

open Embed in
/-- PRIMARY SPEC
C-0, C-1. In an embedded session, every privileged operation handed to the
host matches its precise checked command, receipt and live validated gesture.
Count successful batches in order even around failed attempts. An idle session
whose limits allow the turn accepts a qualifying native input and gives its token live authority.
Otherwise the call is the error of the limits. -/
def embedded_handoff_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (model : σ) (initial : List (Cmd μ ε)) (s : Embed.Session σ μ ε ρ lim),
    (∀ (front rest : List (Attempt μ ε ρ)) (input : Option (Embed.Input μ ρ)) (b : Batch μ ε)
      (left right : List (Op μ ε)) (token : UserActivation) (op : Privileged),
      Calls p cfg model initial s (front ++ (input,.ok b) :: rest) →
      b.ops = left ++ .privileged token op :: right →
    ∃ pre entry before r after,
      Run p cfg .ordinary model initial entry.result entry.output (pre ++ [entry]) ∧
      pre.map visible = front.filterMap delivered ∧
      delivered (input,.ok b) = some (visible entry) ∧
      entry.output.records = before ++ r :: after ∧
      before.filterMap (fun x => operation x.request) = left ∧
      after.filterMap (fun x => operation x.request) = right ∧
      r.request = .privileged token op ∧ r.command = Cmd.guarded token op ∧
      r.command.check = .ok () ∧
      initial ++ (pre ++ [entry]).flatMap (Entry.created .ordinary p) =
        (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token op ::
          ((Commands.commanded after).map Commands.Receipt.command ++ entry.output.retryCommands) ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ∃ t, ValidatedMint p (pre ++ [entry]) token t ∧ t ≤ entry.result.host.clock.now ∧
        entry.result.host.clock.now ≤ t + lim.activationWindow) ∧
    (∀ (log : List (Attempt μ ε ρ)) (raw : RawEvent) (before after : List Event) (event : Event),
      Calls p cfg model initial s log → s.pending = none →
      (Validator.run lim s.state.host.route.stream [raw]).events = before ++ event :: after →
      Activation.genuine event = true →
    (s.verdict (.native raw) = .ok () ∧ ∃ next b tok, s.step (.native raw) = .ok (next,b) ∧
      Calls p cfg model initial next (log ++ [(some (.native raw),.ok b)]) ∧
      s.state.host.route.activation.issued ≤ tok.serial ∧
      next.state.host.route.activation.accepts lim tok = true) ∨
    ∃ e, s.verdict (.native raw) = .error e ∧ s.step (.native raw) = .error e)

open X11.Backend in
/-- PRIMARY SPEC
C-0, C-1. Each privileged record in a single-window X11 report has an ordered
checked command and live validated mint in the corresponding runtime prefix.
Every qualifying event in a report issues a fresh accepted token there. The
host remains responsible for later execution. -/
def single_x11_handoff_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : X11.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (s : X11.Backend.State σ μ ε ρ lim)
    (front rest : List (HostOutput μ ε)) (report : HostOutput μ ε),
    Calls p cfg mode s (front ++ report :: rest) →
    (∀ (before after : List (Commands.Receipt μ ε)) (r : Commands.Receipt μ ε)
      (token : UserActivation) (op : Privileged),
      report.records = before ++ r :: after → r.request = .privileged token op →
    ∃ config : Runtime.Config μ lim, ∃ pre entry, Run p config mode p.init.1 p.init.2 entry.result entry.output
      (pre ++ [entry]) ∧ pre.map reported = front ∧ reported entry = report ∧
      entry.output.records = before ++ r :: after ∧
      r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
      p.init.2 ++ (pre ++ [entry]).flatMap (Entry.created mode p) =
        (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token op ::
          ((Commands.commanded after).map Commands.Receipt.command ++ entry.output.retryCommands) ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ∃ time, ValidatedMint p (pre ++ [entry]) token time ∧ time ≤ entry.result.host.clock.now ∧
        entry.result.host.clock.now ≤ time + lim.activationWindow) ∧
    (∀ (before after : List Event) (event : Event),
      report.events = before ++ event :: after → Activation.genuine event = true →
    ∃ config : Runtime.Config μ lim, ∃ pre : List (Entry σ μ ε ρ lim), ∃ entry raw token,
      Run p config mode p.init.1 p.init.2 entry.result entry.output (pre ++ [entry]) ∧
      pre.map reported = front ∧ reported entry = report ∧ entry.input = .native raw ∧
      entry.prior.host.route.activation.issued ≤ token.serial ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ValidatedMint p (pre ++ [entry]) token entry.prior.host.clock.now)

/-- SECONDARY SPEC
C-1. At any initialized single-window input opportunity, an ordinary Tab
press produces an accepted token. Changing just the repeat bit still delivers
the event but leaves the issuance count unchanged. -/
def single_key_witness : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (model : σ) (initial : List (Cmd μ ε)) (s : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (entries : List (Entry σ μ ε ρ lim)),
    Run p cfg mode model initial s out entries →
    Runtime.continuation (ρ := ρ) s out = none →
    let press : RawEvent := .key {physical := 1, logical := .tab, down := true}
    let held : RawEvent := .key {physical := 1, logical := .tab, down := true, «repeat» := true}
    let first := Runtime.stepWith mode p s (.native press) out.retryCommands
    let again := Runtime.stepWith mode p s (.native held) out.retryCommands
    let history := entries ++ [Entry.mk s (.native press) out.retryCommands first.1 first.2]
    Run p cfg mode model initial first.1 first.2 history ∧
    first.2.events = [⟨press,false⟩] ∧
    (∃ token, s.host.route.activation.issued ≤ token.serial ∧
      first.1.host.route.activation.accepts lim token = true ∧
      ValidatedMint p history token s.host.clock.now) ∧
    Run p cfg mode model initial again.1 again.2
      (entries ++ [Entry.mk s (.native held) out.retryCommands again.1 again.2]) ∧
    again.2.events = [⟨held,false⟩] ∧
    again.1.host.route.activation.issued = s.host.route.activation.issued

open Win.Loop Win.Loop.Transfer in
/-- PRIMARY SPEC
C-0, C-1. For any initialized Windows trace, each copy and dialog call,
even one that throws, has the checked payload and precise receipt position
from a decoded native gesture. The worker sample is within the inclusive
window and the binding receives the matching absolute deadline. Native
timing and physical completion remain external. -/
def win_transfer_history : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (settings : Win.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ) (initial : ω),
    let authorized := fun (s : Win.Loop.State σ μ ε ρ τ lim) (sample : Instant)
        (tail : Win.Loop.State σ μ ε ρ τ lim) (request : Privileged) (deadline : UInt64) =>
      ∃ snap : Win.Loop.Transfer.Snapshot σ μ ε ρ lim, ∃ receipt token clock time before after,
        Current p settings mode s (some snap) ∧
        Checked s sample snap.session.1 receipt tail token request clock deadline ∧
        receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
        snap.visible.records = before ++ receipt :: after ∧
        (before.filter fun x => serviced x.request) = snap.done ∧
        (after.filter fun x => serviced x.request) = tail.transfers ∧
        (∃ pre : List (Entry σ μ ε ρ lim), ∃ entry : Entry σ μ ε ρ lim,
          snap.entries = pre ++ [entry] ∧ entry.output = snap.last ∧
          snap.last.records = before ++ receipt :: after ∧
          (Runtime.History.issueLedger entry.prior entry.input).accepts lim token = true ∧
          p.init.2 ++ snap.entries.flatMap (Runtime.History.Entry.created mode p) =
            (pre.flatMap Runtime.History.Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
            Cmd.guarded token request ::
              ((Commands.commanded after).map Commands.Receipt.command ++ snap.last.retryCommands)) ∧
        Win.Backend.History.Gesture p (Win.Loop.Transfer.config settings snap.look) mode snap.epoch snap.geometry snap.ops
          snap.entries token time ∧
        ValidatedMint p snap.entries token time ∧
        time ≤ snap.session.1.runtime.host.clock.now ∧
        snap.session.1.runtime.host.clock.now ≤ time + lim.activationWindow ∧
        snap.epoch + time ≤ max s.time sample ∧ max s.time sample ≤ deadline.toNat ∧
        deadline.toNat = snap.epoch + (time + lim.activationWindow)
    ∀ (log : List (Option Attempt)) (result : Outcome ω σ μ ε ρ τ lim),
      Trace p settings mode driver initial log result →
      (∀ earlier later units deadline, log = earlier ++ some (.copy units deadline) :: later →
        ∃ s w sample u tail value, Steps p settings mode driver initial earlier s w ∧
          driver.now w = .ok sample u ∧ units = Win.Clipboard.bytes value ∧
          value.contains (Char.ofNat 0) = false ∧
          authorized s sample tail (.clipboardWrite value) deadline ∧
          (later = [] → Win.Loop.perform driver s w = result) ∧
          Win.Loop.perform driver s w =
            match driver.copy units deadline u with
            | .error err world => .error err world
            | .ok done world => .ok (.ok (.inr (if done then tail
                else tail.refuse (.unsupported "clipboard in use")))) world) ∧
      (∀ earlier later serial d deadline, log = earlier ++ some (.dialog serial d deadline) :: later →
        ∃ s w sample u tail n, Steps p settings mode driver initial earlier s w ∧
          driver.now w = .ok sample u ∧ d.title.utf8ByteSize ≤ 4096 ∧
          d.title.contains (Char.ofNat 0) = false ∧ d.validTypes = true ∧
          s.tells.isSome = true ∧ s.asked = none ∧ serial = Win.Loop.State.TransferTurn.nextSerial s ∧
          n.asked = some (serial,d) ∧ n.transfers = tail.transfers ∧ n.answers = s.answers ∧
          authorized s sample tail (.openDialog d) deadline ∧
          (later = [] → Win.Loop.perform driver s w = result) ∧
          Win.Loop.perform driver s w =
            match driver.dialog serial d deadline u with
            | .error err world => .error err world
            | .ok _ world => .ok (.ok (.inr n)) world)

open Mac.Loop Mac.Loop.Dispatch Mac.Loop.Observation in
/-- PRIMARY SPEC
C-0, C-1. Every macOS protected submission to the transfer binding has an
ordered checked command and a validated native gesture or admitted menu
choice in this history. The binding receives the exact opcode, serial, bytes,
budget and inclusive deadline, including on exceptions. The last sample is
the worker's. AppKit timing and completion remain external. -/
def mac_transfer_history : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (settings : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) (initial : ω),
    ∀ (log : List (Option Attempt)) (result : Outcome ω σ μ ε ρ τ lim)
      (earlier later : List (Option Attempt)) (packet : Mac.Transfer.Packet) (cap : UInt32),
      Trace p settings mode services driver initial log result →
      log = earlier ++ some ⟨.submit packet,cap⟩ :: later →
      packet.op ≠ .read →
      ∃ s w t u send k epoch pre item visible done r tail clock token op expires before after time,
        Steps p settings mode services driver initial earlier s w ∧ driver.ops.now w = .ok t u ∧
        driver.transfer = some send ∧ s.plan t = .ok (.transfer (.submit packet) cap k) ∧
        cap = (Mac.Service.TransferCall.submit packet).budget lim ∧
        Queue p settings.backend mode epoch services pre item visible done s ∧
        s.TransferTurn t item.result.1 r tail ∧ item.result.1.transferClock (s.time t) = .ok clock ∧
        Protected packet op ∧ packet.deadline = some expires ∧ clock.authorize r token op = .ok expires ∧
        visible.records = before ++ r :: after ∧ before.filter transferable = done ∧
        after.filter transferable = tail.transfers ∧
        Mac.Backend.Authorized p mode pre item before r after token op ∧
        r.request = .privileged token op ∧ r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
        p.init.2 ++ (pre ++ [item]).flatMap (fun x => x.entry.created mode p) =
          (pre.flatMap (fun x => x.entry.decided) ++ (Commands.commanded before).map Commands.Receipt.command) ++
          Cmd.guarded token op ::
            ((Commands.commanded after).map Commands.Receipt.command ++ item.result.1.deferred) ∧
        (∃ front source rest, pre ++ [item] = front ++ source :: rest ∧
          ((Mac.Backend.NativeGrant p source.entry token time ∧
            ∃ b call, source.source = some (b,call) ∧ call.enters b source.entry.prior source.entry.input) ∨
           (∃ b i, source.source = some (b,Mac.Backend.Call.step i) ∧
             Mac.Backend.MenuGrant b i source.entry token time))) ∧
        epoch + time ≤ s.time t ∧ s.time t ≤ expires.toNat ∧
        expires.toNat = epoch + (time + lim.activationWindow) ∧
        (later = [] → driver.perform s w = result) ∧
        (∀ bytes n, k bytes = .ok n →
          Queue p settings.backend mode epoch services pre item visible (done ++ [r]) n) ∧
        let finish := fun reply : EStateM.Result Error ω ByteArray =>
          match reply with
          | .error err v => EStateM.Result.error err v
          | .ok bytes v => EStateM.Result.ok (Sum.inr (α := Stats) <$> k bytes) v
        driver.perform s w = finish (send (.submit packet) cap u) ∧
        ∀ native : Native ω, driver.transfer = some (Mac.Service.transfer native) →
        match op with
        | .clipboardWrite text => driver.perform s w = finish (native 2 packet.serial expires text.toUTF8 cap u)
        | .openDialog d =>
          let code : UInt32 := match d.mode with
            | .openFile => 3
            | .saveFile => 4
            | .directory => 5
          driver.perform s w = finish (native code packet.serial expires (Mac.Transfer.panelText d).toUTF8 cap u)
        | _ => False

open Win.Loop.Transfer in
/-- SECONDARY SPEC
C-0, C-1. Windows instrumentation preserves the exact number of calls and
outcome in both directions. A final throwing attempt retains the actual
binding arguments, error and host state. -/
def win_transfer_execution : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (settings : Win.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ) (initial : ω),
    (∀ count (result : Outcome ω σ μ ε ρ τ lim),
      Executed p settings mode driver initial count result ↔
        ∃ log, Trace p settings mode driver initial log result ∧ log.length = count) ∧
    (∀ earlier attempt err v,
      Trace p settings mode driver initial (earlier ++ [some attempt]) (.error err v) →
      ∃ s w t u, Steps p settings mode driver initial earlier s w ∧ driver.now w = .ok t u ∧
        match attempt with
        | .copy units deadline => driver.copy units deadline u = .error err v
        | .dialog serial d deadline => driver.dialog serial d deadline u = .error err v)

open Mac.Loop Mac.Loop.Dispatch Mac.Loop.Observation in
/-- SECONDARY SPEC
C-0, C-1. macOS instrumentation preserves the exact number of calls and
outcome in both directions. A throwing binding still leaves the matching
attempt and returns its error and host state. -/
def mac_transfer_execution : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (settings : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) (initial : ω),
    (∀ count (result : Outcome ω σ μ ε ρ τ lim),
      Executed p settings mode services driver initial count result ↔
        ∃ log, Trace p settings mode services driver initial log result ∧ log.length = count) ∧
    (∀ earlier attempt err v,
      Trace p settings mode services driver initial (earlier ++ [some attempt]) (.error err v) →
      ∃ s w t u send k, Steps p settings mode services driver initial earlier s w ∧
        driver.ops.now w = .ok t u ∧ driver.transfer = some send ∧ Chosen s t attempt k ∧
        send attempt.request attempt.budget u = .error err v)

open Mac.Loop Mac.Loop.Dispatch Mac.Loop.Observation in
/-- SECONDARY SPEC
C-0, C-1. A macOS panel serial identifies one submission position. Every poll
and revocation refers to that pending opening with no intervening opening or
revocation. A delayed completion matches the serial and mode. Cancellation
clears the pending dialog and queued messages. -/
def mac_panel_history : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (settings : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) (initial : ω),
    (∀ log (result : Outcome ω σ μ ε ρ τ lim) earlier later packet cap dm,
      Trace p settings mode services driver initial log result →
      log = earlier ++ some ⟨.submit packet,cap⟩ :: later → packet.op = .panel dm →
      packet.serial.toNat = Pending.count earlier + 1 ∧
      ∀ front back other budget otherMode,
        log = front ++ some ⟨.submit other,budget⟩ :: back → other.op = .panel otherMode →
        packet.serial = other.serial → earlier = front ∧ packet = other ∧ cap = budget ∧ later = back) ∧
    (∀ log (result : Outcome ω σ μ ε ρ τ lim) earlier later req cap,
      Trace p settings mode services driver initial log result →
      log = earlier ++ some ⟨req,cap⟩ :: later →
      ((∃ serial, req = .pollPanel serial) ∨ ∃ packet, req = .revoke packet) →
      ∃ s w t u send k d front gap prior world packet budget,
        Steps p settings mode services driver initial earlier s w ∧
        driver.ops.now w = .ok t u ∧ driver.transfer = some send ∧ (later = [] → driver.perform s w = result) ∧
        s.plan t = .ok (.transfer req cap k) ∧ CheckedCall s req cap k ∧ s.dialogs.pending = some d ∧
        earlier = front ++ some ⟨.submit packet,budget⟩ :: gap ∧
        log = front ++ some ⟨.submit packet,budget⟩ :: (gap ++ some ⟨req,cap⟩ :: later) ∧
        Steps p settings mode services driver initial front prior world ∧
        packet.serial = s.dialogs.serial ∧ packet.op = .panel d.mode ∧
        Pending.Opened driver world prior (some ⟨.submit packet,budget⟩) d packet.serial ∧
        (∀ x ∈ gap, Pending.Quiet x) ∧
        (req = .pollPanel packet.serial ∨ req = .revoke (Mac.Transfer.revoke (.panel d.mode) packet.serial))) ∧
    (∀ earlier id cap n v,
      Trace p settings mode services driver initial
        (earlier ++ [some ⟨.pollPanel id,cap⟩]) (.ok (.ok (.inr n)) v) →
      ∃ s w d front gap prior world packet budget send u bytes, ∃ notify : Mac.Panels.Completion → μ,
        Steps p settings mode services driver initial earlier s w ∧
        earlier = front ++ some ⟨.submit packet,budget⟩ :: gap ∧
        Steps p settings mode services driver initial front prior world ∧
        Pending.Opened driver world prior (some ⟨.submit packet,budget⟩) d packet.serial ∧
        s.dialogs.pending = some d ∧ packet.serial = id ∧ packet.op = .panel d.mode ∧
        driver.transfer = some send ∧ send (.pollPanel id) cap u = .ok bytes v ∧
        ((n.dialogs = s.dialogs ∧ n.queued = s.queued) ∨
          ∃ answer reply, Mac.Transfer.decode lim bytes = .ok reply ∧ reply.op = .panel d.mode ∧
            reply.serial = id ∧ s.dialogs.receive bytes = .ok (n.dialogs,some answer) ∧
            n.queued = s.queued ++ [notify answer] ∧ n.dialogs.pending = none ∧ n.dialogs.serial = id)) ∧
    (∀ earlier request cap n v,
      Trace p settings mode services driver initial
        (earlier ++ [some ⟨.revoke request,cap⟩]) (.ok (.ok (.inr n)) v) →
      n.dialogs.pending = none ∧ n.dialogs.serial = request.serial ∧ n.queued = [])

open Mac.Loop Mac.Loop.Dispatch Mac.Loop.Observation in
/-- SECONDARY SPEC
C-0, C-1. Reads use a clipboard callback or field paste ticket and carry
no protected payload. Poll and revoke use the pending panel's serial.
All three send empty bytes and a zero deadline. No gesture check for a
read is claimed here. -/
def mac_transfer_controls : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (settings : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) (initial : ω)
    (log : List (Option Attempt)) (result : Outcome ω σ μ ε ρ τ lim) (native : Native ω),
    Trace p settings mode services driver initial log result →
    driver.transfer = some (Mac.Service.transfer native) →
    (∀ earlier later packet cap,
      log = earlier ++ some ⟨.submit packet,cap⟩ :: later → packet.op = .read →
      ∃ s w t u k b r tail,
        Steps p settings mode services driver initial earlier s w ∧ driver.ops.now w = .ok t u ∧
        s.plan t = .ok (.transfer (.submit packet) cap k) ∧ s.TransferTurn t b r tail ∧
        ((∃ reply, r.request = .clipboardRead reply) ∨ ∃ ticket, r.request = .fieldPaste ticket) ∧
        packet.deadline = none ∧ packet.bytes.extract 32 packet.bytes.size = .empty ∧
        driver.perform s w =
          match native 1 packet.serial 0 .empty cap u with
          | .error err v => .error err v
          | .ok bytes v => .ok (Sum.inr <$> k bytes) v) ∧
    (∀ earlier later req cap,
      log = earlier ++ some ⟨req,cap⟩ :: later →
      ((∃ serial, req = .pollPanel serial) ∨ ∃ packet, req = .revoke packet) →
      ∃ s w t u k code, Steps p settings mode services driver initial earlier s w ∧
        driver.ops.now w = .ok t u ∧ s.plan t = .ok (.transfer req cap k) ∧ CheckedCall s req cap k ∧
        s.dialogs.pending.isSome ∧
        ((req = .pollPanel s.dialogs.serial ∧ code = 6) ∨
          (∃ d, s.dialogs.pending = some d ∧
            req = .revoke (Mac.Transfer.revoke (.panel d.mode) s.dialogs.serial) ∧ code = 7 ∧ cap = 0 ∧
            ∀ bytes n, k bytes = .ok n → n.dialogs.pending = none ∧ n.queued = [])) ∧
        driver.perform s w =
          match native code s.dialogs.serial 0 .empty cap u with
          | .error err v => .error err v
          | .ok bytes v => .ok (Sum.inr <$> k bytes) v)

section MacMenu
open Mac.Backend
open Activation (Happening)

/-- PRIMARY SPEC
C-1. Every privileged receipt in a returned macOS report has a live issuance
in that very prefix, even when it has since expired. Replay of those actual
budgets distinguishes a validated input (including an ordinary key) from
a mouse or key choice in the system menu. The issuing backend call has
the same token and time. The shim's report of the cause remains trusted. -/
def mac_menu_activation_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (epoch : Instant) (services : Mac.Service.Config σ μ)
    (s : Mac.Backend.State σ μ ε ρ lim) (front back : List (Return μ ε ρ))
    (call : Option (Call μ ρ)) (visible : Backend.Output μ ε) (report : HostOutput μ ε)
    (before after : List (Commands.Receipt μ ε)) (receipt : Commands.Receipt μ ε)
    (token : UserActivation) (op : Privileged),
    Calls p cfg mode epoch services s (front ++ (call,visible) :: back) →
    report ∈ visible.outputs → report.records = before ++ receipt :: after →
    receipt.request = .privileged token op →
    ∃ pre item post, Mac.Backend.Path p cfg mode epoch services s (pre ++ item :: post) ∧
      pre.map Record.visible = front ∧ item.visible = (call,visible) ∧ post.map Record.visible = back ∧
      Mac.Backend.Path p cfg mode epoch services item.result.1 (pre ++ [item]) ∧
      Authorized p mode pre item before receipt after token op ∧
      receipt.command = Cmd.guarded token op ∧ receipt.command.check = .ok () ∧
      let records := pre ++ [item]
      let all := records.flatMap Record.changes
      let ledger := Activation.State.history lim all
      item.result.1.runtime.host.route.activation = ledger ∧
      receipt.command.execute lim ledger = .ok (.privileged token op) ∧
      (∀ t, Happening.clock t ∈ all → t ≤ ledger.now) ∧
      ∃ past action later, all = past ++ action :: later ∧
        let prior := Activation.State.history lim past
        ((∃ event, action = .input event ∧ Activation.genuine event = true ∧
            (prior.observe event).2 = some token) ∨
         (∃ why, action = .choice why ∧ (why = .mouse ∨ why = .key) ∧
            (prior.choose why).2 = some token)) ∧
        prior.now ≤ ledger.now ∧ ledger.now ≤ prior.now + lim.activationWindow ∧
        Issued p records token prior.now ∧
        ∃ earlier : List (Record σ μ ε ρ lim), ∃ source rest left right, records = earlier ++ source :: rest ∧
          source.changes = left ++ action :: right ∧
          past = earlier.flatMap Record.changes ++ left ∧ later = right ++ rest.flatMap Record.changes ∧
          (∀ event, action = .input event →
            ∃ raw, source.entry.input = .native raw ∧
              event ∈ (Validator.run lim source.entry.prior.host.route.stream [raw]).events) ∧
          (∀ why, action = .choice why →
            ∃ old input, source.source = some (old,Call.step input) ∧
              Happening.choice why ∈ admissionActions old input ∧
              ∃ b rev tag current msg handler, input = .display b ∧
                Mac.Service.decode lim b = .ok (.menu rev tag (cause := why)) ∧
                old.installed.resolve rev tag = some current ∧
                old.installed.target old.installed.revision current = some (msg,some handler))

/-- PRIMARY SPEC
C-1. For any successful macOS input step from startup, a menu grant requires
a decoded selection, enabled current handler and mouse or key cause. The
handler receives the live token without a retry. A refusal or an input
outside menu selection cannot mint at admission. Ordinary input validation
occurs separately in the following runtime budget. -/
def mac_menu_admission : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (epoch : Instant) (services : Mac.Service.Config σ μ)
    (s : Mac.Backend.State σ μ ε ρ lim) (log : List (Return μ ε ρ)) (input : HostInput μ ρ)
    (result : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε),
    Calls p cfg mode epoch services s log → Mac.Backend.step s input = .ok result →
    ∃ t e next report, Admitted s input t e ∧
      Runtime.stepWith mode p t.runtime e s.deferred = (next,report) ∧
      Committed p mode s.origin next report result ∧
      (t.refused ≠ [] ∨ selection s input = none →
        admissionActions s input = [] ∧
        t.runtime.host.route.activation = s.runtime.host.route.activation) ∧
      (∀ rev tag why, selection s input = some (rev,tag,why) →
        s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
          rev tag why = none →
        t = s.refusing [.notFound "row of a menu choice"] ∧ e = .pump ∧
        admissionActions s input = [] ∧
        t.runtime.host.route.activation = s.runtime.host.route.activation) ∧
      (∀ rev tag, selection s input = some (rev,tag,.other) →
        t.runtime.host.route.activation.issued = s.runtime.host.route.activation.issued) ∧
      (∀ why, Happening.choice why ∈ admissionActions s input ↔
        ∃ b rev item current msg handler, input = .display b ∧ Mac.Service.isAction b = false ∧
          s.services.menu.isSome = true ∧ Mac.Service.decode lim b = .ok (.menu rev item (cause := why)) ∧
          s.installed.resolve rev item = some current ∧
          s.installed.target s.installed.revision current = some (msg,some handler) ∧
          why.byUser = true) ∧
      ∀ cause, Happening.choice cause ∈ admissionActions s input →
        let a := s.runtime.host.route.activation.tick lim s.runtime.host.clock.now
        ∃ rev item current msg handler token,
          input = .display (Mac.Service.menuRecord rev item cause) ∧ rev ≠ 0 ∧ item ≠ 0 ∧
          Mac.Service.decode lim (Mac.Service.menuRecord rev item cause) = .ok (.menu rev item (cause := cause)) ∧
          s.services.menu.isSome = true ∧ s.installed.resolve rev item = some current ∧
          s.installed.target s.installed.revision current = some (msg,some handler) ∧
          (cause = .mouse ∨ cause = .key) ∧ (a.choose cause).2 = some token ∧
          token.serial = s.runtime.host.route.activation.issued ∧
          admissionActions s input = [.clock s.runtime.host.clock.now,.choice cause] ∧
          s.installed.late a rev item cause = some ((a.choose cause).1,handler token) ∧
          t.runtime.host.route.activation = (a.choose cause).1 ∧
          t.runtime.host.route.activation.Recorded token a.now ∧
          t.runtime.host.route.activation.accepts lim token = true ∧
          e = .pump ∧
          let offered := Host.enqueue {s.runtime.host with route.activation := (a.choose cause).1}
            [handler token]
          offered.retry = [] ∧ t = (s.refusing []).hosted offered.state

/-- PRIMARY SPEC
C-1, S-7. From an initialized drained macOS session, the handler and
message come from the current row. Older choices must match enabled rows
by group, key, title and hint. An evicted revision or missing target causes
an explicit refusal. An ordinary handler or other cause delivers the plain
message without issuing a token. Successful delivery needs no extra queue
capacity assumption. -/
def mac_menu_delivery_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (epoch : Instant) (services : Mac.Service.Config σ μ)
    (s : Mac.Backend.State σ μ ε ρ lim) (log : List (Return μ ε ρ)) (b : ByteArray)
    (rev : UInt64) (tag : UInt32) (why : Activation.Cause),
    Calls p cfg mode epoch services s log → s.drained = true → s.services.menu.isSome = true →
    Mac.Service.decode lim b = .ok (.menu rev tag (cause := why)) →
    let a := s.runtime.host.route.activation.tick lim s.runtime.host.clock.now
    let found := s.installed.late a rev tag why
    (rev = s.installed.revision → found = s.installed.choose a s.installed.revision tag why) ∧
    (∀ current msg handler, s.installed.resolve rev tag = some current →
      s.installed.target s.installed.revision current = some (msg,handler) →
      (handler = none ∨ why = .other → found = some (a,msg)) ∧
      ∀ f, handler = some f → why ≠ .other →
        ∃ token, (a.choose why).2 = some token ∧ found = some ((a.choose why).1,f token)) ∧
    (∀ ledger msg, found = some (ledger,msg) →
      let offered := Host.enqueue {s.runtime.host with route.activation := ledger} [msg]
      offered.retry = [] ∧ Mac.Backend.step s (.display b) = Mac.Backend.step (s.hosted offered.state) .pump ∧
      (∀ r, Mac.Backend.step s (.display b) = .ok r → r.1.refused = []) ∧
      (rev ≠ s.installed.revision →
        ∃ groups, s.installed.shown rev = some groups ∧ ∃ g ∈ groups, ∃ old ∈ g.items,
          old.tag = tag ∧ old.enabled = true ∧ ∃ now ∈ s.installed.groups, now.key = g.key ∧
            ∃ row ∈ now.items, row.enabled = true ∧ row.key = old.key ∧ row.title = old.title ∧
              row.hint = old.hint ∧ s.installed.choose a s.installed.revision row.tag why =
                some (ledger,msg))) ∧
    (∃ older : List UInt64, older.length ≤ 4 ∧
      (rev ≠ s.installed.revision → rev ∉ older → found = none)) ∧
    (s.installed.shown rev = none ∨ s.installed.resolve rev tag = none ∨
      (∃ current, s.installed.resolve rev tag = some current ∧
        s.installed.target s.installed.revision current = none) → found = none) ∧
    (found = none →
      Mac.Backend.step s (.display b) =
        (Mac.Backend.step s .pump).map (fun r => (r.1.refusing [.notFound "row of a menu choice"],r.2)) ∧
      ∀ r, Mac.Backend.step s (.display b) = .ok r → r.1.refused = [.notFound "row of a menu choice"])

end MacMenu

section WaylandHistory
open Wayland Wayland.Backend Wayland.Backend.History
open Wayland.Backend.History renaming Entry → WEntry
open Activation.Trace

/-- PRIMARY SPEC
C-0, C-1. Each privileged receipt at a Wayland backend call has an exact
command position, a checked operation, and a genuine validated event at an
actual report position in this connection. The command is authorized at
issue and still live at the backend sample. A qualifying event in a grouped
report also produces a usable token at its own serial. -/
def wayland_privileged_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (startTime : Instant) (calls : List (Call μ ρ))
    (s : Wayland.Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε),
    Execution p cfg mode startTime calls (.ok (s,out)) →
    ∀ report ∈ out.outputs,
    (∀ before after r token request, report.records = before ++ r :: after →
      r.request = .privileged token request →
      r.command = Cmd.guarded token request ∧ r.command.check = .ok () ∧
      ∃ epoch rt last entries time, ∃ earlier : List (WEntry σ μ ε ρ lim),
      ∃ x : WEntry σ μ ε ρ lim,
        Recorded p cfg mode startTime calls (s,out) epoch rt last entries ∧
        entries = earlier ++ [x] ∧ x.output = last ∧
        (replay lim (earlier.flatMap WEntry.actions ++ x.issue)).accepts lim token = true ∧
        rt.host.route.activation = replay lim (entries.flatMap WEntry.actions) ∧
        rt.host.route.activation.accepts lim token = true ∧
        Mint lim (entries.flatMap WEntry.actions) token time ∧
        time ≤ rt.host.clock.now ∧ rt.host.clock.now ≤ time + lim.activationWindow ∧
        p.init.2 ++ entries.flatMap (WEntry.created mode p) =
          (earlier.flatMap WEntry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
          Cmd.guarded token request ::
            ((Commands.commanded after).map Commands.Receipt.command ++ last.retryCommands) ∧
        ∃ ops pair next, ∃ pre : List (WEntry σ μ ε ρ lim), ∃ batch : WEntry σ μ ε ρ lim,
        ∃ post, ∃ left : List Event, ∃ event right,
          ops <+: calls ∧ Execution p cfg mode startTime ops (.ok pair) ∧
          entries = pre ++ batch :: post ∧
          Recorded p cfg mode startTime ops pair epoch next batch.output (pre ++ [batch]) ∧
          pair.2.outputs = #[passed batch.output] ∧
          Validator.Valid lim batch.prior.host.route.stream batch.output.events
            (batch.budget.incoming p batch.prior).state.route.stream ∧
          (passed batch.output).events = left ++ event :: right ∧ Activation.genuine event = true ∧
          let prior := replay lim (pre.flatMap WEntry.actions ++
            .clock batch.prior.host.clock.now :: left.map Activation.Trace.Action.input)
          (prior.observe event).2 = some token ∧ prior.now = time) ∧
    (∀ front back event, report.events = front ++ event :: back → Activation.genuine event = true →
      ∃ epoch rt last entries, ∃ earlier : List (WEntry σ μ ε ρ lim),
      ∃ x : WEntry σ μ ε ρ lim, ∃ token,
        Recorded p cfg mode startTime calls (s,out) epoch rt last entries ∧
        entries = earlier ++ [x] ∧ x.output = last ∧
        Gesture p entries token rt.host.clock.now ∧ rt.host.route.activation.accepts lim token = true ∧
        let start := x.prior.host.route.activation.tick lim x.prior.host.clock.now
        let prior := (front.map Activation.Trace.Action.input).foldl (advance lim) start
        (prior.observe event).2 = some token ∧ token.serial = prior.issued ∧
        x.prior.host.route.activation.issued ≤ token.serial ∧
        token.serial < rt.host.route.activation.issued)

/-- PRIMARY SPEC
C-0, C-1. Every Wayland selection request at a successful call has a
matching authorized approval in receipt order, including equal payloads.
The production service identifies each actual copy occurrence by its
receipt prefix, checks its source and serial, and records refusals even
when the enclosing backend call succeeds. -/
def wayland_offer_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (startTime : Instant) (calls : List (Call μ ρ))
    (s : Wayland.Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε),
    Execution p cfg mode startTime calls (.ok (s,out)) →
    ∀ op t next, Call.invoke s op = .ok (t,next) →
      let history := calls ++ [op]
      Execution p cfg mode startTime history (.ok (t,next)) ∧
      (∃ ys : List (DataDevice.Turn lim), Session.Course s.session.desk ys t.session.desk ∧
        (ys.filterMap Session.copied).Sublist (approvals t next) ∧
        ∀ (pre : List (DataDevice.Turn lim)) y post device source serial, ys = pre ++ y :: post →
          .setSelection device source serial ∈ y.requests →
          ∃ payload left right ledger report, ∃ before : List (Commands.Receipt μ ε), ∃ r after,
            y.cause = .copy payload serial ∧
            approvals t next = left ++ payload :: right ∧
            (pre.filterMap Session.copied).Sublist left ∧
            (post.filterMap Session.copied).Sublist right ∧
            t.ledger = some ledger ∧ next.outputs = #[report] ∧
            report.records = before ++ r :: after ∧
            before.filterMap (approved ledger) = left ∧ approved ledger r = some payload ∧
            after.filterMap (approved ledger) = right ∧
            Authorized p cfg mode startTime history t next r payload) ∧
      (∀ report ∈ next.outputs, ∀ before r after token text,
        report.records = before ++ r :: after → r.request = .privileged token (.clipboardWrite text) →
        ∃ staged rt host u, Served staged rt host u t next ∧
          staged.cfg = cfg ∧ host.records = before ++ r :: after ∧
          CopyDecision p cfg mode startTime history t next staged rt u before r) ∧
      ((next.outputs = #[] ∧ Survives s.session t.session) ∨
        ∃ staged rt host u, pendingReaders staged = op.kept s ∧
          Served staged rt host u t next ∧ Survives s.session u ∧
          ((Copied u t.session [] ∧ t.reader = none ∧ t.waiting = {} ∧
            (staged.cfg.clipboard = false ∨ stopped staged rt = true)) ∨
          (Available staged rt ∧
            ∃ xs, Session.Run u xs (service staged rt u host.records).session ∧
            xs.filterMap Session.Turn.copied = applied staged rt u [] host.records ∧
            ∀ left payload right, applied staged rt u [] host.records = left ++ payload :: right →
              ∃ pre receipt post v, host.records = pre ++ receipt :: post ∧
                applied staged rt u [] pre = left ∧ applied staged rt u (pre ++ [receipt]) post = right ∧
                Authorized p cfg mode startTime history t next receipt payload ∧
                let prior := service staged rt u pre
                prior.session.copy payload = .ok (.done v) ∧ SourceUpdate prior.session v payload ∧
                service staged rt u (pre ++ [receipt]) = {prior with session := v} ∧
                prior.sent (sampled rt) receipt = some payload)))

/-- PRIMARY SPEC
C-0, C-1. Every live Wayland source follows its last successful service
update, including replacement with the same serial or text. A deferred
send descriptor refers to an offer in a strict earlier call prefix.
The checked receipt, bytes, validator mint and inclusive deadline are
those of the offer. This gives the condition for a later recheck and
makes no claim about the time or success of a native pipe write. -/
def wayland_source_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (startTime : Instant) (calls : List (Call μ ρ))
    (s : Wayland.Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε),
    Execution p cfg mode startTime calls (.ok (s,out)) →
    (∀ source, s.session.clipboard.source = some source →
      Offered p cfg mode startTime source calls (s,out)) ∧
    ∀ payload, s.descriptor = some (.sink payload) →
      Sink p cfg mode startTime payload calls (s,out) ∧
      ∃ prior later state report source,
        calls = prior ++ later ∧ later ≠ [] ∧
        Execution p cfg mode startTime prior (.ok (state,report)) ∧
        state.session.clipboard.source = some source ∧ source.payload = payload ∧
        LastCopy p cfg mode startTime prior state report source ∧
        ∃ host before, ∃ r : Commands.Receipt μ ε, ∃ after token epoch rt last entries ledger time,
          report.outputs = #[host] ∧ host.records = before ++ r :: after ∧
          Recorded p cfg mode startTime prior (state,report) epoch rt last entries ∧
          r.request = .privileged token (.clipboardWrite payload.text) ∧
          r.command = Cmd.guarded token (.clipboardWrite payload.text) ∧ r.command.check = .ok () ∧
          state.ledger = some ledger ∧ Clipboard.write lim ledger token payload.text = .ok payload ∧
          Utf8.encode payload.text = payload.bytes ∧ ledger.accepts lim token = true ∧
          Gesture p entries token time ∧ Mint lim (entries.flatMap WEntry.actions) token time ∧
          time ≤ ledger.now ∧ ledger.now ≤ time + lim.activationWindow ∧
          ∀ sample, (ledger.tick lim (sample - epoch)).accepts lim token = true ↔
            sample ≤ epoch + (time + lim.activationWindow)

/-- PRIMARY SPEC
C-1. Completed, active and waiting Wayland readers come from actual
receipt occurrences, in order. A completed read goes only to its
originating field ticket or program callback. A pipe failure, oversized
payload or malformed UTF-8 retires that reader and reports the reason
without invoking the runtime. For a field the reported reason is always
the same (`Transfer.Reader.told`), because the real one can have the size
of the text. A late reply with no reader is inert.
A rejected call ends the trace without a successor. -/
def wayland_paste_history : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (startTime : Instant) (calls : List (Call μ ρ))
    (s : Wayland.Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε),
    Execution p cfg mode startTime calls (.ok (s,out)) →
    (∃ records closed, ReaderLog p cfg mode startTime calls (s,out) records closed ∧
      (s.reader = none → s.waiting.readers = []) ∧
      (closed ++ pendingReaders s).Sublist (records.filterMap (reading lim))) ∧
    ∀ result, match Wayland.Backend.pasted s result with
    | .error why => Execution p cfg mode startTime (calls ++ [.pasted result]) (.error why)
    | .ok (t,next) =>
      Execution p cfg mode startTime (calls ++ [.pasted result]) (.ok (t,next)) ∧
      ((s.reader = none ∧ t.reader = none ∧ t.waiting.readers = [] ∧
        next.outputs = #[] ∧ t.runtime = s.runtime ∧ t.refused = []) ∨
      ∃ reader rt earlier op later state report host before, ∃ r : Commands.Receipt μ ε, ∃ after,
        s.reader = some reader ∧ s.runtime = some rt ∧
        Tracked p cfg mode startTime reader calls (s,out) [] ∧
        calls = earlier ++ op :: later ∧
        Execution p cfg mode startTime (earlier ++ [op]) (.ok (state,report)) ∧
        report.outputs = #[host] ∧ host.records = before ++ r :: after ∧
        ((∃ ticket, r.request = .fieldPaste ticket ∧ reader = .field ticket ∧
            ∀ payload, reply (ρ := ρ) reader payload = .pasted ticket payload.text) ∨
         ∃ k, r.request = .clipboardRead k ∧ reader = .paste (fun payload => k payload.text) ∧
            ∀ payload, reply (ρ := ρ) reader payload = .retry [{message := k payload.text}]) ∧
        ((∃ why, BadReply lim result why ∧
          let c := service (released s) rt s.session.clear []
          t.reader = c.reader ∧ t.waiting = c.waiting ∧ t.refused = reader.told why :: c.refused ∧
          next.outputs = #[] ∧ t.runtime = s.runtime) ∨
        ∃ bytes payload u, result = .ok bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
          bytes.size ≤ lim.clipboard ∧ Utf8.validate bytes = true ∧ Utf8.encode payload.text = bytes ∧
          let pair := s.turn rt (reply reader payload)
          Served (released s) pair.1 pair.2 u t next ∧ next.outputs = #[passed pair.2]))

open Wayland.Loop

/-- PRIMARY SPEC
C-1, B-7. Discovery starts with no application output. Every admitted
Wayland loop prefix projects to the actual backend execution from time
zero, with the installed output, valid byte cursor and active readers.
Every next scheduled response either preserves the projection or fails
locally, at the backend, or during installation of its exact result. -/
def wayland_loop_history : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim),
    (∀ asks held, Loop.start p cfg mode asks held = .ok s →
      Execution p {cfg.backend with clipboard := true} mode 0 [] (.ok s.current) ∧
      s.program.runtime = none ∧ s.current.2.outputs = #[] ∧
      s.Prepared {} ∧ s.queued = 0 ∧ s.linked = false ∧ s.time = 0) ∧
    ∀ d, Loop.History p cfg mode s d →
      (∃ calls, Follow p cfg mode calls s d ∧ s.pending.Valid ∧
        Execution p {cfg.backend with clipboard := true} mode 0 calls (.ok s.current)) ∧
      ∀ sample a result desk, s.plan sample = .ok a → d.Gives a result desk →
        ∃ calls, Follow p cfg mode calls s d ∧ AlignedRead p cfg mode calls s d ∧
        match result with
        | .ok t => ∃ tag, Advance s tag t ∧ ReadDelta s tag a t ∧
            Follow p cfg mode (calls ++ tag.toList) t desk ∧
            AlignedRead p cfg mode (calls ++ tag.toList) t desk
        | .error why =>
          ResponseFault why ∨
          ∃ (u : Loop.State σ μ ε ρ τ δ lim) (op : Call μ ρ), u.current = s.current ∧
            u.readerView = s.readerView ∧ ReadSource s.transfers.reading op ∧ Callback u op (.error why) ∧
            ((op.invoke s.program = .error why ∧
              Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.error why)) ∨
            ∃ pair staged, op.invoke s.program = .ok pair ∧ u.Staged op pair staged ∧
              staged.install pair = .error why ∧
              Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.ok pair))

/-- PRIMARY SPEC
C-1, B-7. Each scheduled read names the open pipe after a positive
writer handoff. Its fresh key, attachment point and tracked FIFO head
lead to the exact issuing receipt, even with identical pending callbacks.
The interpreter calls the supplied operation with this key and a bounded
capacity. A terminal response schedules closure before the paste. -/
def wayland_loop_read : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    ∀ (m : Type → Type) [Monad m] (ops : Ops m μ ε ρ τ δ),
    ∃ k, perform ops s = (ops.now >>= k) ∧ ∀ sample e key cap resume,
      s.plan sample = .ok (.pipeRead e key cap resume) →
      k sample = (ops.pipeRead e key cap >>= fun x => ops.now >>= fun clock =>
        pure (resume x clock) >>= fun next => pure (Sum.inr <$> next)) ∧
      d.pipe = some (key,false) ∧ 0 < cap.toNat ∧ cap.toNat ≤ 65536 ∧
      (∃ calls reader data, Follow p cfg mode calls s d ∧ s.transfers.reading = .flowing key data ∧
        s.program.reader = some reader ∧ ReadPath p cfg mode key reader calls s d ∧
        PipeStart p cfg mode τ δ key reader calls ∧
        Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current [] ∧
        ∃ earlier op later, ∃ u v : Loop.State σ μ ε ρ τ δ lim, ∃ desk dest time a offset,
          calls = earlier ++ [op] ++ later ∧ (∀ result, Call.pasted result ∉ later) ∧
          Follow p cfg mode earlier u desk ∧ u.plan time = .ok a ∧ desk.Gives a (.ok v) dest ∧
          ReadDelta u (some op) a v ∧ op.priorReader u.program = none ∧
          v.program.session.receives = [offset] ∧ (offset,key) ∈ v.pending.marks ∧
          key.toNat = u.transfers.lastPipe.toNat + 1 ∧ v.transfers.reading = .asked key ∧
          v.program.reader = some reader ∧
          Tracked p {cfg.backend with clipboard := true} mode 0 reader (earlier ++ [op]) v.current [] ∧
          ∃ before issue rest state report host pre r post,
            earlier ++ [op] = before ++ issue :: rest ∧
            Execution p {cfg.backend with clipboard := true} mode 0 (before ++ [issue]) (.ok (state,report)) ∧
            report.outputs = #[host] ∧ host.records = pre ++ r :: post ∧
            ((∃ ticket, r.request = .fieldPaste ticket ∧ reader = .field ticket) ∨
              ∃ reply, r.request = .clipboardRead reply ∧ reader = .paste (fun payload => reply payload.text))) ∧
      ∀ answer clock, ∃ data t, s.transfers.reading = .flowing key data ∧
        resume answer clock = .ok t ∧ Loop.History p cfg mode t d ∧
        t.pending = s.pending ∧ t.transfers.writes = s.transfers.writes ∧
        match data.step t.time (Transfers.event answer) with
        | .more next => t.transfers.reading = .flowing key next ∧ t.transfers.closing = s.transfers.closing
        | .done text => t.transfers.reading = .ended (.ok text) ∧
            t.transfers.closing = s.transfers.closing ++ [.pipe key]
        | .refused why => t.transfers.reading = .ended (.error why) ∧
            t.transfers.closing = s.transfers.closing ++ [.pipe key]

/-- PRIMARY SPEC
C-1, B-7. The exact ended read at the front of the loop has an active
reader with an earlier writer handoff. A valid reply reaches this
reader through the ordinary runtime. Rejection retains the runtime
and reports the reason, for a field always the same one (`Transfer.Reader.told`),
because the real one can have the size of the text. Failure during installation preserves the
backend result without supplying a new loop state. -/
def wayland_loop_paste : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    ∀ sample result, s.PasteReady sample result →
    ∃ calls reader, Follow p cfg mode calls s d ∧ s.transfers.reading = .ended result ∧
      s.program.reader = some reader ∧ ReadPath p cfg mode s.transfers.lastPipe reader calls s d ∧
      PipeStart p cfg mode τ δ s.transfers.lastPipe reader calls ∧
      Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current [] ∧
      s.plan sample = .ok (.advance ((s.sampled sample).paste result)) ∧
      match (s.sampled sample).paste result with
      | .ok t =>
        ReadDelta s (some (.pasted result)) (.advance (.ok t)) t ∧
        Wayland.Backend.pasted s.program result = .ok t.current ∧
        t.transfers.writes = s.transfers.writes ∧
        Follow p cfg mode (calls ++ [.pasted result]) t d ∧
        ∃ rt, s.program.runtime = some rt ∧
          ((∃ why, Wayland.Backend.History.BadReply lim result why ∧
            let c := Wayland.Backend.History.service (Wayland.Backend.History.released s.program) rt s.program.session.clear []
            t.program.reader = c.reader ∧ t.program.waiting = c.waiting ∧
            t.program.refused = reader.told why :: c.refused ∧ t.current.2.outputs = #[] ∧
            t.program.runtime = s.program.runtime) ∨
          ∃ bytes payload u, result = .ok bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
            bytes.size ≤ lim.clipboard ∧ Utf8.validate bytes = true ∧ Utf8.encode payload.text = bytes ∧
            let pair := s.program.turn rt (Wayland.Backend.reply reader payload)
            Wayland.Backend.History.Served (Wayland.Backend.History.released s.program) pair.1 pair.2 u t.program t.current.2)
      | .error why =>
        (Wayland.Backend.pasted s.program result = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [.pasted result]) (.error why)) ∨
        ∃ pair staged, Wayland.Backend.pasted s.program result = .ok pair ∧
          (s.sampled sample).Staged (.pasted result) pair staged ∧ staged.install pair = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [.pasted result]) (.ok pair)

/-- PRIMARY SPEC
C-0, C-1, B-7. Every scheduled Wayland write uses the original checked
command, gesture, payload and sink key. Every offset-zero attempt,
including a retry, uses a fresh sample with the inclusive deadline.
Later offsets require an earlier successful start on that transfer.
The interpreter passes precisely this slice to the supplied operation.
The native call can run later. Neither its timing nor the receiving
process's behavior follows from the scheduler equation. -/
def wayland_loop_write : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    ∀ (m : Type → Type) [Monad m] (ops : Ops m μ ε ρ τ δ),
    ∃ k, perform ops s = (ops.now >>= k) ∧ ∀ sample e key data off len resume,
      s.plan sample = .ok (.sinkWrite e key data off len resume) →
      k sample = (ops.sinkWrite e key data off len >>= fun x => ops.now >>= fun clock =>
        pure (resume x clock) >>= fun next => pure (Sum.inr <$> next)) ∧
      key ∈ d.sinks.map (·.1) ∧
      ∃ calls o g acc issued state out host pre, ∃ r : Commands.Receipt μ ε, ∃ post epoch rt last entries ledger time,
        Follow p cfg mode calls s d ∧ WritePath p cfg mode key g calls s d o acc ∧
        s.transfers.writes.find key = some o ∧ o.grant = some g ∧
        data = o.payload.bytes ∧ Utf8.encode o.payload.text = data ∧
        off.toNat = o.offset ∧ len.toNat = min 65536 o.remaining ∧
        0 < len.toNat ∧ off.toNat + len.toNat ≤ data.size ∧
        acc = data.extract 0 off.toNat ∧ acc.size = off.toNat ∧
        acc ++ data.extract off.toNat (off.toNat + len.toNat) =
          o.payload.bytes.extract 0 (o.offset + len.toNat) ∧
        issued <+: calls ∧ issued.length < calls.length ∧
        Execution p {cfg.backend with clipboard := true} mode 0 issued (.ok (state,out)) ∧
        out.outputs = #[host] ∧ host.records = pre ++ r :: post ∧
        Authorized p {cfg.backend with clipboard := true} mode 0 issued state out r o.payload ∧
        r.request = .privileged g.token (.clipboardWrite o.payload.text) ∧
        r.command = Cmd.guarded g.token (.clipboardWrite o.payload.text) ∧ r.command.check = .ok () ∧
        Recorded p {cfg.backend with clipboard := true} mode 0 issued (state,out) epoch rt last entries ∧
        Gesture p entries g.token time ∧ Mint lim (entries.flatMap WEntry.actions) g.token time ∧
        state.ledger = some ledger ∧
        state.sinkGrant = some g ∧ g.deadline = epoch + (time + lim.activationWindow) ∧
        (∀ now, (ledger.tick lim (now - epoch)).accepts lim g.token = true ↔ now ≤ g.deadline) ∧
        ((off.toNat = 0 ∧ max s.time sample ≤ g.deadline ∧
          (ledger.tick lim (max s.time sample - epoch)).accepts lim g.token = true) ∨
         (0 < off.toNat ∧ StartedWrite p cfg mode τ δ calls key g o))

/-- PRIMARY SPEC
C-1, B-7. Each reported write count either advances the same payload
within its offered range or ends the transfer and schedules disposal.
Zero progress on a live transfer preserves the cursor. A successful
completion reconstructs all bytes.
A timeout takes precedence over a count returned after expiry. -/
def wayland_loop_progress : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    ∀ sample e key data off len resume, s.plan sample = .ok (.sinkWrite e key data off len resume) →
    ∀ answer clock,
    ∃ calls o g acc t,
      WritePath p cfg mode key g calls s d o acc ∧
      GrantOrigin p {cfg.backend with clipboard := true} mode 0 calls o.payload g ∧
      data = o.payload.bytes ∧ off.toNat = o.offset ∧
      (off.toNat = 0 → max s.time sample ≤ g.deadline) ∧
      resume answer clock = .ok t ∧ Follow p cfg mode calls t d ∧
      s.transfers.writes.find key = some o ∧ o.grant = some g ∧
      sample ≤ t.time ∧ clock ≤ t.time ∧ t.pending = s.pending ∧
      t.transfers.reading = s.transfers.reading ∧
      (∀ other, other ≠ key → t.transfers.writes.find other = s.transfers.writes.find other) ∧
      (o.latest ≤ t.time → t.transfers.writes.find key = none ∧
        t.transfers.closing = s.transfers.closing ++ [.sink key] ∧
        t.calm = s.calm.counted t.time [Transfer.late]) ∧
      ((∃ next : Transfer.Outgoing lim, ∃ count, answer = .ok count ∧ count.toNat ≤ len.toNat ∧
        next.offset = o.offset + count.toNat ∧ next.payload = o.payload ∧ next.grant = some g ∧
        (count = 0 → next = o) ∧
        WritePath p cfg mode key g calls t d next
          (acc ++ data.extract off.toNat (off.toNat + count.toNat))) ∨
        (t.transfers.writes.find key = none ∧
          t.transfers.closing = s.transfers.closing ++ [.sink key] ∧
          ((∃ count, answer = .ok count ∧ count.toNat ≤ len.toNat ∧
            o.offset + count.toNat = data.size ∧
            acc ++ data.extract off.toNat (off.toNat + count.toNat) = o.payload.bytes) ∨
            ∃ why, t.calm = s.calm.counted t.time [why] ∧
              (o.latest ≤ t.time → why = Transfer.late))))

/-- PRIMARY SPEC
B-7, C-1. At any initialized prefix, including an interrupted operation,
logical cleanup accounts for all modeled descriptors exactly once.
Expiration queues the late keys and disposal consumes the front one.
The interpreter samples the clock before dispatch. With outstanding
descriptor history the saved cleanup action installs endpoint close as
its finalizer. These equations do not assume that a native driver or
the operating system actually completes the effects. -/
def wayland_loop_cleanup : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    (∀ now action, s.plan now = .ok action → d.Allows action) ∧
    d.queue.length = s.queued ∧ d.made.Nodup ∧ d.handed.Nodup ∧
    (∀ fd ∈ d.handed, fd ∈ d.made ∧ ∀ n, fd ≠ .received n) ∧
    d.finish.held = [] ∧ d.finish.closed.Perm d.made ∧ d.finish.closed.Nodup ∧
    (∀ (m : Type → Type) [Monad m] [MonadFinally m] (ops : Ops m μ ε ρ τ δ),
      (∃ k, perform ops s = (ops.now >>= k) ∧ ∀ now, Dispatches ops (s.plan now) (k now)) ∧
      cleanup ops s.calm = cleanup ops s ∧
      (d.made ≠ [] → ∃ endpoint jobs, s.CleanupArgs ops endpoint jobs ∧
        cleanup ops s.calm = (do try jobs finally ops.close endpoint))) ∧
    (∀ sample, s.ExpirationReady sample →
      ∃ calls t, Follow p cfg mode calls s d ∧ s.plan sample = .ok (.advance (.ok t)) ∧
        Follow p cfg mode calls t d ∧ t.pending = s.pending ∧ t.time = max s.time sample ∧
        t.transfers = (s.transfers.expire t.time).1 ∧
        (∀ first, t.transfers.latest = some first → t.time < first) ∧
        (∀ key data, s.transfers.reading = .flowing key data → data.expired t.time →
          t.transfers.reading = .ended (.error Transfer.late)) ∧
        let pipes := match s.transfers.reading with
          | .flowing key data => if data.expired t.time then [Place.pipe key] else []
          | _ => []
        let sinks := (s.transfers.writes.entries.filter (·.2.expired t.time)).map (·.1)
        t.transfers.writes.entries = s.transfers.writes.entries.filter (!·.2.expired t.time) ∧
        t.transfers.closing = pipes ++ sinks.map Place.sink ∧
        t.transfers.slots = s.transfers.slots.filter (!sinks.contains ·.1)) ∧
    ∀ sample place rest, s.Connected sample → s.transfers.closing = place :: rest →
    ∃ calls e t, Follow p cfg mode calls s d ∧ s.plan sample = .ok (.close e place (.ok t)) ∧
      d.Has place ∧ t.transfers = {s.transfers with closing := rest} ∧
      Follow p cfg mode calls t (d.close place) ∧ t.pending = s.pending ∧
      (d.close place).finish.held = [] ∧
      (d.close place).finish.closed.Perm (d.close place).made ∧
      (d.close place).finish.closed.Nodup

/-! ### The Wayland selection request at its first byte -/

/-- PRIMARY SPEC
C-0, C-1, B-7. A program changes the clipboard on Wayland with the request `set_selection`. Whenever the
loop sends bytes that contain the first byte of such a request, the time that it has sampled for this
very attempt is not after the deadline of the key press or click that allowed the copy. The approval is that
of the copy that made the request, with its command, text, source, device and serial, and not that of a later
copy. The system call gets exactly these bytes. If it takes none, nothing has changed, and the next attempt is
checked in the same way. If the first byte of the request has been taken, there was such a checked send
earlier in the run while the same output was being sent. Only then does the rest of the request go out
without a check, so that the compositor never gets half a request. -/
def wayland_selection_write : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    ∃ calls, Follow p cfg mode calls s d ∧
    (∀ sample e seg resume, s.plan sample = .ok (.send e seg resume) →
      s.pending.Range seg ∧
      (∀ (m : Type → Type) [Monad m] (ops : Ops m μ ε ρ τ δ),
        ∃ k, perform ops s = (ops.now >>= k) ∧ k sample =
          (ops.send e seg.bytes seg.offset seg.length seg.key >>= fun n => ops.now >>= fun clock =>
            pure (resume n clock) >>= fun next => pure (Sum.inr <$> next))) ∧
      (∀ c, s.Opens seg c → ∃ token epoch time,
        s.program.claimGrant c = some ⟨token,epoch + (time + lim.activationWindow)⟩ ∧
        max s.time sample ≤ epoch + (time + lim.activationWindow) ∧
        ClaimOrigin p {cfg.backend with clipboard := true} mode 0 calls s.program s.current.2 c) ∧
      ∀ n clock t, resume n clock = .ok t →
        t.current = s.current ∧ s.pending.Accepted t.pending seg n ∧ (n = 0 → t.pending = s.pending)) ∧
    ∀ c ∈ s.program.claims, s.pending.omitted = none → c.frame.start < s.pending.cursor →
      StartedRequest p cfg mode calls s c

/-- PRIMARY SPEC
C-1, B-7. The output of a turn holds at most one selection request with a claim, and the claim names its
bytes exactly, whatever the turn did after the copy: more commands, a new image, the shape of the pointer or
the end of the session. The bytes that the loop sends are this output. If a range is missing, it is the whole
frame of the claim. The remaining bytes are the frames of all other requests, in the same order, so the
compositor still finds the start of every frame. A stream of requests that a compositor accepts is still
accepted without its selection requests: a selection request makes no object and ends none, so every number
stays valid. -/
def wayland_selection_bytes : Prop :=
  (∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    s.program.claims.length ≤ 1 ∧
    (∀ c ∈ s.program.claims, DataDevice.Separable lim c.frame s.current.2.display) ∧
    match s.pending.omitted with
    | none => s.pending.data = s.current.2.display
    | some (first,after) => ∃ c ∈ s.program.claims, first = c.frame.start ∧ after = c.frame.stop ∧
        s.pending.data = DataDevice.without first after s.current.2.display) ∧
  ∀ (live : UInt32 → Prop) (requests : List DataDevice.Request), DataDevice.Accepts live requests →
    DataDevice.Accepts live (requests.filter DataDevice.Request.other)

/-- PRIMARY SPEC
C-0, C-1, B-7. If the approval of a copy is missing or has ended when the first byte of its selection
request would go out, the loop offers no byte of the request. It leaves the whole frame out, counts one
refused command with the reason, and goes on with all other bytes and descriptors. The only alternative is
that a descriptor were attached to a byte inside the frame: then the run ends with an error, and still
nothing was offered. When the rest has been sent and the work of that turn is done, the backend is told
before new input, tasks or timers reach the program. It ends the source as if the compositor had cancelled it: the source is destroyed with a request of
its own, its number is retired, no other clipboard object changes, and the next copy makes a new source even
with the same serial. -/
def wayland_selection_denied : Prop :=
  (∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Loop.State σ μ ε ρ τ δ lim) (d : Desk),
    Loop.History p cfg mode s d →
    (∀ sample seg c, s.SendReady sample seg → s.Opens seg c → ¬ s.Approves c (max s.time sample) →
      ∃ calls next, Follow p cfg mode calls s d ∧ s.plan sample = .ok (.advance next) ∧
      ((∃ t, next = .ok t ∧ s.Denied c t ∧ Follow p cfg mode calls t d ∧ t.pending.Valid ∧
          t.pending.omitted = some (c.frame.start,c.frame.stop) ∧ t.pending.cursor = s.pending.cursor ∧
          t.pending.data = DataDevice.without c.frame.start c.frame.stop s.current.2.display ∧
          t.pending.marks.map (·.2) = s.pending.marks.map (·.2)) ∨
        next = .error (.protocol "Wayland transport" "misplaced selection request") ∧
          ∃ m ∈ s.pending.marks, c.frame.start ≤ m.1 ∧ m.1 < c.frame.stop)) ∧
    ∀ sample c, s.ReleaseReady sample c →
      s.plan sample = .ok (.advance ((s.sampled sample).release c)) ∧
      ∀ t, (s.sampled sample).release c = .ok t →
        Wayland.Backend.denied s.program c.frame.source = .ok t.current) ∧
  ∀ {lim : Limits} (s t : Session lim) (title app : String) (x : DataDevice.Source lim),
    s.clipboard.source = some x → (s.client.registry.resolve x.handle).isSome →
    s.clipboard.manager.isSome → 2 < x.handle.id →
    s.receive title app ⟨x.handle.id,2,{}⟩ = .ok t →
    t.clipboard = {s.clipboard with source := none} ∧
      s.client.registry.retire x.handle = .ok t.client.registry ∧
      (∃ frame, DataDevice.Request.Written lim t.client.registry.endian [.destroySource x.handle] frame ∧
        t.display = frame.foldl (· ++ ·) s.display) ∧
      ∀ serial, t.clipboard.holder t.client.registry serial = none

/-- PRIMARY SPEC
C-1, B-7. The check costs ordinary output nothing. When the loop is about to send, and the segment contains
no first byte of a claimed selection request or the approval still holds, it offers exactly the segment that
the batch gives, with the same bytes, range and descriptor. Without a claim that is always so. -/
def wayland_selection_permitted : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (s : Loop.State σ μ ε ρ τ δ lim) (sample : Instant)
    (seg : Segment), s.SendReady sample seg →
    ((∀ c, s.Opens seg c → s.Approves c (max s.time sample)) →
      ∃ e resume, s.plan sample = .ok (.send e seg resume)) ∧
    (s.program.claims = [] → ∃ e resume, s.plan sample = .ok (.send e seg resume))

/-- PRIMARY SPEC
C-0, B-7. On Wayland no `set_selection` leaves the backend without its mark. After any calls from the real
start, the next call makes exactly as many of these requests as its output has claims, in whatever way it
ends. So a turn whose output has no claim asks for no selection, and with one claim there is no second,
unmarked request. A second copy with the serial of the living source changes only its text. The first
output, before any call, makes none either.

The requests are the typed ones of the clipboard objects, which are the only code that makes a
`set_selection`. That the packets of the other objects (windows, images, input, pointer shapes) go to objects
of their own is a property of the object table and is not stated here. -/
def wayland_claims_marked : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Backend.Config μ lim)
    (mode : Runtime.Mode μ) (startTime : Instant) (calls : List (Call μ ρ))
    (s : Wayland.Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε),
    Execution p cfg mode startTime calls (.ok (s,out)) →
    (calls = [] → s.claims = [] ∧ ∃ first, Session.start lim cfg.endian cfg.width cfg.height = .ok first ∧
      ∃ ys : List (DataDevice.Turn lim), Session.Course first.desk ys s.session.desk ∧
        Session.selections ys = 0) ∧
    ∀ op t next, Call.invoke s op = .ok (t,next) →
      ∃ ys : List (DataDevice.Turn lim), Session.Course s.session.desk ys t.session.desk ∧
        Session.selections ys = t.claims.length

end WaylandHistory

section X11ClaimHistory

open Driver Driver.XHost Driver.Posix

/-- PRIMARY SPEC
C-0, C-1. On every X11 connection from its real start, with or without an input method, a desktop
service or a restricted profile, and after any number of returning turns of the host: a batch that
sets the owner of the clipboard ends with that one request.

* Before the request the writer without a check gets a copy of bytes that end where the request
  begins, or earlier. So it cannot send a byte of the request, whatever it does and reports.
* A write that reports a count either stops before the request or comes from the guarded writer.
* At the first byte every report, also one of zero bytes, has its own sample of the clock. At this
  sample the window that asked is live, a validated gesture of the same window is within its
  deadline, and the request is for the text of the command that the application issued. No sample
  after the deadline is permitted.
* When bytes of the request are already sent, an earlier turn of the same batch had such an approved
  report of more than zero bytes at the first byte. The batch is unchanged since then.
* While the command waits, nothing but the window, its token and the deadline decides, so a request
  in time is permitted.

It does not say when the bytes reach the server, or what the server does with them. -/
def x11_claim_write_history : Prop :=
  ∀ {β σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ .default) name data now profile ime s out
      (requested available paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop
      (current : Batch β σ μ ε ρ),
    X11.Multi.Opened p cfg name data mode now profile ime s out →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share (if profile.isSome then false
      else requested && available)).pace paced).latch latched,out⟩
    Batch.Reached stop initial current →
    ∀ f, current.out.claim = some f →
      let Report := WriteReport (current.packet f) (current.loop.off-f.offset)
        (current.display.permitClaim f)
      f.offset < current.out.display.size ∧
      (∃ caps window selection time,
        (X11.Wire.WindowRequest.setSelectionOwner window selection time).encode .default caps =
          .ok (current.packet f)) ∧
      (current.loop.off < f.offset → ∀ {m : Type → Type} [Monad m] {φ τ : Type},
        ∃ stop, current.loop.off < stop ∧ stop ≤ f.offset ∧
        ∀ (ops : Ops m φ μ ε ρ τ) (socket : φ) (memory : List (UInt32 × Memory m φ)),
          displayCall ops socket memory current.out current.loop.off =
            offered ops socket memory (current.out.display.extract current.loop.off stop) 0
              (current.out.piece current.loop.off).2) ∧
      (∀ n, current.loop.off < current.out.display.size → current.Wrote n →
        current.loop.off < f.offset ∧ current.loop.off + n ≤ f.offset ∨
        f.offset ≤ current.loop.off ∧ ∃ r : Report, r.count = n) ∧
      (current.loop.off = f.offset → ∀ r : Report, ∃ sample, r.sample = some sample ∧
        current.display.permitClaim f sample = true ∧
        Batch.Approved profile p mode initial current f sample) ∧
      (f.offset < current.loop.off → ∃ start, Batch.Begins stop initial current start f ∧
        ∃ sample count, 0 < count ∧ f.offset + count ≤ current.loop.off ∧
          start.display.permitClaim f sample = true ∧
          Batch.Approved profile p mode initial start f sample) ∧
      ∀ sample, current.display.permitClaim f sample = true ↔ current.display.awaiting = true ∧
        ∃ rt o r token text w, current.display.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
          r.request = .privileged token (.clipboardWrite text) ∧ rt.state.roster.live o = true ∧
          rt.state.windows[o]? = some w ∧
          (w.host.route.activation.tick .default
            (max current.display.now sample - current.display.epoch)).accepts .default token = true

/-- PRIMARY SPEC
C-0. A claim that is denied at its first byte never reaches the server, and the stream stays in step.
The number of the request was given out before, so the host sends a request in its place: a batch
with a withdrawn claim comes from a denied sample at the first byte of that claim. It has the same
size and the same bytes before the claim. In the place of the claim is NoOperation with the same
length field. The server takes one number for it and never answers.

The next input tells the backend, unless the connection is lost, which ends everything. If the
command still waits, its result is then a refusal, and the old owner of the selection stays. -/
def x11_claim_refusal_history : Prop :=
  ∀ {β σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ .default) name data now profile ime s out
      (requested available paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop
      (current : Batch β σ μ ε ρ),
    X11.Multi.Opened p cfg name data mode now profile ime s out →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share (if profile.isSome then false
      else requested && available)).pace paced).latch latched,out⟩
    Batch.Reached stop initial current →
    ∀ serial, current.out.withdrawn = some serial →
      (∃ start f sample, Batch.Reached stop initial start ∧ start.out.claim = some f ∧
        f.serial = serial ∧ start.loop.off = f.offset ∧
        start.display.permitClaim f sample = false ∧ current.display = start.display ∧
        current.out = start.out.withdraw f ∧ current.out.claim = none ∧
        current.out.display.size = start.out.display.size ∧
        current.out.display.extract 0 f.offset = start.out.display.extract 0 f.offset ∧
        ∃ l caps, X11.Wire.Request.readHeader (start.packet f) = .ok ⟨22,0,l⟩ ∧
          X11.Wire.Request.readHeader (current.packet f) = .ok ⟨127,0,l⟩ ∧ l.Fits caps ∧
          start.out.display.size = f.offset + 4*l.units) ∧
      (∀ (ready : Loop.State β σ μ ε ρ) clock, (ready.next current.display current.out clock).2 =
        if ready.lost then .disconnected else .withdrawn serial) ∧
      (current.display.awaiting = true → ∀ a, X11.Multi.Admitted current.display (.withdrawn serial) a →
        ∃ wire next rt o r token text, current.display.session = some wire ∧ a.session = some next ∧
          a.runtime = some rt ∧ current.display.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
          r.request = .privileged token (.clipboardWrite text) ∧ next.selections.occupant? = none ∧
          next.selections.completion =
            some ⟨o,current.display.selectionTag,.clipboard,.error Cmd.denied⟩ ∧
          ∀ ch, next.selections.owner? ch = wire.selections.owner? ch)

/-- PRIMARY SPEC
C-0, C-1. From its submission to its result, a clipboard command keeps its slot. While the command
waits for a timestamp of the server, for its turn to be sent or for the answer, the window, the
number and the text on the wire are those of the receipt in the slot. The receipt comes from a
command that the application issued in this history, under the token that is checked again at the
first byte. So a later command cannot borrow the frame of an earlier one, or the reverse.

When a written command leaves the slot, it does so with exactly one result, the slot is empty before
the next command enters it, and the next command gets a new number. -/
def x11_claim_slot_history : Prop :=
  (∀ {β σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ .default) name data now profile ime s out
      (requested available paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop
      (current : Batch β σ μ ε ρ),
    X11.Multi.Opened p cfg name data mode now profile ime s out →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share (if profile.isSome then false
      else requested && available)).pace paced).latch latched,out⟩
    Batch.Reached stop initial current → current.display.awaiting = true →
    ∀ wire x, current.display.session = some wire → wire.selections.occupant? = some x →
      ∃ seen xs entries settings rt o r,
        X11.Multi.Iteration.Path profile p mode initial.display seen xs current.display
          (some settings) entries ∧
        History.Run profile p settings mode true rt entries ∧ current.display.runtime = some rt ∧
        rt.clipboard = some (o,r) ∧
        X11.Multi.ClaimSlot.Names o r current.display.selectionTag x ∧
        ∀ payload, x.2.2.2 = some payload → ∃ token text, payload.bytes = Utf8.encode text ∧
          X11.Multi.SlotTransfer.WriteOrigin profile p settings mode entries o r token text) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ lim) name data now profile ime s out
      (requested available paced latched : Bool) seen edges final,
    X11.Multi.Opened p cfg name data mode now profile ime s out →
    let initial := ((s.share (if profile.isSome then false else requested && available)).pace
      paced).latch latched
    X11.Multi.Installation.Execution initial seen edges final →
    ∀ edge ∈ edges, edge.1.1.handlingSlot → ¬ X11.Multi.Submission edge →
      ∀ owner receipt token op,
      edge.1.1.runtime.bind (·.clipboard) = some (owner,receipt) →
      receipt.request = .privileged token op →
      ∃ m session answer failure rt raw,
        edge.1.1.runtime = some m ∧
        History.proceed profile p {m with clipboard := none} mode = (rt,raw) ∧
        X11.Multi.Installation.Committed (X11.Multi.SlotTransfer.released edge.1.1 session) rt
          (X11.Multi.SlotTransfer.augmented owner receipt failure raw) edge.2.value.1 ∧
        edge.2.value.1.selectionTag = edge.1.1.selectionTag + 1 ∧
        edge.2.value.1.awaiting = false ∧
        ((edge.1.1.awaiting = false ∧ failure.isSome = true ∧ ∃ e, answer = .error e) ∨
         (edge.1.1.awaiting = true ∧ ∃ wire c, edge.1.1.session = some wire ∧
          wire.selections.completion = some c ∧
          X11.Multi.SlotTransfer.Addressed edge.1.1 owner c ∧ c.result = answer))

end X11ClaimHistory

section ScopedHistory

open Driver Driver.XHost Driver.Posix
open X11.Multi.ScopedSlot (Launch Log Tied)

/-- PRIMARY SPEC
C-0, C-1. What `x11_claim_write_history` says for the other launches also holds for a connection that
starts with a clipboard scope, the default of a restricted application. A batch that sets the owner
of the clipboard ends with that one request.

* Before the request the writer without a check gets a copy of bytes that end where the request
  begins, or earlier. So it cannot send a byte of the request, whatever it does and reports.
* A write that reports a count either stops before the request or comes from the guarded writer.
* At the first byte every report, also one of zero bytes, has its own sample of the clock. In the
  history of the application, from its real start, one budget had a native event for the window that
  asked as its input, and the ledger that this window really had issued the token for a genuine event
  of the validator. The events in the history are exactly those that the host got. One budget, which
  can be the same, took the command from the queue under this token. The grant and the request are for the same window, token and text. The sample is within the
  deadline of the gesture. No sample after the deadline is permitted.
* When bytes of the request are already sent, an earlier turn of the same batch had such an approved
  report of more than zero bytes at the first byte. The batch is unchanged since then.
* While the command waits, nothing but the window, its token and the deadline decides, so a request
  in time is permitted.

It does not say that a person caused the event, when the bytes reach the server, or what the server
does with them. -/
def scoped_claim_write_history : Prop :=
  ∀ (β σ μ ε ρ : Type) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ .default) name data now s out
      (shared paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop (current : Batch β σ μ ε ρ),
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (s,out) →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share shared).pace paced).latch latched,out⟩
    Batch.Reached stop initial current →
    ∃ log : Log, Tied k current.display log ∧ ∀ f, current.out.claim = some f →
      let Report := WriteReport (current.packet f) (current.loop.off-f.offset)
        (current.display.permitClaim f)
      f.offset < current.out.display.size ∧
      (∃ caps window selection time,
        (X11.Wire.WindowRequest.setSelectionOwner window selection time).encode .default caps =
          .ok (current.packet f)) ∧
      (current.loop.off < f.offset → ∀ {m : Type → Type} [Monad m] {φ τ : Type},
        ∃ stop, current.loop.off < stop ∧ stop ≤ f.offset ∧
        ∀ (ops : Ops m φ μ ε ρ τ) (socket : φ) (memory : List (UInt32 × Memory m φ)),
          displayCall ops socket memory current.out current.loop.off =
            offered ops socket memory (current.out.display.extract current.loop.off stop) 0
              (current.out.piece current.loop.off).2) ∧
      (∀ n, current.loop.off < current.out.display.size → current.Wrote n →
        current.loop.off < f.offset ∧ current.loop.off + n ≤ f.offset ∨
        f.offset ≤ current.loop.off ∧ ∃ r : Report, r.count = n) ∧
      (current.loop.off = f.offset → ∀ r : Report, ∃ sample, r.sample = some sample ∧
        current.display.permitClaim f sample = true ∧
        Batch.Traced k log initial current f sample) ∧
      (f.offset < current.loop.off → ∃ start, Batch.Begins stop initial current start f ∧
        ∃ sample count, 0 < count ∧ f.offset + count ≤ current.loop.off ∧
          start.display.permitClaim f sample = true ∧
          Batch.Traced k log initial start f sample) ∧
      ∀ sample, current.display.permitClaim f sample = true ↔ current.display.awaiting = true ∧
        ∃ rt o r token text w, current.display.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
          r.request = .privileged token (.clipboardWrite text) ∧ rt.state.roster.live o = true ∧
          rt.state.windows[o]? = some w ∧
          (w.host.route.activation.tick .default
            (max current.display.now sample - current.display.epoch)).accepts .default token = true

/-- PRIMARY SPEC
C-0. What `x11_claim_refusal_history` says for the other launches also holds for a connection that starts
with a clipboard scope. A claim that is denied at its first byte never reaches the server, and the stream
stays in step: in its place is NoOperation of the same size, which takes one number and has no answer. The
bytes before it are the same.

The next input tells the backend, unless the connection is lost, which ends everything. If the command still
waits, its result is then a refusal, and the old owner of the selection stays. -/
def scoped_claim_refusal_history : Prop :=
  ∀ (β σ μ ε ρ : Type) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ .default) name data now s out
      (shared paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop (current : Batch β σ μ ε ρ),
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (s,out) →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share shared).pace paced).latch latched,out⟩
    Batch.Reached stop initial current →
    ∀ serial, current.out.withdrawn = some serial →
      (∃ start f sample, Batch.Reached stop initial start ∧ start.out.claim = some f ∧
        f.serial = serial ∧ start.loop.off = f.offset ∧
        start.display.permitClaim f sample = false ∧ current.display = start.display ∧
        current.out = start.out.withdraw f ∧ current.out.claim = none ∧
        current.out.display.size = start.out.display.size ∧
        current.out.display.extract 0 f.offset = start.out.display.extract 0 f.offset ∧
        ∃ l caps, X11.Wire.Request.readHeader (start.packet f) = .ok ⟨22,0,l⟩ ∧
          X11.Wire.Request.readHeader (current.packet f) = .ok ⟨127,0,l⟩ ∧ l.Fits caps ∧
          start.out.display.size = f.offset + 4*l.units) ∧
      (∀ (ready : Loop.State β σ μ ε ρ) clock, (ready.next current.display current.out clock).2 =
        if ready.lost then .disconnected else .withdrawn serial) ∧
      (current.display.awaiting = true → ∀ a, X11.Multi.Admitted current.display (.withdrawn serial) a →
        ∃ wire next rt o r token text, current.display.session = some wire ∧ a.session = some next ∧
          a.runtime = some rt ∧ current.display.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
          r.request = .privileged token (.clipboardWrite text) ∧ next.selections.occupant? = none ∧
          next.selections.completion =
            some ⟨o,current.display.selectionTag,.clipboard,.error Cmd.denied⟩ ∧
          ∀ ch, next.selections.owner? ch = wire.selections.owner? ch)

/-- PRIMARY SPEC
C-0, C-1. What `x11_claim_slot_history` says for the other launches also holds for a connection that starts
with a clipboard scope. From its submission to its result, a clipboard command keeps its slot. While it
waits, the window, the number and the text on the wire are those of the receipt in the slot. In the history of
the application, from its real launch, one budget took this command from the queue under the token that is
checked again at the first byte. So a later command cannot borrow the frame of an earlier one, or the reverse.

Take any step of the slot at any point of any turn, also of a turn that fails later, with a write in the
slot. The step gives the command to the wire under the number of the slot, or it waits because the wire is
occupied, with the same command, number and wire. Otherwise the command leaves the slot, with exactly one
result: the slot is empty before the application goes on for one budget, and the next command gets a new
number. A command that was not on the wire yet is refused. One that was ends with the answer that has its
number and its window, and without a refusal only if the server confirmed the owner. A refusal is the first
record that the host gets, and it does not name the text. -/
def scoped_claim_slot_history : Prop :=
  (∀ (β σ μ ε ρ : Type) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ .default) name data now s out
      (shared paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop (current : Batch β σ μ ε ρ),
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (s,out) →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share shared).pace paced).latch latched,out⟩
    Batch.Reached stop initial current → current.display.awaiting = true →
    ∀ wire x, current.display.session = some wire → wire.selections.occupant? = some x →
      ∃ entries settings rt o r,
        Windows.Restricted.Scoped.Trail k.profile k.program settings k.config k.mode rt entries ∧
        current.display.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
        X11.Multi.ClaimSlot.Names o r current.display.selectionTag x ∧
        ∀ payload, x.2.2.2 = some payload → ∃ token text, payload.bytes = Utf8.encode text ∧
          r.request = .privileged token (.clipboardWrite text) ∧
          Windows.Restricted.Scoped.Issued k.profile k.program settings k.mode entries o r token text) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ lim) name data now
      first out (shared paced latched : Bool) reports (s : X11.Multi.State σ μ ε ρ lim) i
      (b : X11.Multi.Batch σ μ ε ρ lim) r,
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (first,out) →
    X11.Multi.Turns (((first.share shared).pace paced).latch latched) reports s →
    X11.Multi.Before s i b → X11.Multi.iteration b = .ok r → b.1.granting →
    ∀ rt owner receipt token op, b.1.runtime = some rt → rt.clipboard = some (owner,receipt) →
      receipt.request = .privileged token op →
      ∃ out shown, r.value.2.2.1 = b.2.2.1.push shown ∧ shown.events = out.events ∧
        shown.records = out.records.map (fun x => match x.2.request with
          | .denied e => (x.1,Windows.Restricted.denial e)
          | _ => x) ∧
        ((b.1.awaiting = false ∧ r.value.1.awaiting = true ∧
            r.value.1.selectionTag = b.1.selectionTag) ∨
         (b.1.awaiting = false ∧ r.value.1.awaiting = false ∧
            r.value.1.selectionTag = b.1.selectionTag ∧ out = {} ∧ r.value.1.session = b.1.session ∧
            (∃ wire, b.1.session = some wire ∧ wire.selections.available = false) ∧
            ∃ m, r.value.1.runtime = some m ∧ m.clipboard = some (owner,receipt)) ∨
         X11.Multi.ScopedSlot.Released k b.1 owner r.value.1 out)

/-- PRIMARY SPEC
C-0. On X11 no request for a selection leaves the backend without its mark, on every launch: with or
without an input method, a desktop service, a restricted profile or a clipboard scope. The first
output is the setup of the connection, which holds no request. Every later batch is a sequence of
whole requests, as the server reads them by their length fields. If it has a mark, that is so up to
the marked frame. None of these requests has the number of SetSelectionOwner. In a batch without a
mark that is the whole batch, also after a denied request was replaced.

So the checks of `x11_claim_write_history` and `scoped_claim_write_history` cover every request that
could take the clipboard. It is about the bytes that the host gets to send, not about the server. -/
def x11_claims_marked : Prop :=
  (∀ {β σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ .default) name data now profile ime s out
      (requested available paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop
      (current : Batch β σ μ ε ρ),
    X11.Multi.Opened p cfg name data mode now profile ime s out →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share (if profile.isSome then false
      else requested && available)).pace paced).latch latched,out⟩
    Batch.Reached stop initial current → out.claim = none ∧ (current.out = out ∨
      X11.Sequence.Unclaiming (current.out.display.extract 0
        (current.out.claim.elim current.out.display.size (·.offset))))) ∧
  ∀ (β σ μ ε ρ : Type) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ .default) name data now s out
      (shared paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop (current : Batch β σ μ ε ρ),
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (s,out) →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share shared).pace paced).latch latched,out⟩
    Batch.Reached stop initial current → out.claim = none ∧ (current.out = out ∨
      X11.Sequence.Unclaiming (current.out.display.extract 0
        (current.out.claim.elim current.out.display.size (·.offset))))

end ScopedHistory

section ScopedHandoff

/-- PRIMARY SPEC
C-0, C-1. The clipboard half of `handoff_has_mint` for a connection that starts with a clipboard scope,
the default of a restricted application. Take any point of any turn after any turns, also of a turn that
fails later. If the next step gives a privileged command to the wire, then:

* The command is a write of some text. In the history of the application, from its real launch, one
  budget took it from the queue after every check, and one budget issued its token for a genuine event
  of the validator in the same window.
* That window is live, and at this step its ledger still accepts the token, within the deadline.
* The wire got exactly this text for this window, under the tag of the slot.
* The grant of the step names the same window, token and bytes. It is the one new entry in the log of
  transfers.

The grant of a read is the subject of `Security/ClipboardPermissions`. The portal half of
`handoff_has_mint` is about a launch without a profile and has no counterpart here: the restricted host
(`XHost.connectRestricted`) connects no service. -/
def scoped_handoff_has_mint : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (k : X11.Multi.ScopedSlot.Launch σ μ ε ρ)
    (cfg : X11.Backend.Config μ lim) name data now first out (shared paced latched : Bool) reports
    (s : X11.Multi.State σ μ ε ρ lim) i (b : X11.Multi.Batch σ μ ε ρ lim) r,
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (first,out) →
    X11.Multi.Turns (((first.share shared).pace paced).latch latched) reports s →
    X11.Multi.Before s i b → X11.Multi.iteration b = .ok r →
    b.1.awaiting = false → r.value.1.awaiting = true →
    ∀ owner receipt token op, b.1.runtime.bind (·.clipboard) = some (owner,receipt) →
      receipt.request = .privileged token op →
      ∃ log entries, X11.Multi.ScopedSlot.Tied k b.1 log ∧
        Windows.Restricted.Scoped.budgetEvents entries =
          reports.flatMap (·.events) ++ b.2.2.1.toList.flatMap (·.events) ∧
        X11.Multi.ScopedTrail.Sent k b.1 r.value.1 log entries owner receipt token op

end ScopedHandoff

section PortalWriteHistory

open DBus Driver Driver.XHost Driver.XHost.Source Driver.Posix Portal.Dispatch

/-- PRIMARY SPEC
C-0, C-1. Links, notifications and file dialogs go to the desktop service as D-Bus messages. Take
any run of the loop of `runWithPortals` from its real start, and any such message in its buffer.
The message is the call for one command of the application, with the window, the receipt and the
token of that command.

* If the cursor is past the first byte, an earlier turn on the same connection wrote the first
  bytes of this same message, more than zero, with its own permitted sample of the clock.
* Every count for the message comes from the guarded writer. At the first byte each report, also
  one of zero bytes, has a sample of its own that is permitted now. A report that brings the
  cursor past the first byte, in particular one that completes the message, has such a start, now
  or earlier.
* If a turn leaves the connection open and the buffer is no longer at the first byte of the
  message, because the cursor moved or the message is complete, then there was such a start.
* When the program ends, the loop sends last words without a check. If the message is not begun,
  they have nothing of it, only control calls such as the one that closes a dialog. Otherwise they
  can first finish the message, which then has its start as above.

`ApprovedStart` says what a start is: the same bytes, serial, window, receipt and token, a
validated gesture of that window, and a sample no later than the deadline of its token. It does not
say that the native call sent the bytes that it counted, how long it took after the sample, or what
the service does with the message. -/
def portal_write_history : Prop :=
  ∀ {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (config : X11.Backend.Config μ .default) (name data : ByteArray) (now : Instant)
      (address : Address) (complete : Completion → Option μ) (uid : UInt32)
      (stop : Option Duration) (first bus : Loop.Service (Model μ ε) σ μ ε)
      (initial current : Batch (Model μ ε) σ μ ε ρ),
    DesktopRun p mode config name data now address complete uid stop first initial current bus →
    ∀ bytes offset msg, bus.pump.write? = some (bytes,offset) → PendingCall bus bytes msg →
    ∃ cfg entries past earlier suffix prior u o d job req w,
      Evidence address complete uid first bus none p mode initial current cfg entries past ∧
      Emission address complete uid first bus none p mode cfg entries past bytes offset
        earlier suffix prior u o d job req w ∧
      bus.pump.model.job = some job ∧ job.receipt.command = Cmd.guarded req.token req.operation ∧
      job.receipt.request = .privileged req.token req.operation ∧
      Pump.CallHeaders msg (method req.payload) ∧ msg.body = (method req.payload).body ∧
      bus.pump.model.Tracks msg.serial ∧
      let Started := fun count => ∃ batch old sample n, n ≤ count ∧
        ApprovedStart address complete uid first bus p mode stop initial bytes msg.serial job req
          batch old sample n
      (0 < offset → Started offset) ∧
      (∀ (host : Loop.State (Model μ ε) σ μ ε ρ) ready time, host.service = some bus →
        host.work current.display current.out ready time = .ok (.write bytes offset) →
        let permit := host.permit current.display current.out
        (∀ {m : Type → Type} [Monad m] {φ τ : Type} (ops : Ops m φ μ ε ρ τ) (socket : φ),
          serviceCall ops socket host current.display current.out (.ok (.write bytes offset)) =
            ops.checkedReport socket bytes offset permit) ∧
        (∀ n, Witnessed host current.display current.out ready time (.written n) →
          ∃ report : WriteReport bytes offset permit, report.count = n) ∧
        ∀ report : WriteReport bytes offset permit, offset + report.count ≤ bytes.size ∧
          (offset = 0 → ∃ sample, report.sample = some sample ∧ permit sample = true ∧
            PermitAt none p mode cfg entries current bus job req sample) ∧
          (0 < offset + report.count → Started (offset + report.count))) ∧
      (∀ before after next, before.service = some bus →
        Exchanged before current.display current.out after → after.service = some next →
        next.pump.write? ≠ some (bytes,0) → Started bytes.size) ∧
      Controls bus.pump.model.farewell ∧
      (bus.pump.parting = .empty ∨ ∃ (wire : Session.State Limits.default)
          (frames : List (Pump.Frame Limits.default)) (final : Session.State Limits.default),
        Pump.Serialized wire .empty bus.pump.model.farewell.toList frames final ∧
        bus.pump.parting = (if offset = 0 then .empty else bytes.extract offset bytes.size) ++
          Pump.frameBytes .empty frames)

/-- PRIMARY SPEC
C-0, C-1. A message to the desktop service that is denied at its first byte is never started.
Without a permitted sample the loop can take no count for it, not even zero. The refusal of the
writer ends the connection, also if closing it fails, and no later turn of the run has a
connection again. If there is room for its messages, the program is told how the command ended.

A new connection starts with nothing of an old one: its queue is empty, it has no job and no
message of a command, and its cursor is at the first byte of its own handshake. -/
def portal_write_refused : Prop :=
  (∀ {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (config : X11.Backend.Config μ .default) (name data : ByteArray) (now : Instant)
      (address : Address) (complete : Completion → Option μ) (uid : UInt32)
      (stop : Option Duration) (first bus : Loop.Service (Model μ ε) σ μ ε)
      (initial current : Batch (Model μ ε) σ μ ε ρ),
    DesktopRun p mode config name data now address complete uid stop first initial current bus →
    ∀ bytes msg (host : Loop.State (Model μ ε) σ μ ε ρ) ready time, PendingCall bus bytes msg →
      host.service = some bus →
      host.work current.display current.out ready time = .ok (.write bytes 0) →
      ((∀ sample, host.permit current.display current.out sample = false) →
        ∀ n, ¬ Witnessed host current.display current.out ready time (.written n)) ∧
      ∀ err closed,
        let failed := serviceResult host time (.ok (.write bytes 0)) (.error err)
        (peerClosed failed closed).service = none ∧
        (peerClosed failed closed).notices = failed.notices ∧
        ∃ job, bus.pump.model.job = some job ∧
          (host.notices.length + (bus.disconnect bus.pump.model).size + bus.queue.size ≤
              Limits.default.eventQueue →
            ∀ told, complete (ended job.owner job.receipt
                (some (.protocol "D-Bus" "the connection to the portal was lost"))) = some told →
              .message job.owner told ∈ failed.notices)) ∧
  (∀ {β σ μ ε ρ : Type} (stop : Option Duration) (lost later : Batch β σ μ ε ρ),
    lost.loop.service = none → Batch.Reached stop lost later →
      later.loop.service = none ∧ ∀ bus, ¬ Boundary stop later bus) ∧
  ∀ {σ μ ε : Type} (address : Address) (complete : Completion → Option μ) (uid : UInt32)
      (now : Instant) (fresh : Loop.Service (Model μ ε) σ μ ε),
    Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok fresh →
    fresh.queue = #[] ∧ fresh.pump.model.job = none ∧ (∀ bytes msg, ¬ PendingCall fresh bytes msg) ∧
    ∃ wire auth, Session.start .default address uid = .ok (wire,auth) ∧
      ∀ bytes offset, fresh.pump.write? = some (bytes,offset) → bytes = auth ∧ offset = 0

/-- PRIMARY SPEC
C-1. A message to the desktop service that starts in time is permitted, and it completes. Once the
message is in the buffer, nothing but its window, its token and the deadline decides about the
first byte: a sample is permitted exactly if the application has settled, the window is live and
the token is accepted at that time.

A peer that can take bytes makes the loop select the write, unless a read has its turn. Every count
that fits is then an acceptable answer of the writer: at the first byte after a permitted sample,
and past it without another check, so a started message is finished also after the deadline. The
count moves the cursor by exactly that much and keeps the connection and the job. The last count
empties the buffer, and the job waits for its reply.

This says more than it did before: an accepted count needed the assumption that the loop does not hold more
messages for the program than its limit allows. Now every loop state of the run (`Held`) is shown to be
within the limit, there is such a state with this connection, and nothing is assumed about it. Only for a
loop state that is not known to be one of the run does the last part still ask for the limit. -/
def portal_write_permitted : Prop :=
  ∀ {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (config : X11.Backend.Config μ .default) (name data : ByteArray) (now : Instant)
      (address : Address) (complete : Completion → Option μ) (uid : UInt32)
      (stop : Option Duration) (first bus : Loop.Service (Model μ ε) σ μ ε)
      (initial current : Batch (Model μ ε) σ μ ε ρ),
    DesktopRun p mode config name data now address complete uid stop first initial current bus →
    ∀ bytes offset msg, bus.pump.write? = some (bytes,offset) → PendingCall bus bytes msg →
    ∃ job, ∃ req : Portal.Commands.Prepared, bus.pump.model.job = some job ∧
      job.receipt.request = .privileged req.token req.operation ∧
      (∃ host, Held stop current host ∧ host.service = some bus) ∧
      (∀ host, Held stop current host → host.notices.length ≤ Limits.default.eventQueue) ∧
      ∀ host : Loop.State (Model μ ε) σ μ ε ρ, host.service = some bus →
        let permit := host.permit current.display current.out
        (∀ sample, permit sample = true ↔
          ∃ m window, Loop.Settled current.display current.out m ∧
            live m.state job.owner = some window ∧
            (ledger m.state (sample - current.display.epoch) window).accepts .default req.token = true) ∧
        (∀ (ready : Ready) time, bus.Available time → ready.writable = true → ready.hangup = false →
          ready.error = false → (bus.preferWrite || !bus.readNow ready) = true →
          (offset = 0 → ∃ m, Loop.Settled current.display current.out m) →
          host.work current.display current.out ready time = .ok (.write bytes offset)) ∧
        (∀ n, offset + n ≤ bytes.size →
          (offset = 0 → ∀ sample, permit sample = true →
            ∃ report : WriteReport bytes offset permit, report.count = n ∧ report.sample = some sample) ∧
          (0 < offset → ∃ report : WriteReport bytes offset permit, report.count = n)) ∧
        ∀ ready time, host.work current.display current.out ready time = .ok (.write bytes offset) →
          (Held stop current host ∨ host.notices.length ≤ Limits.default.eventQueue) →
          ∀ report : WriteReport bytes offset permit, ∃ next,
            (serviceResult host time (.ok (.write bytes offset)) (.ok report.count)).service = some next ∧
            next.pump.model = bus.pump.model ∧
            next.pump.write? = if offset + report.count < bytes.size
              then some (bytes,offset + report.count) else none

end PortalWriteHistory

end LeanGtk.Spec

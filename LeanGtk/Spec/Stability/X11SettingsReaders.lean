import LeanGtk.Backend.X11.RandRCaller
import LeanGtk.Backend.X11.RandR
import LeanGtk.Backend.X11.XSettings
import LeanGtk.Backend.X11.XSettingsWork
import LeanGtk.Backend.X11.Scoped

/-! # X11 monitor and settings readers (Plan.md §4.10 B-1, review/PLAN.md §8a) -/

namespace LeanGtk.Spec
open X11.RandR

/-- PRIMARY SPEC
B-1. A successful RandR stream read consumes exactly one bounded reply with the
requested sequence and kind. The version or monitor header, including padding,
and every monitor and output together fill it. The monitor and output counts
match the decoded arrays and together fit the children limit. A successful
standalone decode also consumes the entire buffer. The caller supplies the
expected kind and sequence from the outstanding request. -/
def randr_reply_consumed : Prop :=
  ∀ lim seq kind,
    (∀ r s reply, read lim seq kind r = .ok (reply,s) →
      Consumed lim seq kind r s reply) ∧
    (∀ b reply, decode lim seq kind b = .ok reply →
      b.size = reply.bytes ∧ ∃ s, Consumed lim seq kind (.ofBytes b "X11") s reply)

/-- PRIMARY SPEC
B-1. Every decoded XSETTINGS property has a valid byte order and a bounded count
equal to the number of distinct settings in the snapshot. Each record supplies the
name, change serial and typed value inserted in that map. Names and string values
have their declared byte lengths within the string budget and exactly the required
padding. The header and these records consume the entire bounded property. -/
def xsettings_property_consumed : Prop :=
  ∀ lim bytes snapshot, X11.XSettings.decode lim bytes = .ok snapshot →
    X11.XSettings.Complete lim bytes snapshot

/-- PRIMARY SPEC
B-1. After the fixed part of a GetMonitors reply body, consecutive records
supply exactly the returned monitor fields. Each has a nonzero name, two
one-byte booleans, signed pixel coordinates, positive pixel dimensions,
unsigned millimeter sizes and the declared number of nonzero output IDs.
Names are distinct and at most one record is primary. Output IDs may repeat. -/
def randr_monitor_fields : Prop :=
  ∀ lim r snap s, replyBody lim .monitors r = .ok (.monitors snap,s) →
    ∃ d, r.Step 24 d ∧ MonitorRows d snap.monitors.toList s ∧ Distinct snap.monitors.toList

open X11 X11.Wire Bytes

/-- SECONDARY SPEC
B-1. For a framed reply and the same expected operation, the production
reader and RandR stream reader agree on acceptance, sequence, payload and
next cursor. Neither can repair a short body using the next packet. -/
def randr_wire_agreement : Prop :=
  ∀ lim r s p, Packet.read lim r = .ok (p,s) → p.kind = .reply →
    ∀ kind x t, Reply.read lim (.randr kind) r = .ok (x,t) ↔
      ∃ data, x.data = .randr data ∧ read lim x.sequence kind r = .ok (data,t)

/-- SECONDARY SPEC
B-1. Both session paths request the exact missing header or reply suffix on
an open connection. An oversized announcement fails before the caller can
request more body bytes. Framing errors produce no successor or events. -/
def randr_stream_framing : Prop :=
  ∀ (lim : Limits) (s : MultiSession.State lim) (r : Reader),
    (∀ err, Packet.inspect lim r = .error err → Rejected s r) ∧
    (∀ n, s.client.closed = false → Packet.inspect lim r = .ok (.need n) →
      s.receiveBatches r = .ok (.need n) ∧ s.receivePaced r = .ok (.need n,none)) ∧
    (32 ≤ lim.displayReply →
      (r.remaining < 8 → Packet.inspect lim r = .ok (.need (8 - r.remaining))) ∧
      (∀ words, 8 ≤ r.remaining → Packet.replyWords r = some words →
        let n := 32 + 4 * words
        (lim.displayReply < n → Packet.inspect lim r =
          .error (.limitExceeded .displayReply n lim.displayReply)) ∧
        (n ≤ lim.displayReply → r.remaining < n →
          Packet.inspect lim r = .ok (.need (n - r.remaining)))))

/-- PRIMARY SPEC
B-1, B-3. The first reply-bearing request in the connection queue fixes the
RandR operation and absolute serial. On a complete reply both session paths
either reject it or agree on the next cursor, state and event batches.
The actual sequence delivery matches the request and consumes the bounded
reply exactly. A wrong sequence, decoder error or failure to meet the
field and size contract leaves neither a successor nor any accepted events.
A matched X11 error packet follows its own recovery rules. -/
def randr_session_reply : Prop :=
  ∀ (lim : Limits) (s : MultiSession.State lim) r next p kind serial,
    Packet.read lim r = .ok (p,next) → p.kind = .reply →
    pending s.client.seq = some (serial,.randr kind) →
    (Rejected s r ∨ ∃ d t msg events,
      Received lim s.client.seq r next kind serial d ∧
      (msg = .response d ∨ msg = .ignored) ∧
      s.receiveBatches r = .ok (.ready t msg events next) ∧
      s.receivePaced r = .ok (.ready t msg events next,none)) ∧
    ((p.sequence ≠ serial.toUInt16 ∨
      (∃ e, read lim serial.toUInt16 kind r = .error e) ∨
      (∀ data, ¬ Consumed lim serial.toUInt16 kind r next data)) → Rejected s r)

/-- SECONDARY SPEC
B-1, B-3. The runtime's pacing and cursor wrappers propagate session rejection
and the byte deficit without any state or accepted event. A successful reply
at this boundary still has the actual matched serial and packet cursor. -/
def randr_backend_reply : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Multi.State σ μ ε ρ lim)
    (s : MultiSession.State lim) r,
    (Rejected s r → ∃ err, m.receivePointed s r = .error err) ∧
    (∀ n, s.client.closed = false → Packet.inspect lim r = .ok (.need n) →
      m.receivePointed s r = .ok (.need n,none)) ∧
    ∀ next p kind serial, Packet.read lim r = .ok (p,next) → p.kind = .reply →
      pending s.client.seq = some (serial,.randr kind) →
      (∃ err, m.receivePointed s r = .error err) ∨
      ∃ d t msg events, Received lim s.client.seq r next kind serial d ∧
        (msg = .response d ∨ msg = .ignored) ∧
        m.receivePointed s r = .ok (.ready t msg events next,none)

/-- PRIMARY SPEC
B-1, B-3. On the actual client, extension discovery uses the full query
serial and validates the advertised codes. Each non-barrier RandR request
has the negotiated opcode and screen root. Only QueryVersion is sent
without a supported version. Its matched reply reaches the client with
that version, even if a settings watch has the same pending serial. -/
def randr_negotiation : Prop :=
  ∀ (lim : Limits),
    (∀ (s : Client.State lim) auth tag w,
      s.issue (.graphics query) auth tag = .ok (some w) → w.retry = false →
      s.monitors.query = none ∧ s.monitors.extension? = none ∧
      w.state.monitors.query = some s.seq.next ∧ w.out.sent.serial = s.seq.next ∧
      w.out.op = .graphics query) ∧
    (∀ (s t : Client.State lim) r next d seq present major first err,
      s.receive r = .ok (.ready t (.response d) next) →
      d.response = .reply ⟨seq,.extension present major first err⟩ →
      (s.monitors.query = some d.state.acknowledged →
        t.monitors.query = none ∧
        t.monitors.extension? = (if present then some ⟨major,first⟩ else none) ∧
        (present → Extension.valid ⟨major,first⟩ = true)) ∧
      (s.monitors.query ≠ some d.state.acknowledged → t.monitors = s.monitors)) ∧
    (∀ (s : Client.State lim) ext root v op auth tag w,
      s.issue (.randr ext root v op) auth tag = .ok (some w) → w.retry = false →
      Client.Negotiated s ext root v op w) ∧
    ∀ (s : MultiSession.State lim) r next p serial,
      Packet.read lim r = .ok (p,next) → p.kind = .reply →
      pending s.client.seq = some (serial,.randr .version) →
      Rejected s r ∨ ∃ d v client,
        Received lim s.client.seq r next .version serial d ∧
        d.response = .reply ⟨serial.toUInt16,.randr (.version v)⟩ ∧
        s.client.receiveKeyed r = .ok (.ready client (.response d) next) ∧
        client.monitors = {s.client.monitors with version := some v}

/-- SECONDARY SPEC
B-1, B-3. Only an actual write of the queued monitor request opens its
ticket. Synchronization preserves the waiting work. An invalidation of
an open session marks that exact serial stale without queuing a second
request. Further invalidations coalesce until the reply. -/
def randr_monitor_ticket : Prop :=
  ∀ (lim : Limits) (s : MultiSession.State lim),
    (∀ w, s.monitorHead → s.poll = .ok (some w) →
      (w.retry = true ∧ w.state.monitorWork = s.monitorWork ∧
        w.state.monitorTicket? = s.monitorTicket?) ∨
      (w.retry = false ∧ w.serial = s.client.seq.next ∧ w.state.monitorTicket? w.serial = some false ∧
        ∃ ext v sent, s.client.issue (.randr ext s.client.choice.screen.root v .getMonitors) [] 0 =
          .ok (some sent) ∧ Client.Negotiated s.client ext s.client.choice.screen.root v .getMonitors sent ∧
          w.state.client = sent.state ∧ w.bytes = sent.bytes ∧ w.serial = sent.out.sent.serial)) ∧
    ∀ t serial stale, s.monitorTicket? serial = some stale → s.Invalidates t →
      t.monitors = s.monitors ∧ t.monitorWork = s.monitorWork ∧
      (s.closing = true → t = s) ∧
      (s.closing = false → t.monitorTicket? serial = some true) ∧
      (stale = true → t = s)

/-- PRIMARY SPEC
B-1, B-3. When a monitor reply reaches the session its absolute serial
must match the sequence entry and the outstanding monitor ticket.
The session rejects the reply or consumes that ticket. Closing keeps
the previous snapshot. An open session replaces a superseded request
with one refresh and otherwise installs exactly the decoded snapshot.
The decision holds through deferred event replay and cursor recovery. -/
def randr_monitor_installation : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Multi.State σ μ ε ρ lim)
    (s : MultiSession.State lim) r next p serial,
    Packet.read lim r = .ok (p,next) → p.kind = .reply →
    pending s.client.seq = some (serial,.randr .monitors) →
    Rejected s r ∨ ∃ d t events snap,
      Received lim s.client.seq r next .monitors serial d ∧
      d.response = .reply ⟨serial.toUInt16,.randr (.monitors snap)⟩ ∧
      s.receiveBatches r = .ok (.ready t (.response d) events next) ∧
      s.receivePaced r = .ok (.ready t (.response d) events next,none) ∧
      m.receivePointed s r = .ok (.ready t (.response d) events next,none) ∧
      MultiSession.MonitorOutcome s t serial snap

/-- PRIMARY SPEC
B-1, B-3. A monitor notification from the production backend requires
a 32-byte extension event with its synthetic flag clear, on the subscribed root, with a serial
covering the subscription and a supported version. It sends no application
or clock events. It preserves the snapshot and window scales and queues
or coalesces work according to the outstanding read and closing state. -/
def randr_monitor_invalidation : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Multi.State σ μ ε ρ lim)
    (s t : MultiSession.State lim) r next n k events notice,
    m.receivePointed s r = .ok (.ready t (.monitor n k) events next,notice) →
    Client.MonitorEvent s.client r next n k ∧ events = [] ∧ notice = none ∧
      s.receiveBatches r = .ok (.ready t (.monitor n k) events next) ∧ s.RefreshEffect t

/-- PRIMARY SPEC
B-1, B-3. A successful setup begins with empty negotiation history,
no monitor work, no subscriptions and no outstanding serials. Enabling
sharing and pacing and ticking both transfer clocks preserves this.
An ordinary setup can issue the first atom request. -/
def randr_monitor_initial : Prop :=
  (∀ (lim : Limits) (cfg : Startup.Config) (s : MultiSession.State lim),
    (∀ info client, Client.start lim info cfg.screen = .ok client →
      MultiSession.start cfg client = .ok s → s.MonitorInitial) ∧
    ∀ r next, MultiSession.connect lim cfg r = .ok (.ready s next) →
      s.MonitorInitial ∧
      (∃ info client, Setup.read lim r = .ok (.success info,next) ∧
        Client.start lim info cfg.screen = .ok client ∧ MultiSession.start cfg client = .ok s) ∧
      ∀ (shared paced : Bool) (now : Nat),
        let w := if shared then s.allowSharing else s
        let w := if paced then w.allowPacing else w
        ((w.selectionTick now).xdndTick now).MonitorInitial) ∧
  ∃ (cfg : Startup.Config), ∃ info client s w,
    Client.start Limits.default info cfg.screen = .ok client ∧
    MultiSession.start cfg client = .ok s ∧ s.MonitorInitial ∧
    s.poll = .ok (some w) ∧ w.serial = 1 ∧ w.retry = false ∧ w.bytes[0]? = some 16

/-- SECONDARY SPEC
B-1, B-3. Under the live invariant every pending monitor reply has a
session ticket. Every ticket names the precise FIFO entry following
extension discovery, a supported version and root subscription.
This is a consequence of consistency. Preservation is a separate goal. -/
def randr_ticket_consistency : Prop :=
  ∀ (lim : Limits) (s : MultiSession.State lim) root log serial,
    s.MonitorConsistent root log →
    (pending s.client.seq = some (serial,.randr .monitors) →
      ∃ stale, s.monitorTicket? serial = some stale) ∧
    (∀ p, Client.Outstanding s.client.seq serial p → p.reply = some (.randr .monitors) →
      ∃ stale, s.monitorTicket? serial = some stale) ∧
    ∀ stale, s.monitorTicket? serial = some stale →
      (∀ record ∈ log, record.Realized lim root) ∧
      ∃ q e err n v first,
        log = [.sent q (.graphics RandR.query),
          .answered q (.graphics RandR.query) (.extension true e.opcode e.firstEvent err),
          .sent n (.randr e root none .queryVersion),
          .answered n (.randr e root none .queryVersion) (.randr (.version v)),
          .sent first (.randr e root (some v) (.selectInput true))] ∧
        0 < q ∧ q < n ∧ n < first ∧ first < serial ∧ e.valid ∧ root ≠ 0 ∧ v.supported ∧
        s.client.monitors = {extension? := some e,version := some v,selected := some first} ∧
        Client.Outstanding s.client.seq serial
          ((Sequence.Operation.randr e root (some v) .getMonitors).pending 0)

/-- SECONDARY SPEC
B-1, B-3. A full or locked session cannot poll another packet. An actual
write preserves monitor consistency at the next absolute FIFO position,
adding exactly its discovery record when appropriate. At the reserved
slot, synchronization sends GetInputFocus, locks the queue and leaves the
original job, monitor state and tickets for retry. -/
def randr_poll_consistency : Prop :=
  ∀ (lim : Limits) (s : MultiSession.State lim),
    ((s.client.seq.locked = true ∨ Sequence.capacity lim ≤ s.client.seq.count) →
      s.poll = .ok none) ∧
    ∀ w, s.poll = .ok (some w) →
      (w.retry = true ↔ Sequence.needsBarrier s.client.seq lim) ∧
      (w.retry = true → s.BarrierKept w) ∧
      (∃ op auth sent, s.client.issue op auth 0 = .ok (some sent) ∧
        w.state.client = sent.state ∧ w.serial = sent.out.sent.serial ∧
        w.bytes = sent.bytes ∧ w.retry = sent.retry) ∧
      ∀ root log, s.MonitorConsistent root log →
        w.state.MonitorConsistent root (log ++ s.discoveryWrites w) ∧
        w.serial = s.client.seq.next ∧
        ∃ p, Sequence.Push s.client.seq w.state.client.seq p ∧
          (w.retry = true → p = Sequence.barrier)

/-- PRIMARY SPEC
B-1, B-3. Every live packet admitted on a reachable X11 connection
preserves the startup history or extends it by a matched discovery
answer. Partial input retains the packet. Terminal input discards
the reader and leaves a closed record. A rejected packet has no
successful admission. Deferred processing, cursor and pacing recoveries
and display input preserve consistency of live connections. -/
def randr_read_consistency : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Multi.State σ μ ε ρ lim),
    (∀ old, s.session = some old →
      (Rejected old s.incoming →
        Multi.Admission.ReadError s ∧ ∀ t stopped, ¬ Multi.Admission.Read s t stopped) ∧
      ∀ root log, MultiSession.PacketReachable old → old.StartupConsistent root log →
        (∀ wire msg events rest answer,
          s.receivePointed old s.incoming = .ok (.ready wire msg events rest,answer) →
          wire.client.closed = false → old.ReadHistory wire root log s.incoming msg rest) ∧
        ∀ t stopped, Multi.Admission.Read s t stopped → Link.ReadOutcome s t stopped old root log) ∧
    (Link.Consistent s → ∀ t,
      (∀ stopped, Multi.Admission.Read s t stopped → Link.Consistent t) ∧
      (∀ stopped, Multi.Admission.Deferred s t stopped → Link.Consistent t) ∧
      (∀ bytes, Multi.Admitted s (.display bytes) t → Link.Consistent t))


/-- PRIMARY SPEC
B-1, B-3. Across all host choices and actual turns, every live session
has a realized discovery history. Its outstanding monitor entries are
exactly its tickets. The same serial cannot belong to a watch, clipboard
or drop operation. Barriers preserve the retry, monitor errors cannot
commit a read, and closing and stale replies follow MonitorOutcome.
Both endpoints of each recorded iteration and all admitted prefixes
of interrupted turns are covered. A halted driver cannot restart.
A concrete setup reaches ticket 15 and installs a one-monitor snapshot. -/
def randr_monitor_reachable : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ)
    (cfg : Backend.Config μ lim) name data mode now policy ime initial out,
    Multi.Opened p cfg name data mode now policy ime initial out →
    ∀ (requested available paced latched : Bool),
    let shared := if policy.isSome then false else requested && available
    let start := ((initial.share shared).pace paced).latch latched
    start.session = none ∧
    (∀ seen t, Multi.Turns start seen t →
      Link.Monitored t ∧
      (∀ i b, Multi.Before t i b → Link.Monitored b.1) ∧
      (t.halted = true → ∀ later u, Multi.Turns t later u → u.halted = true)) ∧
    (∀ seen edges t, Multi.Installation.Execution start seen edges t →
      ∀ edge ∈ edges, Multi.iteration edge.1 = .ok edge.2 ∧
        Link.Monitored edge.1.1 ∧ Link.Monitored edge.2.value.1)) ∧
  ∃ (s t : MultiSession.State Limits.default), ∃ r d events next,
    MultiSession.PacketReachable s ∧ s.client.closed = false ∧
    s.monitorTicket? 15 = some false ∧
    s.receiveBatches r = .ok (.ready t (.response d) events next) ∧
    d.state.acknowledged = 15 ∧ next.atEnd = true ∧ t.client.closed = false ∧
    t.monitorTicket? 15 = none ∧
    ∃ snap, t.monitors = some snap ∧ snap.timestamp = 9 ∧ snap.monitors.size = 1

/-- PRIMARY SPEC
B-1, S-6. Count RandR reply work for every result, including malformed,
truncated, over-limit and trailing input. The session reader and standalone
reader have different rejection rules. Each counted result agrees with its
own reader, including the error or next cursor. For a combined monitor and
output limit k the payload charge is at most 18 + k·(64 + 3k). Units cover
fixed-width reads, skips, checks, loop visits and shallow collection slots.
A push charges the previous array and one slot. Each name lookup and insertion
charges the current set and one slot. The session also reconstructs wire
size with a fold over the monitor array. This logical bound assumes constant
primitive word operations and constant work per slot or visited tree node.
It excludes acquisition, scheduling, allocator behavior and elapsed time. -/
def randr_reply_work : Prop :=
  ∀ (lim : Limits) (kind : Expected),
    let k := lim.children
    let cap := 60 + k * (64 + 3*k)
    (∀ r, (Work.payload lim kind r).1 = replyBody lim kind r ∧
      (Work.payload lim kind r).2 ≤ 18 + k * (64 + 3*k)) ∧
    (∀ r, (Reply.randrReadW lim kind r).1 = Reply.read lim (.randr kind) r ∧
      (Reply.randrReadW lim kind r).2 ≤ cap + 4*k) ∧
    (∀ input, (Work.exactW (Reply.randrReadW lim kind) input).1 =
      Reply.decode lim (.randr kind) input ∧
      (Work.exactW (Reply.randrReadW lim kind) input).2 ≤ cap + 4*k + 4) ∧
    ∀ seq, (∀ r, (Work.readW lim seq kind r).1 = read lim seq kind r ∧
      (Work.readW lim seq kind r).2 ≤ cap) ∧
    ∀ input, (Work.exactW (Work.readW lim seq kind) input).1 = decode lim seq kind input ∧
      (Work.exactW (Work.readW lim seq kind) input).2 ≤ cap + 4

/-- PRIMARY SPEC
B-1, B-3, C-1. The reachable half of `randr_monitor_reachable` for a connection that starts with a
clipboard scope, the default of a restricted application. Every live session has a realized discovery
history, and its outstanding monitor entries are exactly its tickets. This holds after any turns, at both
ends of each recorded iteration, and at every point of an interrupted turn. A halted driver cannot
restart. The witness of `randr_monitor_reachable` is about the session alone, so it serves here too. -/
def scoped_randr_monitor_reachable : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Multi.ScopedSlot.Launch σ μ ε ρ)
    (cfg : Backend.Config μ lim) name data now first out (shared paced latched : Bool),
    Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (first,out) →
    let start := ((first.share shared).pace paced).latch latched
    start.session = none ∧
    (∀ seen t, Multi.Turns start seen t →
      Link.Monitored t ∧ (∀ i b, Multi.Before t i b → Link.Monitored b.1) ∧
      (t.halted = true → ∀ later u, Multi.Turns t later u → u.halted = true)) ∧
    ∀ seen edges t, Multi.Installation.Execution start seen edges t →
      ∀ edge ∈ edges, Multi.iteration edge.1 = .ok edge.2 ∧
        Link.Monitored edge.1.1 ∧ Link.Monitored edge.2.value.1

/-- PRIMARY SPEC
B-1, B-3. What the caller does with an answer to the settings watch. A packet that is not an event and that the
sequence reader refuses is rejected by both session paths, so there is no successor. An answer that the watch waits for,
which is a reply or an error because the settings window is gone, is consumed whole. The application gets no event from
it, and the watch makes exactly its own step. The answer to the read of the settings never shows a new value. If it is
not a whole readable property in the requested form and size, nothing of it is kept. When the owner is then confirmed
without news, the older value is cleared too. A readable property is kept, and when the owner is confirmed without news
exactly its serial and preferences are shown. -/
def xsettings_session_answer : Prop :=
  ∀ (lim : Limits),
    (∀ (s : MultiSession.State lim) r p next e, Packet.inspect lim r = .ok (.ready p next) →
      p.kind.eventHeader? = none → s.client.seq.read lim r = .error e → Rejected s r) ∧
    (∀ (s t : MultiSession.State lim) r next rest d (w : SettingsWatch.State lim) msg events,
      s.client.settings = some w → s.client.seq.read lim r = .ok (d,rest) → w.matchesDelivery d = true →
      (∀ k, d.entry.reply ≠ some (.randr k)) →
      (w.recoverable d = true ∨ ∃ x, d.response = .reply x) →
      s.receiveBatches r = .ok (.ready t msg events next) →
      msg = .ignored ∧ events = [] ∧ next = rest ∧ ∃ peer,
        t.client.settings = some ((w.delivered d).coordinate peer)) ∧
    (∀ (w : SettingsWatch.State lim) n d, SettingsWatch.Reach w → w.Reading n → w.matchesDelivery d = true →
      (((w.delivered d).serial = w.serial ∧ (w.delivered d).preferences = w.preferences) ∨
        ((w.delivered d).serial = none ∧ (w.delivered d).preferences = {})) ∧
      ((¬ ∃ serial prefs, SettingsWatch.Answered w n d serial prefs) →
        (w.delivered d).Refused ∨ (w.delivered d).owner = none) ∧
      ∀ id serial prefs, w.owner = some id → SettingsWatch.Answered w n d serial prefs →
        (w.delivered d).Accepted serial prefs ∧ (w.delivered d).owner = some id) ∧
    (∀ (w : SettingsWatch.State lim) d, SettingsWatch.Reach w → w.matchesDelivery d = true → w.Direct →
      w.Fresh →
      (w.Refused → (w.delivered d).serial = none ∧ (w.delivered d).preferences = {}) ∧
      ∀ id seq serial prefs, w.owner = some id → d.response = .reply ⟨seq,.selectionOwner id⟩ →
        w.Accepted serial prefs → (w.delivered d).serial = some serial ∧ (w.delivered d).preferences = prefs) ∧
    ∀ (w : SettingsWatch.State lim) q caps (out : SettingsWatch.Write lim), w.poll q caps = .ok (some out) →
      (out.state.Refused ↔ w.Refused) ∧ (∀ serial prefs, out.state.Accepted serial prefs ↔ w.Accepted serial prefs) ∧
      out.state.serial = w.serial ∧ out.state.preferences = w.preferences

/-- PRIMARY SPEC
B-1, B-3. Across all host choices and turns, with and without a clipboard scope, a live session shows the default
preferences or published ones. Published means: the settings of one window of another program were read whole by one
request, and the reader accepted them. After that read the server was asked again who owns the settings selection, and
named the same window. From the write of the read until this answer the server reported no change or deletion of the
property, no end of the window, and no new manager. The shown serial and preferences are those of that read.
A concrete connection reaches this with serial 5. -/
def xsettings_published : Prop :=
  (∀ (lim : Limits) (s : MultiSession.State lim), MultiSession.PacketReachable s → s.SettingsShown) ∧
  (∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ)
    (cfg : Backend.Config μ lim) name data mode now policy ime initial out,
    Multi.Opened p cfg name data mode now policy ime initial out →
    ∀ (requested available paced latched : Bool),
    let shared := if policy.isSome then false else requested && available
    let start := ((initial.share shared).pace paced).latch latched
    ∀ seen t, Multi.Turns start seen t → t.halted = false → ∀ wire, t.session = some wire → wire.SettingsShown) ∧
  (∀ (σ μ ε ρ : Type) (lim : Limits) (k : Multi.ScopedSlot.Launch σ μ ε ρ)
    (cfg : Backend.Config μ lim) name data now first out (shared paced latched : Bool),
    Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now = .ok (first,out) →
    let start := ((first.share shared).pace paced).latch latched
    ∀ seen t, Multi.Turns start seen t → t.halted = false → ∀ wire, t.session = some wire → wire.SettingsShown) ∧
  ∃ (s : MultiSession.State Limits.default), ∃ w, MultiSession.PacketReachable s ∧ s.client.closed = false ∧
    s.client.settings = some w ∧ w.serial = some 5

/-- PRIMARY SPEC
B-1. The work of reading an XSETTINGS property is bounded for every sequence of bytes, whether it is accepted or
refused. `decodeW` is the reader with a count in it, and gives the same snapshot or the same error. One unit is one
byte or character that is looked at or copied, one field of fixed width, or one check; a search or an insertion in the
map counts, for each level of the tree, the bytes of the new name and one more (a comparison looks at each byte at most
twice, for order and for equality, and that is one unit). A property above the limit
`displayReply` is refused after one unit, before any byte is read. Otherwise a byte costs at most a fixed charge that
grows with the logarithm of the number of entries, and there are at most `eventQueue` entries, and one for every 16
bytes. The preferences are then read from an accepted snapshot with five searches, whose fixed names have at most 23
bytes, and three passes over the name of the theme, which is within the limit `paragraphBytes`. The third part says
what a level is: an operation on any map of this kind visits at most `TreeWork.levels` nodes for its size, with one
comparison at each. -/
def xsettings_work : Prop :=
  (∀ (lim : Limits) (b : ByteArray), (X11.XSettings.decodeW lim b).result = X11.XSettings.decode lim b ∧
    (X11.XSettings.decodeW lim b).cost ≤
      b.size*(2*TreeWork.levels (min lim.eventQueue (b.size/16)) + 4) + 18 ∧
    (b.size > lim.displayReply → (X11.XSettings.decodeW lim b).cost = 1)) ∧
  (∀ (lim : Limits) (b : ByteArray) (snap : X11.XSettings.Snapshot), X11.XSettings.decode lim b = .ok snap →
    snap.preferencesW.result = snap.preferences ∧
    snap.preferencesW.cost ≤
      120*TreeWork.levels (min lim.eventQueue (b.size/16)) + 3*lim.paragraphBytes + 130) ∧
  (∀ (map : Std.TreeMap String X11.XSettings.Entry) (name : String) (entry : X11.XSettings.Entry),
    ((TreeWork.containsW name map.inner.inner).1 = map.contains name ∧
      (TreeWork.containsW name map.inner.inner).2 ≤ TreeWork.levels map.size) ∧
    ((TreeWork.getW name map.inner.inner).1 = map[name]? ∧
      (TreeWork.getW name map.inner.inner).2 ≤ TreeWork.levels map.size) ∧
    ((TreeWork.insertW name entry map.inner.inner map.inner.wf.balanced).1.impl = (map.insert name entry).inner.inner ∧
      (TreeWork.insertW name entry map.inner.inner map.inner.wf.balanced).2 ≤ TreeWork.levels map.size))

end LeanGtk.Spec

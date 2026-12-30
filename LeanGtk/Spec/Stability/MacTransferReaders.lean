import LeanGtk.Backend.Mac.AxWork
import LeanGtk.Backend.Mac.PasteboardWork
import LeanGtk.Backend.Mac.ServiceWork
import LeanGtk.Backend.Mac.TransferHistory

/-! # The readers of the macOS transfers (Plan.md §4.8 C-1, §4.10 B-1, B-6; docs/readers-mac.md)

Three formats come from the shim: the reply to a pasteboard call (`LPB1`), the records of the services (tags
18 to 21) and the action of assistive technology (`LAA1`). For each of them there is a function that gives
the bytes of a value, and the statement says that the reader accepts exactly those bytes, and only within the
limits. So a reader that refuses everything does not satisfy it, and neither does one that ignores a byte.

The statements about the callers say what the loop and the window do with such bytes, for every state of the
loop and so for every state of a run from its start. Where a run is needed it is `Loop.Dispatch.Reachable`. A
reader, a window step and a turn give either an error or a new state, never both, and the run ends with an
error. So after a refusal that is an error there is no partial state.

That the shim writes these bytes, and copies what AppKit says, is trusted.
-/

namespace LeanGtk.Spec
open Mac

/-- PRIMARY SPEC
B-1, B-6, C-1. The pasteboard. (1) The bytes that are read as a reply are exactly the record of that reply,
if the reply holds the limits of the program and of the project: header of 32 bytes, then the payload, and
nothing after it. (2) A request that goes out gets the next serial, and its packet is that of the original
command. (3) From then on an answer ends the wait if and only if it is the record of a reply with the same
operation and the same serial that holds the limits. The result is that of its outcome, a read that
succeeded needs valid UTF-8, its text goes to the callback or field of the original request, and the slot
is free. (4) An answer has no effect if and only if it is a well-formed one with an older serial. By (3) and
(4) all other bytes are an error, and no state comes back with an error. (5) For each request that went out
a refusal, a cancellation and an empty success are accepted, so the wait can always end. -/
def mac_pasteboard_bounded : Prop :=
  ∀ (μ ε : Type) (lim : Limits),
    (∀ (b : ByteArray) (r : Transfer.Reply), Transfer.decode lim b = .ok r ↔ b = r.record ∧ r.Fits lim) ∧
    (∀ r : Transfer.Reply, r.record.size = 32 + r.payload.size) ∧
    ∀ (s waiting : Pasteboard.State μ lim) (c : Transfer.Clock lim) (r : Commands.Receipt μ ε)
      (packet : Transfer.Packet), s.dispatch c r = .ok (waiting,packet) →
      (packet.serial = s.serial + 1 ∧ s.serial ≠ 0xffffffffffffffff ∧ waiting.serial = packet.serial ∧
        waiting.busy = true ∧ Transfer.Submitted c r packet) ∧
      (∀ b done result, waiting.receive b = .ok (done,some result) ↔ ∃ outcome,
        let reply : Transfer.Reply := ⟨packet.op,packet.serial,outcome⟩
        b = reply.record ∧ reply.Fits lim ∧ Pasteboard.Completes r outcome result ∧
          done = (waiting.cancel waiting.serial).1) ∧
      (∀ b done, waiting.receive b = .ok (done,none) ↔ done = waiting ∧
        ∃ reply, Transfer.decode lim b = .ok reply ∧ (∀ mode, reply.op ≠ .panel mode) ∧
          reply.serial < packet.serial) ∧
      ∀ outcome, outcome = .failed ∨ outcome = .cancelled ∨ outcome = .success .empty →
        ∃ done result, waiting.receive (⟨packet.op,packet.serial,outcome⟩ : Transfer.Reply).record =
          .ok (done,some result) ∧ Pasteboard.Completes r outcome result ∧ done.busy = false

/-- PRIMARY SPEC
B-1, B-6. The records of the services: a menu choice (tag 17), the settings of the system (18), full screen
(19) and About (23). Each value is read from exactly its own record of 128 bytes, if the budget for a reply
allows 128 bytes: there is no shorter or longer form, no ignored byte and no other encoding. A choice names
its menu by a revision that is not zero, an item that is not zero and a cause, and two different choices
have different records. Settings are three bits and a factor of the text from 1/64 to 8. A record with one of these
tags is never read as another kind of record: not as an event and not as a pinch. -/
def mac_service_records : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    (∀ revision tag cause, Service.decode lim b = .ok (.menu revision tag (cause := cause)) ↔
      b = Service.menuRecord revision tag cause ∧ tag ≠ 0 ∧ revision ≠ 0 ∧ 128 ≤ lim.displayReply) ∧
    (∀ value, Service.decode lim b = .ok (.appearance value) ↔ ∃ bits scale,
      b = Service.appearanceRecord bits scale ∧ bits ≤ 7 ∧ 1 ≤ scale ∧ scale ≤ 512 ∧
        value = Service.appearanceOf bits scale ∧ 128 ≤ lim.displayReply) ∧
    (∀ on, Service.decode lim b = .ok (.fullScreen on) ↔
      b = Service.fullScreenRecord on ∧ 128 ≤ lim.displayReply) ∧
    (Service.decode lim b = .ok .about ↔ b = Service.aboutRecord ∧ 128 ≤ lim.displayReply) ∧
    (∀ input, Service.decode lim b = .ok input → b.size = 128) ∧
    (∀ input (k : UInt32), Service.decode lim b = .ok input → b.extract 0 4 = Framing.tag k →
      k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 23 → (∀ e, input ≠ .event e) ∧ ∀ m, input ≠ .magnify m) ∧
    ∀ (r r' : UInt64) (t t' : UInt32) (c c' : Activation.Cause),
      Service.menuRecord r t c = Service.menuRecord r' t' c' → t ≠ 0 ∧ r ≠ 0 → t' ≠ 0 ∧ r' ≠ 0 →
        r = r' ∧ t = t' ∧ c = c'

/-- PRIMARY SPEC
B-1, B-6, S-7. The action of assistive technology. (1) The bytes that are read as a request are exactly its record,
if it holds the limits of the program and of the project: 24 bytes, for a value also its length and its
text, for a point or a wheel also two coordinates. The writer accepts the same requests. (2) What is
delivered went to the lifetime of the view that got this handle, and that lifetime is the one of now; the
request does not name a tree newer than that of now. (3) An action for a tree that was never published is
an error. One for a handle that no view has is an error if it names the tree of now, and no action if it
names an older one. (4) An older tree is no reason to refuse: if a view still has the handle, the action
has the outcome that it has with the revision of now. So "stale targets are refused" is false. A button
that got another name after the request was sent is pressed (`renamed` in `Tests/Mac/Ax.lean`). -/
def mac_ax_request_checked : Prop :=
  ∀ (lim : Limits),
    (∀ (b : ByteArray) (q : Ax.Request), Ax.Request.decode lim b = .ok q ↔ b = q.record ∧ q.Fits lim) ∧
    (∀ (b : ByteArray) (q : Ax.Request), q.encode lim = .ok b ↔ b = q.record ∧ q.Fits lim) ∧
    (∀ q : Ax.Request, q.record.size = q.size ∧ q.record.extract 0 4 = "LAA1".toUTF8) ∧
    ∀ (σ μ : Type) (s : Ax.Snapshot lim) (rt : Runtime.State σ μ lim) (q : Ax.Request), q.Fits lim →
      (∀ d, s.late rt q.record = .ok (some d) → q.revision ≤ s.revision ∧
        ∃ owner, s.owner? q.handle = some owner ∧
          Lifecycle.owner? rt.host.route.session owner.id = some owner ∧
            ∀ p, d = .message p → p.owner = some owner) ∧
      (s.revision < q.revision → ∃ e, s.late rt q.record = .error e) ∧
      (q.revision = s.revision → s.view? q.handle = none → ∃ e, s.late rt q.record = .error e) ∧
      (q.revision < s.revision → s.view? q.handle = none → s.late rt q.record = .ok none) ∧
      (q.revision ≤ s.revision → (s.view? q.handle).isSome = true →
        s.late rt q.record = some <$> s.receive rt ({q with revision := s.revision} : Ax.Request).record)

/-- PRIMARY SPEC
B-1, B-6, C-1. The loop and the pasteboard. Take a turn that calls the pasteboard. The packet is that of the first
command that waits, made with the time of this turn. (1) An error of the host is the error of the turn. Bytes
beyond the budget of the call, bytes that the slot refuses and an answer to an older call each end the run
with an error. An answer that the slot takes is the only way to go on. (2) Then the slot is the one that the
answer left, the window and the commands that wait are unchanged, a pasted text of the program is one
message at the end of the queue, a text for a field waits with its ticket, and nothing else is delivered. A
failed paste into a field is counted; a failed copy or read of the program is not reported to it. The only
error here is a message for a queue of replies that is full. (3) Every reply that holds the limits fits in
the budget. (4) The call is made whenever the window is open, has the service, the activation lasts and the
slot takes the command. -/
def mac_pasteboard_caller : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (driver : Loop.Observation.Driver ω μ ε ρ τ)
      (s : Loop.State σ μ ε ρ τ lim),
    (∀ (w u : ω) (sample : Instant) (packet : Transfer.Packet) (cap : UInt32) resume send,
      driver.ops.now w = .ok sample u → driver.transfer = some send →
      s.plan sample = .ok (.transfer (.submit packet) cap resume) → (∀ mode, packet.op ≠ .panel mode) →
      ∃ b r tail clock waiting, s.TransferTurn sample b r tail ∧ b.transferClock (s.time sample) = .ok clock ∧
        s.pasteboard.dispatch clock r = .ok (waiting,packet) ∧
        cap = (Service.TransferCall.submit packet).budget lim ∧
        driver.perform s w = match send (.submit packet) cap u with
          | .error e v => .error e v
          | .ok bytes v => .ok (Sum.inr <$>
            if bytes.size > cap.toNat then .error (.protocol "AppKit" "oversized transfer reply")
            else match waiting.receive bytes with
              | .error e => .error e
              | .ok (_,none) => .error (.protocol "AppKit" "missing pasteboard reply")
              | .ok (done,some result) => tail.settled done r result) v) ∧
    (∀ (board : Pasteboard.State μ lim) (r : Commands.Receipt μ ε) (result : Pasteboard.Completion μ),
      (∀ n, s.settled board r result = .ok n → n.pasteboard = board ∧ n.session? = s.session? ∧
        n.transfers = s.transfers ∧
        n.queued = s.queued ++ (match result with | .pasted msg => [msg] | _ => []) ∧
        n.texts = s.texts ++ (match result with | .field ticket text => [(ticket,text)] | _ => []) ∧
        n.stats = match result,r.request.ticket? with
          | .failed,some _ => s.stats.refuse [Loop.noText]
          | _,_ => s.stats) ∧
      ((∃ e, s.settled board r result = .error e) ↔ (∃ msg, result = .pasted msg) ∧
        ¬ (s.queued.length < lim.eventQueue ∧ s.queued.length < Limits.default.eventQueue))) ∧
    (∀ (packet : Transfer.Packet) (reply : Transfer.Reply), (∀ mode, packet.op ≠ .panel mode) →
      reply.op = packet.op → reply.Fits lim →
        reply.record.size ≤ ((Service.TransferCall.submit packet).budget lim).toNat) ∧
    ∀ sample b r tail clock waiting packet, s.TransferTurn sample b r tail → b.services.pasteboard = true →
      (b.runtime.closed || b.runtime.closing) = false → b.transferClock (s.time sample) = .ok clock →
      (∀ token op, r.request = .privileged token op → (clock.ledger.deadline? lim token).isSome = true) →
      s.pasteboard.dispatch clock r = .ok (waiting,packet) →
      ∃ resume, s.plan sample = .ok (.transfer (.submit packet)
        ((Service.TransferCall.submit packet).budget lim) resume)

/-- PRIMARY SPEC
B-1, B-6. The loop and the records that a wait brings, of the services and of assistive technology. Take a wait of
an open window whose time is not over, and a record that is no text of an input method. (1) A record of a
wrong length ends the run with an error: only 128 bytes are right, and with accessibility also an action within
the limit. (2) Any other record that is no notice about files is kept for the window with its bytes as they
are, and the loop goes on exactly if it had gone on without it. (3) When everything before it is done, the next
turn gives the record to the window in one step. An error of that step ends the run. Otherwise the new
window is the result of the step, the record is gone, and all refusals of the step are counted. After merged
input, and before a press that was made too early, the window is one whose secure actions wait again. -/
def mac_record_delivered : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Loop.State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
      (record : ByteArray),
    (∀ t sample ms resume, s.plan t = .ok (.poll ms resume) → s.program = some b →
      s.expired (max (s.time t) sample) = false → Ime.isText record = false →
      let right := record.size ≤ Service.inputLimit lim b.services.accessibility ∧
        (record.size = 128 ∨ (b.services.accessibility = true ∧ Service.isAction record = true))
      (¬ right → resume (some record) sample = .error (.protocol "AppKit" "wrong native event length")) ∧
      (right → (record.size = 128 → Files.notice? lim record = .ok none) →
        (∀ n, resume (some record) sample = .ok n → n.staging = some record) ∧
        (resume (some record) sample).isOk = (resume none sample).isOk)) ∧
    ∀ sample out, s.listens sample b out → s.staging = some record →
      ∃ next, s.plan sample = .ok (.advance next) ∧
        ∃ receiver, (receiver = b ∨
            ((s.merged = true ∨ b.late (.display record) = true) ∧ receiver = b.interrupted)) ∧
          (∀ e, Backend.step receiver (.display record) = .error e → next = .error e) ∧
          ∀ n, next = .ok n → ∃ r, Backend.step receiver (.display record) = .ok r ∧ n.session? = some r ∧
            n.staging = none ∧ s.stats.refused + r.1.refused.length ≤ n.stats.refused

/-- PRIMARY SPEC
B-6, S-7. The window and the records of the services. Take a window whose earlier input is done and a record
without the tag of an action. (1) If the record cannot be read, the step is an error, except for the tags 17, 19, 22 and
23: then it is the ordinary step of the unchanged window with exactly one refusal, which has the reason. (2) The
settings of the system reach a window that asked for them as its next input, and are an error for any other.
(3) About gives its message to the program if the window has one and the queue has room. (4) About without a
message, and a choice without a menu, are one refusal in an ordinary step. (5) Full screen is told to the
program. What a choice does in a window with a menu, also a late one, is `mac_menu_delivered` and
`menu_choice_late`. -/
def mac_service_caller : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Backend.State σ μ ε ρ lim) (b : ByteArray),
    s.drained = true → Service.isAction b = false →
    let step := fun input : HostInput μ ρ => Backend.step s input
    let refusal := fun why => (step .pump).map fun r => (r.1.refusing [why],r.2)
    (∀ e, Service.decode lim b = .error e →
      step (.display b) = if Service.optional b then refusal e else .error e) ∧
    (∀ a, Service.decode lim b = .ok (.appearance a) →
      step (.display b) = if s.services.appearance then step (.appearance a)
        else .error (.protocol "AppKit" "unsolicited appearance")) ∧
    (Service.decode lim b = .ok .about → s.runtime.host.queue.items.size < lim.eventQueue →
      step (.display b) = match s.services.about with
        | some msg => Backend.step (s.hosted (Host.enqueue s.runtime.host [msg]).state) .pump
        | none => refusal (.protocol "AppKit" "unsolicited About")) ∧
    (∀ revision tag cause, Service.decode lim b = .ok (.menu revision tag (cause := cause)) →
      s.services.menu = none → step (.display b) = refusal (.protocol "AppKit" "unsolicited selection")) ∧
    ∀ on, Service.decode lim b = .ok (.fullScreen on) → step (.display b) = s.tell on

/-- PRIMARY SPEC
B-6. The window and an action of assistive technology, where `mac_ax_late` says nothing: a window without
accessibility. Any record with the tag of an action is an error there, whether it can be read or not. -/
def mac_ax_unsolicited : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Backend.State σ μ ε ρ lim) (b : ByteArray),
    s.drained = true → s.services.accessibility = false → Service.isAction b = true →
    Backend.step s (.display b) = .error (.protocol "AppKit" "unsolicited AX action")

/-- PRIMARY SPEC
B-6, C-1. The time of a pasteboard call. This holds only under an assumption about the host, `Timely`: `Ops.now`
reads one clock that does not go back, and a submission returns, with bytes or with an error, at most `D`
nanoseconds after it was made. AppKit gives no such promise: the owner of the pasteboard may deliver its text
late. The loop has no timeout, so without a `D` there is no bound at all. With it, in a run from the start:
(1) The turn is over at most `D` after its sample of the clock, whether the answer is a text, a refusal,
nonsense or an error. (2) A copy is over at most `D` after the deadline that its packet names; it is not
said to be over by the deadline. (3) If the run goes on, the wait is over and exactly one command less waits;
the turn never ends the run without an error. (4) A copy that is refused because the service is off or the
activation is over makes no call at all, is over at the sample of the clock and is counted. (5) No state between
two turns waits for the pasteboard. -/
def mac_transfer_time : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (p : Program σ μ ε ρ) (config : Loop.Config μ lim)
      (mode : Runtime.Mode μ) (services : Service.Config σ μ) (driver : Loop.Observation.Driver ω μ ε ρ τ)
      (s : Loop.State σ μ ε ρ τ lim) (w u : ω) (sample : Instant),
    Loop.Dispatch.Reachable p config mode services s → driver.ops.now w = .ok sample u →
    let after := driver.perform s w
    (∀ (clock : ω → Instant) (D : Duration) packet cap resume send, Loop.Dispatch.Timely driver clock D →
      driver.transfer = some send → s.plan sample = .ok (.transfer (.submit packet) cap resume) →
      (∀ mode, packet.op ≠ .panel mode) →
        sample ≤ clock (Loop.Dispatch.world after) ∧ clock (Loop.Dispatch.world after) ≤ sample + D ∧
        (∀ expires, packet.deadline = some expires → clock (Loop.Dispatch.world after) ≤ expires.toNat + D) ∧
        (∀ stats v, after ≠ .ok (.ok (.inl stats)) v) ∧
        ∀ n v, after = .ok (.ok (.inr n)) v → n.reading = false ∧ ∃ r, s.transfers = r :: n.transfers) ∧
    (∀ b r tail token text permission, s.TransferTurn sample b r tail →
      (b.runtime.closed || b.runtime.closing) = false → b.transferClock (s.time sample) = .ok permission →
      r.request = .privileged token (.clipboardWrite text) →
      b.services.pasteboard = false ∨ permission.ledger.deadline? lim token = none →
        driver.expected s w = none ∧ after = .ok (.ok (.inr (tail.counted
          (if b.services.pasteboard then Cmd.denied else .unsupported "AppKit pasteboard")))) u) ∧
    s.reading = false

/-- PRIMARY SPEC
B-1. The work of reading an answer of the pasteboard is bounded for every sequence of bytes, whether it is accepted or
refused. `decodeW` and `receiveW` are the readers with a count in them, and give the same result or the same error.
One unit is one byte that is looked at or copied, one field, or one check. (1) A reply above a limit of the program or
of the project is refused after two units, before any byte is read; any other costs at most its bytes and 18. (2) With
the check of the encoding and the characters of a text, the slot does at most three units for each byte and 25. What the
application does with the text is not counted. -/
def mac_pasteboard_work : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    ((Transfer.decodeW lim b).result = Transfer.decode lim b ∧ (Transfer.decodeW lim b).cost ≤ b.size + 18 ∧
      (b.size > lim.displayReply ∨ b.size > Limits.default.displayReply → (Transfer.decodeW lim b).cost = 2)) ∧
    ∀ (μ : Type) (s : Pasteboard.State μ lim),
      (s.receiveW b).result = s.receive b ∧ (s.receiveW b).cost ≤ 3*b.size + 25

/-- PRIMARY SPEC
B-1. The work of reading a record of the window (a menu choice, the settings of the system, full screen, About, and
also a pinch and ordinary input) is at most 520 units, for every sequence of bytes, whether it is accepted or refused.
Bytes that are not 128 are refused after one unit. `decodeW` is the reader with a count in it, and gives the same input
or the same error. The units are those of `mac_pasteboard_work`. Building the only valid record of a choice and
comparing it are counted byte by byte. -/
def mac_service_work : Prop :=
  ∀ (lim : Limits) (b : ByteArray), (Service.decodeW lim b).result = Service.decode lim b ∧
    (Service.decodeW lim b).cost ≤ 520 ∧ (b.size ≠ 128 → (Service.decodeW lim b).cost = 1)

/-- PRIMARY SPEC
B-1. The work of reading an action of assistive technology is bounded for every sequence of bytes, whether it is
accepted or refused: an action above a limit of the program or of the project is refused after two units, before any
byte is read, and any other costs at most three units for each byte and 16. `Request.decodeW` is the reader with a count
in it, and gives the same request or the same error. The units are those of `mac_pasteboard_work`; a value is counted
when it is copied, for its encoding and for the search for NUL. The window reads each action twice, once for its
revision and once to deliver it. -/
def mac_ax_request_work : Prop :=
  ∀ (lim : Limits) (b : ByteArray), (Ax.Request.decodeW lim b).result = Ax.Request.decode lim b ∧
    (Ax.Request.decodeW lim b).cost ≤ 3*b.size + 16 ∧
    (b.size > lim.displayReply ∨ b.size > Limits.default.displayReply → (Ax.Request.decodeW lim b).cost = 2)

end LeanGtk.Spec

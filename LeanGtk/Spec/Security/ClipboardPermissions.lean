import LeanGtk.App.HistoryAdmission
import LeanGtk.App.Hello
import LeanGtk.App.Embed
import LeanGtk.Backend.X11.Scoped

/-! # Clipboard reply channels (Plan.md §4.11 C-1, C-5, review/PLAN.md §2b)

A serialized transport returns field text through its occupied slot.
A direct reply is a different host interface. Admission to the field
budget does not itself imply a successful edit.
-/

namespace LeanGtk.Spec
open Windows Windows.Restricted

/-- PRIMARY SPEC
C-1, C-5. At every initialized serialized prefix, including cancellation,
failure, slot release and subsequent budgets, a direct field reply fails.
This holds with the matching ticket and with either window adapter. -/
def serialized_paste_input : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (profile : Option Profile) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    History.Run profile p cfg mode true m entries →
    m.serializeClipboard = true ∧
    ∀ (o : WindowRoster.Owner) (ticket : Nat) (text : String),
      let i : Windows.Input μ ρ := .pasted o ticket text
      (∃ error, Windows.accept m i = .error error) ∧
      (∃ error, History.advance profile p m i mode = .error error) ∧
      ∀ (policy : Profile) (s : Session policy σ μ ε ρ lim), s.machine = m →
        ∃ error, Restricted.step p s i mode = .error error

/-- PRIMARY SPEC
C-5. An idle serialized field slot can be cancelled through either
completion API. Even a supplied ordinary callback message only releases
that slot. Direct replies cannot then revive the ticket. Authorized text
for the same live owner enters the budget once with the slot's own ticket.
Missing permission, stopping and retirement suppress text and free the slot. -/
def serialized_paste_slot : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (s : Session cfg σ μ ε ρ lim)
    (owner : WindowRoster.Owner) (r : Commands.Receipt μ ε) (ticket : Nat)
    (msg : Option μ) (text : String),
    s.machine.serializeClipboard = true → s.machine.busy = false →
    s.machine.clipboard = some (owner,r) → r.request = .fieldPaste ticket →
    let free := {s.machine with clipboard := none}
    (s.completeClipboard owner msg).map Session.machine = .ok free ∧
    (s.completePaste owner none).map Session.machine = .ok free ∧
    (∀ p mode late, ∃ error,
      stepMachine cfg p free (.pasted owner ticket late) mode = .error error) ∧
    (∀ o answer, ∃ error, free.completePaste o answer = .error error) ∧
    (s.completePaste owner (some text)).map Session.machine =
      if Capability.fieldPaste ∈ cfg.policy.grants ∧ s.machine.state.roster.live owner = true ∧
        s.machine.state.stopping = false then
        .ok {free with todo := [(owner,.pasted ticket text)]}
      else .ok free

/-- SECONDARY SPEC
C-5. A live nonserialized host can still answer a field request.
Admission targets only that window with exactly the given ticket and text.
The route subsequently checks the ticket, focus and composition. -/
def direct_paste_admission : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Machine σ μ ε ρ lim)
    (o : WindowRoster.Owner) (ticket : Nat) (text : String),
    m.serializeClipboard = false → m.state.roster.owners ≠ [] → m.state.roster.live o = true →
    Windows.accept m (.pasted o ticket text) = .ok ({m with todo := [(o,.pasted ticket text)]},[])

/-! ## Scoped transfers -/

/-- PRIMARY SPEC
C-1, C-5. In every state that a scoped host can reach from its real start, a
reply ends only the transfer whose typed ID it names.

* While an input is unfinished, and for every ID that is not the one in the
  slot, nothing changes. A late or repeated reply is such a case, also when the
  slot holds a newer transfer or a read has the same number as the write.
* The reply for the slot frees it in every case. The commands that wait keep
  their order, and a read that waits behind a write keeps its grant.
* A delivery answers a read that was submitted once and is authorized at the
  time of the reply. The text has exactly the received bytes, and it goes to the
  field with that ticket or to the callback that the host registered at launch.
* A confirmation belongs to a write that was submitted once and is authorized.
* After a revocation, an expiry, a lost focus or a closed window the reply is
  refused and queues no input. The whole state is that of a cancelled transfer.
* A reply adds no submission. -/
def scoped_reply : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (policy : Profile) (p : Program σ μ ε ρ)
    (rc : Runtime.Config μ lim) (config : Scoped.Config μ) (mode : Runtime.Mode μ)
    (s next : Scoped.Session policy σ μ ε ρ lim) reads writes now id terminal reply,
    Scoped.Session.Reached policy p rc config mode s reads writes →
    s.complete now id terminal = (next,reply) →
    Scoped.Session.Reached policy p rc config mode next reads writes ∧
    (s.machine.busy = true → reply = .busy ∧ next = s) ∧
    (s.machine.busy = false → s.current.map Scoped.identity ≠ some id →
      reply = .stale ∧ next = s) ∧
    (s.machine.busy = false → ∀ c, s.current = some c → Scoped.identity c = id →
      next.current = none ∧ next.machine.clipboard = none ∧
      next.machine.waiting = s.machine.waiting ∧
      (∀ serial, id = .write serial → next.reserved = s.reserved) ∧
      (reply = .delivered ∨ next.machine.todo = []) ∧
      (¬ s.Authorized now c → reply = .refused ∧ next = s.retire id)) ∧
    (reply = .delivered → ∃ (c : Clipboard.Permissions.Candidate) (payload : Clipboard.Payload lim),
      id = .read c.serial ∧ s.current = some c ∧ c ∈ reads ∧ s.Authorized now c ∧
      (∃ index, s.position c = some (index+1)) ∧ terminal = .received payload.bytes ∧
      ((∃ q, c.operation = .field q ∧
          next.machine.todo = [(c.target.window,.pasted q.ticket payload.text)]) ∨
       (∃ r, config.recipient = some r ∧ c.target = r.target ∧ c.operation = .application r.id ∧
          next.machine.todo = [(c.target.window,.retry [⟨r.receive payload.text,none,none⟩])]))) ∧
    (reply = .written → ∃ (c : Clipboard.Permissions.Candidate) (token : UserActivation)
      (bytes : ByteArray), id = .write c.serial ∧ s.current = some c ∧ c ∈ writes ∧
      s.Authorized now c ∧ (∃ index, s.position c = some (index+1)) ∧ terminal = .written ∧
      c.operation = .write token bytes ∧ next.machine.todo = [])

/-- SECONDARY SPEC
C-5. A permitted transfer succeeds: after its submission, and as long as it is
authorized, a field read delivers any valid text within the limit, and a write
is confirmed. -/
def scoped_reply_ready : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (policy : Profile)
    (s : Scoped.Session policy σ μ ε ρ lim) now c index,
    s.Authorized now c → s.position c = some (index+1) →
    (∀ q (payload : Clipboard.Payload lim), c.operation = .field q →
      (s.complete now (Scoped.identity c) (.received payload.bytes)).2 = .delivered) ∧
    (∀ token bytes, c.operation = .write token bytes →
      (s.complete now (Scoped.identity c) .written).2 = .written)

/-! ## Scoped transfers on an X11 connection -/

open X11.Multi (State Batch iteration)
open X11.Multi.ScopedSlot (Launch Live Tied Crossed Log)
open Clipboard.Permissions (Candidate)

/-- PRIMARY SPEC
C-1, C-5. At every point of every turn of a connection that started scoped, there is an exact log of
the transfers that were handed to the wire. While a transfer waits for its result, the wire tag and
the stored typed ID name the same entry, which is the submitted grant in the slot. If the wire has a
command in progress, it is that of this grant: its window, its tag and, for a write, its bytes. -/
def scoped_transport : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (b : Batch σ μ ε ρ lim), Live k b →
    ∃ log : Log, Tied k b.1 log ∧
      (b.1.awaiting = true → ∀ rt, b.1.runtime = some rt → ∃ c, (b.1.selectionTag,c) ∈ log ∧
        b.1.transfer? = some (Scoped.identity c) ∧ Scoped.Submitted k.profile rt c ∧
        ∀ wire x, b.1.session = some wire → wire.selections.occupant? = some x →
          x.1 = c.target.window ∧ x.2.1 = b.1.selectionTag ∧
          ∀ payload, x.2.2.2 = some payload → ∃ token, c.operation = .write token payload.bytes)

/-- PRIMARY SPEC
C-1, C-5. What one step of the backend can do to the transfers of a scoped connection (`Crossed`).
A transfer is handed to a free wire only in the scoped branch, with a grant that is authorized at
that moment. With an occupied wire the grant is checked again and waits under the same ID. A result
ends exactly the grant that is logged under the tag of the result. No other step starts a transfer. -/
def scoped_crossing : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (b : Batch σ μ ε ρ lim) r log,
    Live k b → Tied k b.1 log → iteration b = .ok r →
    ∃ log', Tied k r.value.1 log' ∧ log <+: log' ∧
      ((¬ b.1.granting ∧ log' = log ∧ (r.value.1.awaiting = true → b.1.awaiting = true)) ∨
        Crossed k b.1 log r.value.1 log')

/-- SECONDARY SPEC
C-5. A permitted transfer is sent. While the wire is occupied the grant keeps its place, and with a
free wire that accepts the command it is submitted in one step under the current tag. -/
def scoped_transport_ready : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) (log : Log)
    wire rt (held bound : Scoped.Session k.profile σ μ ε ρ lim) (c : Candidate),
    Tied k s log → s.awaiting = false → s.session = some wire → s.runtime = some rt →
    Scoped.unpack? k.profile rt = some held →
    held.prepare (s.now-s.epoch) = (bound,.selected c) → bound.Authorized (s.now-s.epoch) c →
    bound.position c = some 0 →
    bound.handoff (s.now-s.epoch) c (.start false) = (bound,.stalled) ∧
    (wire.selections.available = true →
      (∀ (m : Machine σ μ ε ρ lim) r, m.clipboard = some (c.target.window,r) → m.state = rt.state →
        rt.clipboard = some (c.target.window,r) → ∃ w, s.submit wire m c.target.window r = .ok w) →
      ∃ t, s.grant = .ok (t,{}) ∧ t.awaiting = true ∧ t.transfer? = some (Scoped.identity c) ∧
        t.selectionTag = s.selectionTag)

/-- PRIMARY SPEC
C-1, C-5. What the clipboard slot, the start of a transfer and its end enforce, in every successful
step at every point of every turn of a connection that started scoped.

* **Start.** If a transfer starts, then the wire was free, the command in the slot was that of a
  grant that was authorized at this moment, and its class is in the profile. `beginSelection` got
  the window of the grant and the current tag, and accepted. The log has the grant under this tag.
* **Backpressure.** While the wire is occupied nothing starts. The waiting grant is checked again.
  Either it is still authorized, and then the slot, the wire and the tag stay as they are, or it is
  refused, and its tag is used up.
* **End.** A result ends the one transfer that the log has under the tag of the result, by the typed
  ID that was stored at its start. That is so however often the slot was used before: every other
  entry has another tag and another ID, and a result with another tag or owner makes the step fail.
  Text arrives only for a grant that is still authorized, only as the bytes of this result, and only
  at the field or callback of this grant. The application goes on from just that machine. After a
  revocation it goes on from the machine of a cancelled transfer. -/
def scoped_enforced : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (b : Batch σ μ ε ρ lim) r,
    Live k b → iteration b = .ok r →
    let s := b.1
    let t := r.value.1
    let now := s.now-s.epoch
    ∃ log : Log, Tied k s log ∧
      (s.awaiting = false → t.awaiting = true →
        ∃ wire w m c receipt cap, ∃ held bound : Scoped.Session k.profile σ μ ε ρ lim,
          s.session = some wire ∧ wire.selections.available = true ∧
          s.runtime.bind (·.clipboard) = some (c.target.window,receipt) ∧
          Scoped.matchesSlot c receipt = true ∧
          s.runtime.bind (Scoped.unpack? k.profile) = some held ∧
          held.prepare now = (bound,.selected c) ∧ bound.Authorized now c ∧
          Capability.receipt receipt = some cap ∧ cap ∈ k.profile.policy.grants ∧
          X11.Multi.beginSelection wire m c.target.window receipt s.selectionTag now = .ok w ∧
          t.session = some w ∧ t.runtime = some m ∧ Scoped.Submitted k.profile m c ∧
          t.selectionTag = s.selectionTag ∧ t.transfer? = some (Scoped.identity c) ∧
          Tied k t (log ++ [(s.selectionTag,c)])) ∧
      (s.awaiting = false → ∀ wire, s.session = some wire → wire.selections.available = false →
        t.awaiting = false ∧ Tied k t log ∧ (s.granting →
          t.selectionTag = s.selectionTag+1 ∨
          t.selectionTag = s.selectionTag ∧ t.session = s.session ∧
            t.runtime.bind (·.clipboard) = s.runtime.bind (·.clipboard) ∧
            ∃ c, ∃ bound again : Scoped.Session k.profile σ μ ε ρ lim, bound.Authorized now c ∧
              t.runtime = some bound.pack ∧ Scoped.unpack? k.profile bound.pack = some again ∧
              again.current = some c)) ∧
      (s.awaiting = true → s.granting →
        ∃ wire w answer c reply, ∃ held next : Scoped.Session k.profile σ μ ε ρ lim,
          s.session = some wire ∧ wire.takeSelection = some (answer,w) ∧
          answer.tag = s.selectionTag ∧ answer.owner = c.target.window ∧ (answer.tag,c) ∈ log ∧
          (∀ x ∈ log, x ≠ (answer.tag,c) →
            x.1 ≠ answer.tag ∧ Scoped.identity x.2 ≠ Scoped.identity c) ∧
          s.transfer? = some (Scoped.identity c) ∧
          s.runtime.bind (Scoped.unpack? k.profile) = some held ∧
          held.complete now (Scoped.identity c) (X11.Multi.terminal answer.result) = (next,reply) ∧
          X11.Multi.ScopedSlot.Onward k next.pack t ∧
          t.awaiting = false ∧ t.selectionTag = s.selectionTag+1 ∧ Tied k t log ∧
          (¬ held.Authorized now c → reply = .refused ∧ next = held.retire (Scoped.identity c)) ∧
          (reply = .refused → next.machine.todo = []) ∧
          (reply = .written → next.machine.todo = [] ∧ held.Authorized now c ∧
            answer.result = .ok .owned) ∧
          (reply = .delivered → held.Authorized now c ∧
            ∃ got payload : Clipboard.Payload lim, answer.result = .ok (.text got) ∧
              payload.bytes = got.bytes ∧
              ((∃ q, c.operation = .field q ∧
                  next.machine.todo = [(c.target.window,.pasted q.ticket payload.text)]) ∨
               (∃ to, k.config.recipient = some to ∧ c.target = to.target ∧
                  c.operation = .application to.id ∧ next.machine.todo =
                    [(c.target.window,.retry [⟨to.receive payload.text,none,none⟩])]))) ∧
          (reply = .delivered ∨ reply = .written ∨ reply = .refused))

/-! ## The restricted launch -/

open X11.Multi (startProfile startRestricted Turns Before Authority.Slot Authority.Report
  Authority.BatchAllowed)

/-- PRIMARY SPEC
C-0, C-1. The restricted X11 launch keeps to its profile, also where every transfer has its own
grant. The host may set its pacing switches first, and then any turns run.

* The launch itself reports nothing. Every later report, and the slot, has only requests of granted
  classes, at every point of every turn, also in a turn that fails later.
* A transfer in progress belongs to a granted clipboard class. So a program without these classes
  never has one, and the backend refuses to submit any command for it.
* The class-only launch is the one that `profile_handoff_allowed` is about. -/
def scoped_launch : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ lim)
    (name data : ByteArray) (now : Instant),
    startProfile k.profile .classOnly k.program cfg name data k.mode now =
      startRestricted k.profile k.program cfg name data k.mode now ∧
    ∀ (s : State σ μ ε ρ lim) out,
      startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now = .ok (s,out) →
      out.outputs = #[] ∧
      ∀ shared paced latched reports t,
        Turns (((s.share shared).pace paced).latch latched) reports t →
        t.profile? = some k.profile ∧ Authority.Slot k.profile t ∧
        (∀ a ∈ reports, Authority.Report k.profile a) ∧
        ∀ i b, Before t i b → Authority.BatchAllowed k.profile b ∧
          (b.1.awaiting = true → ∃ rt o r cap, b.1.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
            Capability.receipt r = some cap ∧ cap ∈ k.profile.policy.grants ∧
            cap ∈ [Capability.clipboardRead,.clipboardWrite,.fieldPaste]) ∧
          ((∀ cap ∈ [Capability.clipboardRead,.clipboardWrite,.fieldPaste],
              cap ∉ k.profile.policy.grants) →
            b.1.awaiting = false ∧ ∀ wire rt o r w, b.1.submit wire rt o r ≠ .ok w)

/-- PRIMARY SPEC
C-1. A scoped budget keeps the protected order of the class-only budget. After the input, the same
code drains the commands and publishes, for the profile without the two read classes, so that
everything proved about it holds here too (`Scheduled`). One action comes last. It leaves the
commands and inputs that wait. It puts a read in the slot only if the slot is empty and no command
waits, and only the read that the host reserved. The report gets at most one refusal more, for the
window of that read. -/
def scoped_commands : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (policy : Profile) (p : Program σ μ ε ρ)
    (s : Scoped.Session policy σ μ ε ρ lim) (mode : Runtime.Mode μ),
    ∃ staged portion r, Scoped.stageInput s p mode = (staged,portion) ∧
      r = History.afterStage (some (Scoped.commands policy)) mode p (staged.machine,portion) ∧
      History.Scheduled
        (History.beforeOutput (some (Scoped.commands policy)) mode p (staged.machine,portion)) r ∧
      let done := Scoped.resume p s mode
      done.1.machine.waiting = r.1.waiting ∧ done.1.machine.todo = r.1.todo ∧
      (done.1.machine.clipboard = r.1.clipboard ∨
        r.1.clipboard = none ∧ r.1.waiting = [] ∧ ∃ c receipt, staged.reserved = some c ∧
          done.1.machine.clipboard = some (c.target.window,receipt)) ∧
      (done.2 = r.2 ∨ ∃ c, staged.reserved = some c ∧ ∃ cap,
        done.2 = {r.2 with records := r.2.records.push (c.target.window,denial (reason cap))})

/-- SECONDARY SPEC
C-0. The restricted greeting starts with the standard access of its profile, which has no read at
all. It sends the 12-byte setup of the anonymous connection, and its first turn succeeds under every
pacing setting of the host. -/
def scoped_hello_startup : Prop :=
  ∀ (fonts : LayoutFonts .default) (paced latched : Bool),
    let cfg : X11.Backend.Config (Update Bool) .default :=
      {startup := {title := "",size := ⟨320,240⟩,xsettings := true,xkb := true},fonts}
    (Scoped.Config.standard (μ := Update Bool) Hello.profile).reads = .deny ∧
    ∃ s out t next,
      startProfile Hello.profile (.scoped (.standard Hello.profile)) Hello.program cfg {} {}
        .ordinary 0 = .ok (s,out) ∧
      out.display.size = 12 ∧ out.outputs = #[] ∧
      X11.Multi.step (((s.share false).pace paced).latch latched) .pump = .ok (t,next) ∧
      t.profile? = some Hello.profile ∧ t.runtime = none ∧ next.readLimit > 0

/-! ## The whole run of the host -/

section ScopedHost

open Driver Driver.XHost Driver.Posix

/-- PRIMARY SPEC
C-1, C-5. After any returning turns of the host from a real scoped start, however often the
clipboard slot was used again, one log has the wire tag and the grant of every transfer that was
handed to the wire, in order.

* Later turns only append to the log.
* No tag and no typed ID is in it twice, so each of the two names one transfer, with its window, its
  gesture and, for a write, its bytes.
* The log is that of the application: its submitted reads and writes are those of a run of the
  scoped session from its real start.
* A transfer in progress is the entry with the current tag, its typed ID is the stored one, and it
  is the submitted grant in the slot. The wire works on nothing else.
* With no transfer in progress no ID is stored, and the current tag is new. -/
def scoped_history : Prop :=
  ∀ (β σ μ ε ρ : Type) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ .default) name data now s out
      (shared paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop (earlier current : Batch β σ μ ε ρ),
    startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now = .ok (s,out) →
    Batch.Reached stop ⟨loop,((s.share shared).pace paced).latch latched,out⟩ earlier →
    Batch.Reached stop earlier current →
    ∃ before log : Log, Tied k earlier.display before ∧ Tied k current.display log ∧ before <+: log ∧
      (∀ x ∈ log, ∀ y ∈ log, (x.1 = y.1 → x = y) ∧ (Scoped.identity x.2 = Scoped.identity y.2 → x = y)) ∧
      (∀ rt, current.display.runtime = some rt →
        ∃ rc, Scoped.Stored k.profile k.program rc k.config k.mode rt log.reads log.writes) ∧
      (current.display.awaiting = true → ∃ rt c, current.display.runtime = some rt ∧
        (current.display.selectionTag,c) ∈ log ∧
        current.display.transfer? = some (Scoped.identity c) ∧ Scoped.Submitted k.profile rt c ∧
        ∀ wire x, current.display.session = some wire → wire.selections.occupant? = some x →
          x.1 = c.target.window ∧ x.2.1 = current.display.selectionTag ∧
          ∀ payload, x.2.2.2 = some payload → ∃ token, c.operation = .write token payload.bytes) ∧
      (current.display.awaiting = false → current.display.transfer? = none ∧
        ∀ x ∈ log, x.1 < current.display.selectionTag)

/-- PRIMARY SPEC
C-0, C-1. The first byte of a scoped clipboard write. `x11_claim_write_history` is about the other
launches, and this is the same for a scoped one. A batch that sets the owner of the clipboard ends
with that one request, and:

* A write that reports a count either stops before the request or comes from the guarded writer.
* At the first byte every report, also one of zero bytes, has its own sample of the clock, which the
  current grant permits (`Granted`): its bytes, its live window, its gesture within the deadline.
* When bytes of the request are already sent, an earlier turn of the same batch had such an approved
  report of more than zero bytes at the first byte.
* A request that was replaced came from a denied sample, and its bytes were never sent. -/
def scoped_first_byte : Prop :=
  ∀ (β σ μ ε ρ : Type) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ .default) name data now s out
      (shared paced latched : Bool) (loop : Loop.State β σ μ ε ρ) stop (current : Batch β σ μ ε ρ),
    startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now = .ok (s,out) →
    let initial : Batch β σ μ ε ρ := ⟨loop,((s.share shared).pace paced).latch latched,out⟩
    Batch.Reached stop initial current →
    ∃ log : Log, Tied k current.display log ∧
      (∀ f, current.out.claim = some f →
        let Report := WriteReport (current.packet f) (current.loop.off-f.offset)
          (current.display.permitClaim f)
        f.offset < current.out.display.size ∧
        (∃ caps window selection time,
          (X11.Wire.WindowRequest.setSelectionOwner window selection time).encode .default caps =
            .ok (current.packet f)) ∧
        (∀ n, current.loop.off < current.out.display.size → current.Wrote n →
          current.loop.off < f.offset ∧ current.loop.off + n ≤ f.offset ∨
          f.offset ≤ current.loop.off ∧ ∃ r : Report, r.count = n) ∧
        (current.loop.off = f.offset → ∀ r : Report, ∃ sample, r.sample = some sample ∧
          Batch.Granted k log current f sample) ∧
        (f.offset < current.loop.off → ∃ start, Batch.Begins stop initial current start f ∧
          ∃ sample count, 0 < count ∧ f.offset + count ≤ current.loop.off ∧
            Batch.Granted k log start f sample)) ∧
      ∀ serial, current.out.withdrawn = some serial →
        ∃ start f sample, Batch.Reached stop initial start ∧ start.out.claim = some f ∧
          f.serial = serial ∧ start.loop.off = f.offset ∧
          start.display.permitClaim f sample = false ∧ current.display = start.display ∧
          current.out = start.out.withdraw f ∧ current.out.claim = none ∧
          current.out.display.size = start.out.display.size ∧
          current.out.display.extract 0 f.offset = start.out.display.extract 0 f.offset

end ScopedHost

/-- PRIMARY SPEC
C-1. The embedding interface has no restricted mode, and says so. With any profile, program, model and
commands the restricted start is an error: there is no session, no picture and no operation for the
host. The second clause is the reason. An ordinary session without unfinished work takes any message as the
answer to a clipboard read, also if nobody asked for one, and gives it to the program. -/
def embed_restricted_refused : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits),
    (∀ (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) model commands,
      ∃ why, Embed.startRestricted profile p cfg model commands = .error (.unsupported why)) ∧
    ∀ (s : Embed.Session σ μ ε ρ lim) (m : μ), s.more = false →
      s.select (.clipboardReply m) = .ok (.retry [{message := m}]) ∧
      ∃ next batch, s.step (.clipboardReply m) = .ok (next,batch)

/-! ## The three targets of review/PLAN.md §2 -/

section Targets

open X11.Multi (Opened)

/-- PRIMARY SPEC
C-1, C-5, B-7, X-6. What stands behind a read of the clipboard on X11, at the step that hands it to
the wire. The step is at any point of any turn after a real start, also of a turn that fails later.

* **Scoped launch**, the default of a restricted application. The read has a grant, and `turn` is the
  one budget in the history of the application that asked for it: the paste key was pressed in the
  window that the grant names, in the text field that it names or for the callback that the host
  registered (`Asked`). The host has no other pending read. The deadline is not over, the window is
  live and the class is in the profile. The log has the grant as its new entry, and no older entry has
  its tag or its ID (`ScopedTrail.Read`).
* **Ordinary and class-only launch.** There are no grants. The paste of a text field has a ticket, and
  `turn` is the one budget that asked for it: the paste key was pressed in that window, in a text field
  without an open composition (`Pressed`). A read that the program asks for itself has no gesture. In a
  class-only launch its class is in the profile, and that is all that permits it. In an ordinary launch
  nothing restricts it.

The other adapters refuse the restricted mode. For their ordinary runs this is not proved: `wayland_paste_history` leads a read
back to a request of the application, but not to the key, and `mac_transfer_history` and
`win_transfer_history` are about privileged commands and not about reads. -/
def read_has_grant : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ lim) name data now
      first out (shared paced latched : Bool) reports (s : State σ μ ε ρ lim) i
      (b : Batch σ μ ε ρ lim) r x,
    startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now = .ok (first,out) →
    Turns (((first.share shared).pace paced).latch latched) reports s → Before s i b →
    iteration b = .ok r → b.1.awaiting = false → r.value.1.awaiting = true →
    b.1.runtime.bind (·.clipboard) = some x →
    ((∃ ticket, x.2.request = .fieldPaste ticket) ∨ ∃ f, x.2.request = .clipboardRead f) →
    ∃ log entries c deadline turn, Tied k b.1 log ∧
      Scoped.budgetEvents entries =
        reports.flatMap (·.events) ++ b.2.2.1.toList.flatMap (·.events) ∧
      X11.Multi.ScopedTrail.Read k b.1 r.value.1 log entries c deadline turn ∧
      ∀ other, Scoped.Asked k.config entries c deadline other → other = turn) ∧
  (∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ lim) name data now profile ime first out
      (requested available paced latched : Bool) seen edges (s : State σ μ ε ρ lim) i
      (b : Batch σ μ ε ρ lim) r owner receipt,
    Opened p cfg name data mode now profile ime first out →
    let initial := ((first.share (if profile.isSome then false else requested && available)).pace
      paced).latch latched
    X11.Multi.Installation.Execution initial seen edges s → Before s i b →
    iteration b = .ok r → b.1.awaiting = false → r.value.1.awaiting = true →
    b.1.runtime.bind (·.clipboard) = some (owner,receipt) →
    ((∃ ticket, receipt.request = .fieldPaste ticket) ∨ ∃ f, receipt.request = .clipboardRead f) →
    ∃ before done entries, X11.Multi.Iteration.Path profile p mode initial seen edges s before done ∧
      done <+: entries ∧ X11.Multi.SlotTransfer.Read profile p mode b.1 r.value.1 entries owner receipt)

open X11.Multi (Admitted) in
open X11.Multi.Installation (Execution) in
open X11.Multi.Iteration (initialBatch) in
open X11.Multi.ScopedCount (handed delivered) in
/-- PRIMARY SPEC
C-1, C-5. Every transfer of a scoped launch happens at most once. `edges` is each step of the backend
since the real start, in order, up to any point of any turn, also of a turn that fails later. `handed`
is the ID that a step gave to the wire, and `delivered` is the ID whose text a step gave to the
application.

* **Count.** No ID is handed over twice. The deliveries are some of the handovers, in the same order.
  So each ID has at most one of both, and a delivery only after its handover. The clipboard slot can be
  used again any number of times in between.
* **Continuation.** While a transfer goes on, each step keeps its tag and its ID. Such a step is no
  handover, whatever the wire does for the transfer.
* **Late and repeated replies.** Take any transfer that was ever handed over, and any session state
  that does not have it in the slot, also one with a newer transfer there. A reply under the old ID
  delivers nothing and confirms nothing. If the slot has no transfer with this ID, nothing changes. -/
def read_at_most_once : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (cfg : X11.Backend.Config μ lim) name data now
      first out (shared paced latched : Bool) seen before more (s a : State σ μ ε ρ lim) i n
      (b : Batch σ μ ε ρ lim),
    startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now = .ok (first,out) →
    Execution (((first.share shared).pace paced).latch latched) seen before s → Admitted s i a →
    X11.Multi.Iterations n (initialBatch a) more b →
    let edges := before ++ more
    (edges.filterMap handed).Nodup ∧
    (edges.filterMap (delivered k)).Sublist (edges.filterMap handed) ∧
    (∀ r, iteration b = .ok r → b.1.awaiting = true → r.value.1.awaiting = true →
      handed (b,r) = none ∧ r.value.1.transfer? = b.1.transfer? ∧
        r.value.1.selectionTag = b.1.selectionTag) ∧
    ∃ log, Tied k b.1 log ∧ (∀ id ∈ edges.filterMap handed, ∃ x ∈ log, Scoped.identity x.2 = id) ∧
      ∀ x ∈ log, ∀ (held next : Scoped.Session k.profile σ μ ε ρ lim) at_ terminal reply,
        b.1.runtime.bind (Scoped.unpack? k.profile) = some held → held.current ≠ some x.2 →
        held.complete at_ (Scoped.identity x.2) terminal = (next,reply) →
        reply ≠ .delivered ∧ reply ≠ .written ∧
          (held.current.map Scoped.identity ≠ some (Scoped.identity x.2) → next = held)

/-- SECONDARY SPEC
C-5. A granted read is delivered. At any point of a scoped connection, if the wire has the text for the
read in progress and its grant is still authorized, then the step that takes the result delivers it, for
a text field and for the callback of the host. `scoped_transport_ready` is the same for the handover. -/
def granted_read_delivered : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (k : Launch σ μ ε ρ) (b : Batch σ μ ε ρ lim) r wire answer w text
      (held : Scoped.Session k.profile σ μ ε ρ lim) c serial,
    Live k b → b.1.granting → b.1.awaiting = true → iteration b = .ok r →
    b.1.session = some wire → wire.takeSelection = some (answer,w) → answer.result = .ok (.text text) →
    b.1.runtime.bind (Scoped.unpack? k.profile) = some held → held.Authorized (b.1.now-b.1.epoch) c →
    Scoped.identity c = .read serial →
    X11.Multi.ScopedCount.delivered k (b,r) = some (.read serial)

end Targets

end LeanGtk.Spec

import LeanGtk.App.HistoryAdmission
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

end LeanGtk.Spec

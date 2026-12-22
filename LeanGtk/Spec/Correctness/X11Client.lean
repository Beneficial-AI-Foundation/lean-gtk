import LeanGtk.Backend.X11.Client

/-! # Byte-stream X11 connection contracts (Plan.md §4.10 B-3, B-4, B-5) -/

namespace LeanGtk.Spec
open Bytes X11 X11.Client

/-- PRIMARY SPEC
B-3, B-4 and B-5. A committed write puts the guarded bytes, the absolute
serial, the pending reply and the lifetime transition on the same connection.
A forced synchronization packet never publishes a tentative allocation. -/
def x11_client_write : Prop :=
  ∀ (lim : Limits) (s : State lim) op auth tag w, s.issue op auth tag = .ok (some w) →
    s.closed = false ∧ w.state.info = s.info ∧ w.state.closed = false ∧
    w.out.sent.serial = s.seq.next ∧ w.state.seq.count < 65536 ∧
    w.state.seq.count ≤ lim.eventQueue ∧
    w.state.seq.pending = s.seq.pending ++ [w.out.sent.entry] ∧
    w.state.seq.locked = w.retry ∧ s.ids.Trace w.state.ids ∧
    Resources.encoded lim s.caps w.out.op = .ok w.bytes ∧
    (if w.retry then w.created = none ∧ w.state.ids = s.ids ∧
      w.out.op = .window .getInputFocus
    else Resources.Checked s.info s.ids s.seq.next auth w.out.toPrepared)

/-- The one outstanding request that can produce this decoded response. -/
def X11Matched {lim : Limits} (s : State lim) (r : Reader) (t : State lim)
    (d : Sequence.Delivery) (next : Reader) : Prop :=
  Sequence.Matched s.seq d.response.sequence d.entry t.seq ∧ d.Valid lim r next ∧
  t.ids = s.ids.acknowledge t.seq.acknowledged ∧
  (∀ err, d.response = .error err → t.closed = true) ∧
  ∀ n : Nat, s.seq.acknowledged < n → n < s.seq.next →
    (n.toUInt16 = d.response.sequence ↔ n = t.seq.acknowledged)

/-- PRIMARY SPEC
B-3. A partial stream asks for a bounded positive byte count. Every complete
read consumes one bounded packet. Only a uniquely matched reply or error
advances the acknowledgment used to release IDs. -/
def x11_client_read : Prop :=
  ∀ (lim : Limits) (s : State lim) r p, s.receive r = .ok p →
    s.closed = false ∧
    match p with
    | .need n => 0 < n ∧ r.remaining + n ≤ lim.displayReply
    | .ready t msg next =>
      (∃ size, r.Step size next ∧ 32 ≤ size ∧ size ≤ lim.displayReply) ∧
      s.ids.Trace t.ids ∧
      match msg with
      | .response d => X11Matched s r t d next
      | _ => t.seq = s.seq ∧ t.ids = s.ids ∧
        ∃ e, Wire.ServerEvent.read lim r = .ok (e,next) ∧ msg = s.route e

/-- PRIMARY SPEC
B-5. The event delivered to a window matches the exact generation, subject
ID and in-window wire serial. The receive cannot revive a retired generation. -/
def x11_client_event : Prop :=
  ∀ (lim : Limits) (s t : State lim) r next h n e,
    s.receive r = .ok (.ready t (.window h n e) next) →
    Wire.ServerEvent.read lim r = .ok (e,next) ∧ windowId e.data = some h.id ∧
    s.seq.acknowledged ≤ n ∧ n < s.seq.next ∧ e.sequence = some n.toUInt16 ∧
    t.ids.Live h ∧ h.kind = .window ∧ h.birth ≤ n

/-- SECONDARY SPEC
B-3, B-4, B-5, B-7. Each peer submission names exactly the next typed action
for a server-supplied address outside the local grant, or a forced barrier.
It preserves the ID table and appends one correlated entry within budget. -/
def x11_selection_write : Prop :=
  ∀ (lim : Limits) (s : State lim) tag w, s.issueSelection tag = .ok (some w) →
    s.closed = false ∧ w.state.ids = s.ids ∧ w.sent.serial = s.seq.next ∧
    w.state.seq.count < 65536 ∧ w.state.seq.count ≤ lim.eventQueue ∧
    w.state.seq.pending = s.seq.pending ++ [w.sent.entry] ∧
    w.state.seq.locked = w.sent.entry.sync ∧
    ∃ step, s.peers.step? s.seq.next = some step ∧
      s.ids.grant.accepts step.address.peer = false ∧
      (step.action.cleanup = true ∨ s.ids.Live step.address.owner) ∧
      (if w.sent.entry.sync then
        w.state.peers = s.peers ∧
        Wire.WindowRequest.getInputFocus.encode lim s.caps = .ok w.sent.bytes
       else w.state.peers = step.after ∧
        Resources.encoded lim s.caps (step.action.operation step.address) = .ok w.sent.bytes)

/-- SECONDARY SPEC
B-3, B-4, B-5, C-4. Every XDND probe or reply is the next fixed operation
of a decoded foreign Enter on a still-live target, or a forced barrier.
Neither grants resources. Both share the bounded sequence queue. -/
def x11_xdnd_write : Prop :=
  ∀ (lim : Limits) (s : State lim) tag w, s.issueXdnd tag = .ok (some w) →
    s.closed = false ∧ w.state.ids = s.ids ∧ w.sent.serial = s.seq.next ∧
    w.state.seq.count < 65536 ∧ w.state.seq.count ≤ lim.eventQueue ∧
    w.state.seq.pending = s.seq.pending ++ [w.sent.entry] ∧
    w.state.seq.locked = w.sent.entry.sync ∧
    ∃ step, s.xdnd.step? s.seq.next = some step ∧
      s.ids.grant.accepts step.address.source = false ∧ s.ids.Live step.address.window ∧
      (if w.sent.entry.sync then
        w.state.xdnd = s.xdnd ∧
        Wire.WindowRequest.getInputFocus.encode lim s.caps = .ok w.sent.bytes
       else w.state.xdnd = step.after ∧
         Resources.encoded lim s.caps (step.action.operation step.address s.choice.screen.root) =
           .ok w.sent.bytes)

/-- A history of actual writes and successful packet deliveries on one connection. -/
inductive X11History {lim : Limits} : State lim → State lim → Prop
  | start (s) : X11History s s
  | send {s t op auth tag} {w : Write lim} (prev : X11History s t)
      (ok : t.issue op auth tag = .ok (some w)) : X11History s w.state
  | read {s t u r msg next} (prev : X11History s t)
      (ok : t.receive r = .ok (.ready u msg next)) : X11History s u
  | selection {s t tag} {w : SelectionWrite lim} (prev : X11History s t)
      (ok : t.issueSelection tag = .ok (some w)) : X11History s w.state
  | xdnd {s t tag} {w : XdndWrite lim} (prev : X11History s t)
      (ok : t.issueXdnd tag = .ok (some w)) : X11History s w.state
  | driveXdnd {μ : Type} {s t u} {ctx : Xdnd.Context μ lim} {toPoint cmd delivery}
      (prev : X11History s t)
      (ok : t.driveXdnd ctx toPoint cmd = some (u,delivery)) : X11History s u
  | cancelXdnd {s t} (prev : X11History s t) : X11History s t.cancelXdnd
  | answer {s t u owner board} (prev : X11History s t)
      (ok : t.answerSelection owner board = .ok u) : X11History s u
  | cancel {s t} (prev : X11History s t) : X11History s t.cancelSelection

/-- PRIMARY SPEC
B-4 and B-5. Across real client histories, an outstanding ID cannot be
allocated and a retired handle cannot authorize a subsequent operation. -/
def x11_client_lifetime : Prop :=
  ∀ (lim : Limits) (s t : State lim) op auth tag w, X11History s t →
    t.issue op auth tag = .ok (some w) → w.retry = false →
    (∀ h, s.ids.Dead h → h ∉ auth) ∧
    (∀ id n h, s.ids.Held id n → t.ids.acknowledged < n → w.created = some h → h.id ≠ id)

end LeanGtk.Spec

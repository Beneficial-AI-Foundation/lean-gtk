import LeanGtk.Backend.Mac.Pasteboard
import LeanGtk.Backend.Mac.Service
import LeanGtk.Backend.Mac.Ax

/-! # The readers of the macOS transfers (Plan.md §4.8 C-1, §4.10 B-1, B-6; docs/readers-mac.md)

Three formats come from the shim: the reply to a pasteboard call (`LPB1`), the records of the services (tags
18 to 21) and the action of assistive technology (`LAA1`). For each of them there is a function that gives
the bytes of a value, and the statement says that the reader accepts exactly those bytes, and only within the
limits. So a reader that refuses everything does not satisfy it, and neither does one that ignores a byte.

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
          Lifecycle.owner? rt.host.route.session owner.id = some owner ∧ ∀ p, d = .message p → p.owner = some owner) ∧
      (s.revision < q.revision → ∃ e, s.late rt q.record = .error e) ∧
      (q.revision = s.revision → s.view? q.handle = none → ∃ e, s.late rt q.record = .error e) ∧
      (q.revision < s.revision → s.view? q.handle = none → s.late rt q.record = .ok none) ∧
      (q.revision ≤ s.revision → (s.view? q.handle).isSome = true →
        s.late rt q.record = some <$> s.receive rt ({q with revision := s.revision} : Ax.Request).record)

end LeanGtk.Spec

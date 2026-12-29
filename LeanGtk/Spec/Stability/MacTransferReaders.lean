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

end LeanGtk.Spec

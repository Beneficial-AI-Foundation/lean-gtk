import LeanGtk.Backend.X11.Sequence

/-! # X11 ordered request and response correlation (Plan.md §4.10 B-3) -/

namespace LeanGtk.Spec

open Bytes X11.Wire X11.Sequence

/-- PRIMARY SPEC
B-3. The final unambiguous slot forces a synchronization request instead
of the caller's operation. The writer blocks while waiting for this reply. -/
def x11_sequence_issue : Prop :=
  ∀ (s : State) (lim : Limits) (caps : Request.Caps) (op : Operation) (tag : Nat),
    ((s.locked ∨ 0 < capacity lim ∧ capacity lim ≤ s.count) → s.issue lim caps op tag = .ok none) ∧
    ∀ x, s.issue lim caps op tag = .ok (some x) →
      x.serial = s.next ∧ x.state.pending = s.pending ++ [x.entry] ∧
      x.state.acknowledged = s.acknowledged ∧ x.state.count = s.count + 1 ∧
      x.state.count < 65536 ∧ x.state.count ≤ lim.eventQueue ∧ x.state.locked = x.entry.sync ∧
      x.entry = (if needsBarrier s lim then barrier else op.pending tag) ∧
      (x.entry.sync → WindowRequest.getInputFocus.encode lim caps = .ok x.bytes)

/-- PRIMARY SPEC
B-3. A successful reply or error resolves exactly one outstanding serial.
Only earlier void requests can be skipped. The selected entry determines
the decoder or agrees with the error opcode. -/
def x11_sequence_response : Prop :=
  ∀ (s : State) (lim : Limits) (r t : Reader) (d : Delivery),
    s.read lim r = .ok (d,t) →
    Matched s d.response.sequence d.entry d.state ∧ d.Valid lim r t ∧ d.state.count < s.count ∧
    ∀ serial : Nat, s.acknowledged < serial → serial < s.next →
      (serial.toUInt16 = d.response.sequence ↔ serial = d.state.acknowledged)

end LeanGtk.Spec

import LeanGtk.Backend.X11.Selection

/-! # Clipboard transfer invariants (Plan.md §4.10 B-7, §4.11 C-1) -/

namespace LeanGtk.Spec
open X11.Selection

/-- PRIMARY SPEC
An accepted selection offer fits both byte budgets. If it starts an incremental
send, its entire snapshot is bounded and the chunk size is positive (B-7). -/
def selection_offer : Prop :=
  ∀ (lim : Limits) (board : Board lim) a id cap (w : Write lim),
    board.offer a id cap = .ok w →
    w.bytes.size ≤ lim.clipboard ∧ w.bytes.size ≤ lim.displayReply ∧
    ∀ s, w.pending = some s → s.bytes.size ≤ lim.clipboard ∧ 0 < s.chunk

/-- PRIMARY SPEC
A matching property deletion releases one contiguous chunk and strictly
reduces remaining bytes, or terminates at the exact snapshot end. Every
chunk stays inside both the sender's budget and the clipboard bound (B-7). -/
def selection_send : Prop :=
  ∀ (lim : Limits) (s : Sender lim) window property (w : Write lim),
    s.deleted window property = .ok w →
    w.bytes.size ≤ lim.clipboard ∧
    (window,property) = (s.id.requestor,s.id.property) ∧ w.bytes.size ≤ s.chunk ∧
    match w.pending with
    | none => s.offset = s.bytes.size ∧ w.bytes.size = 0
    | some t =>
      t.id = s.id ∧ t.bytes = s.bytes ∧ t.offset = s.offset + w.bytes.size ∧
      w.bytes = s.bytes.extract s.offset t.offset ∧
      t.bytes.size - t.offset < s.bytes.size - s.offset

/-- PRIMARY SPEC
Each successful read matches the conversion. Pending reads consume fuel
and retain exactly the bounded data so far, excluding the INCR marker.
Every delivered text is valid UTF-8 and re-encodes to the entire bounded
payload including the final property (B-7). -/
def selection_receive : Prop :=
  ∀ (lim : Limits) (s : Receiver lim) id phase reply (out : Read s (dataOf reply)),
    s.step id phase reply = .ok out →
    id = s.id ∧ s.remaining ≤ lim.clipboard + 1 ∧
    match out with
    | .more t _ _ _ =>
      t.id = s.id ∧ t.remaining < s.remaining ∧ t.bytes.size ≤ lim.clipboard ∧
      t.bytes = if s.lower.isSome then s.bytes ++ dataOf reply else ByteArray.empty
    | .done value _ =>
      ∀ p, value = .text p → s.id.target = .utf8 ∧
        Utf8.validate p.bytes = true ∧ p.bytes.size ≤ lim.clipboard ∧
        Utf8.encode p.text = s.bytes ++ dataOf reply

/-- SECONDARY SPEC
An accepted clipboard write has a live activation at handoff and preserves
the requested text exactly within the byte limit (C-1, B-7). -/
def selection_write : Prop :=
  ∀ (lim : Limits) ledger act text (p : Clipboard.Payload lim),
    Clipboard.write lim ledger act text = .ok p →
    ledger.accepts lim act = true ∧ p.text = text ∧ p.bytes.size ≤ lim.clipboard

end LeanGtk.Spec

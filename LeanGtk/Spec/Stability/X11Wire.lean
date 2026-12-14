import LeanGtk.Backend.X11.Wire.Xauth

/-! # Bounded X11 wire reads (Plan.md §4.10 B-1) -/

namespace LeanGtk.Spec

open Bytes X11.Wire

/-- A fixed-width read advances exactly the declared width, within the byte budget. -/
def WireStep {α : Type} (lim : Limits) (read : Decoder α) (width : Nat) : Prop :=
  ∀ r s x, read r = .ok (x,s) →
    r.Step width s ∧ 0 < width ∧ width ≤ r.remaining ∧ r.remaining ≤ lim.displayReply

/-- PRIMARY SPEC
B-1. Reading CARD8, CARD16 and CARD32 advances one, two and four bytes respectively,
inside both the reader's window and the limit on display input. -/
def x11_cards : Prop :=
  ∀ lim, WireStep lim (card8 lim) 1 ∧ WireStep lim (card16 lim) 2 ∧ WireStep lim (card32 lim) 4

/-- PRIMARY SPEC
B-1. Even an empty STR consumes its length octet. The copied payload and the
octet together fit the checked window. -/
def x11_str : Prop :=
  ∀ lim r s x, str lim r = .ok (x,s) →
    r.Step (1 + x.size) s ∧ 1 + x.size ≤ r.remaining ∧ r.remaining ≤ lim.displayReply

/-- PRIMARY SPEC
B-1. An embedded padded field copies exactly the requested count and consumes
the count rounded up to a four-byte unit within the checked input. An empty
field needs no bytes beyond its enclosing message header. -/
def x11_padding : Prop :=
  ∀ lim n r s x, paddedField lim n r = .ok (x,s) →
    x.size = n ∧ pad4 n < 4 ∧ (n + pad4 n) % 4 = 0 ∧ r.Step (n + pad4 n) s ∧
    n + pad4 n ≤ r.remaining ∧ r.remaining ≤ lim.displayReply

/-- PRIMARY SPEC
B-1. A record consumes its ten header bytes plus all copied field bytes.
It strictly decreases the remaining input and cannot overrun the window. -/
def x11_authority : Prop :=
  ∀ lim r s x, Xauth.read lim r = .ok (x,s) →
    r.Step (10 + x.payload) s ∧ s.remaining < r.remaining ∧
    10 + x.payload ≤ r.remaining ∧ r.remaining ≤ lim.displayReply

/-- Evidence that the decoder consumed a complete sequence of records and
applied the caller's fold in order. Indices count records and copied bytes. -/
inductive WireRecords {α : Type} (lim : Limits) (f : α → Xauth.Record → α) :
    Reader → α → α → Nat → Nat → Prop
  | done {r a} (h : r.remaining = 0) : WireRecords lim f r a a 0 0
  | step {r s a b x n k} (h : Xauth.read lim r = .ok (x,s))
      (rest : WireRecords lim f s (f a x) b n k) :
      WireRecords lim f r a b (n + 1) (x.payload + k)

/-- PRIMARY SPEC
B-1. A successful authority stream fold consumes all bytes. Record count and
aggregate payload are bounded by the display limit. Larger streams are rejected
before the first record is read. The caller's accumulator is independent of the decoder. -/
def x11_authority_stream : Prop :=
  ∀ lim (α : Type) (bytes : ByteArray) (a : α) (f : α → Xauth.Record → α),
    (∀ b, Xauth.fold lim bytes a f = .ok b →
      ∃ n k, WireRecords lim f (Reader.ofBytes bytes "Xauthority") a b n k ∧
        10 * n + k = bytes.size ∧ bytes.size ≤ lim.displayReply) ∧
    (lim.displayReply < bytes.size → Xauth.fold lim bytes a f =
      .error (.limitExceeded .displayReply bytes.size lim.displayReply))

end LeanGtk.Spec

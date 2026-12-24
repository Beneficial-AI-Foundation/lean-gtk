import LeanGtk.Backend.X11.PresentExt

/-! # Present extension contracts (Plan.md §4.10 B-1, B-2, B-6)

The statements are about our encoder, our decoders and a model of the server's decoder. That
a real server accepts these bytes is tested by `Tests/Backend/X11PresentLive.lean`.
-/

namespace LeanGtk.Spec
open X11 X11.Wire X11.PresentExt

/-- PRIMARY SPEC
B-2. Every encoded Present request has the negotiated major opcode, its minor opcode, an
exact length, and is recovered from its bytes by the model of the server's decoder. -/
def x11_present_ext_requests : Prop :=
  ∀ (lim : Limits) (caps : Request.Caps) (e : Extension) (op : Operation) (b : ByteArray),
    op.encode lim caps e = .ok b →
    b[0]? = some e.opcode ∧ b[1]? = some op.minor ∧ b.size ≤ lim.displayReply ∧
    (op.fields e.opcode).WireLaw lim caps b ∧ Operation.decode lim caps e b = .ok op

/-- PRIMARY SPEC
B-1. Reading a version reply consumes exactly one 32-byte packet and always makes progress.
Every version in the server's layout is recovered. -/
def x11_present_ext_replies : Prop :=
  (∀ (lim : Limits) (n : UInt16) (r s : Bytes.Reader) (v : Version),
    readVersion lim n r = .ok (v,s) →
      r.Step 32 s ∧ s.remaining < r.remaining ∧ 32 ≤ lim.displayReply) ∧
  (∀ v : Version, ∃ s, replyBody (.ofBytes v.body.bytes) = .ok (v,s) ∧ s.remaining = 0)

/-- PRIMARY SPEC
B-1, B-6. A completion is accepted only from an event that the server itself sent, for this
extension, of type CompleteNotify and with exactly 40 bytes on the wire. Every completion in
the server's layout is recovered, with all 64 bits of both counters. -/
def x11_present_ext_events : Prop :=
  (∀ (e : Extension) (event : ServerEvent) (c : Complete), complete? e event = some c →
    event.sent = false ∧ event.size = 40 ∧
      ∃ data, event.data = .generic e.opcode 1 data) ∧
  (∀ (e : Extension) (c : Complete) (code : UInt8) (n : Option UInt16), e.valid →
    complete? e ⟨code,false,n,.generic e.opcode 1 c.body⟩ = some c)

/-- PRIMARY SPEC
B-2, B-6. The frame clock hears only answers to NotifyMSC for its own window and event
context, and it hears all of them unchanged. Its request asks for the next refresh with the
clock's serial and names no counter of the server. -/
def x11_present_ext_ticker : Prop :=
  ∀ (t : Ticker),
    (∀ (event : ServerEvent) (n : Vsync.Notice), t.notice? event = some n →
      ∃ mode, complete? t.extension event =
        some ⟨1,mode,t.context,t.window,n.serial,n.ust,n.msc⟩) ∧
    (∀ (event : ServerEvent) (mode : UInt8) (n : Vsync.Notice),
      complete? t.extension event = some ⟨1,mode,t.context,t.window,n.serial,n.ust,n.msc⟩ →
        t.notice? event = some n) ∧
    (∀ serial, t.request serial = .notify ⟨t.window,serial,0,1,0⟩ ∧
      (t.window ≠ 0 → (t.request serial).valid))

end LeanGtk.Spec

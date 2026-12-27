import LeanGtk.Backend.Mac.Loop

/-! # Paste into a text field on macOS (Plan.md §3.4, §4.6 H-10, §4.11 C-1; docs/requests-plan-2.md §4.3)

What the key does in the field, and what the field does with the answer, is in
`Spec/Security/FieldPaste.lean`. Here is the way in between. The router's request for a paste goes to the
pasteboard as one read, and the text goes back to the router of the same window with the ticket of the
request. An AppKit loop has exactly one window, so there is no other window that could get it.

The names used here are in `Backend/Mac/Loop.lean` and `Backend/Mac/Pasteboard.lean`:

* `State.tickets`: the pastes that an input asked for and that were not read yet.
* `State.texts`: the texts that were read and that the router does not have yet, with their tickets.
* `State.reading`: an answer of the pasteboard is still to come.
* `State.Pastes`: what one turn may do to those texts.
* `Backend.State.paste`: the input `HostInput.pasted` for the runtime of this window.
* `Pasteboard.Holds`: these bytes are the answer of a finished read with this text.

**Not said.** That the shim reads the general pasteboard, and that ⌘V reaches the window as a key. The
CI job `macos` tests both on a real window.
-/

namespace LeanGtk.Spec
open Mac Mac.Loop

/-- PRIMARY SPEC
C-1, H-10. A paste into a text field is one read of the pasteboard, with the checks of a paste by the
program. The first answer with its serial ends it: with the text and the ticket of the request, with a
cancellation, or with a refusal, which stands for an empty clipboard, for one without text and for a text
over the limit. The text is valid UTF-8 and within `Limits.clipboard`. No answer is a message of the
program. After an answer or a cancellation nothing is pending, and an answer that comes later has no
effect. A text with a ticket comes from no other request. -/
def mac_field_paste_read : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (s waiting : Pasteboard.State μ lim) (c : Transfer.Clock lim)
    (r : Commands.Receipt μ ε) (packet : Transfer.Packet), s.dispatch c r = .ok (waiting,packet) →
    (∀ ticket, r.request = .fieldPaste ticket →
      packet.op = .read ∧ waiting.busy = true ∧ (waiting.cancel waiting.serial).1.busy = false ∧
      ∀ b done result, waiting.receive b = .ok (done,result) →
        (done = waiting ∧ result = none) ∨ (done.busy = false ∧ (result = some .cancelled ∨
          result = some .failed ∨
          ∃ text, Pasteboard.Holds lim b text ∧ result = some (.field ticket text)))) ∧
    (∀ b done ticket text, waiting.receive b = .ok (done,some (.field ticket text)) →
      r.request.ticket? = some ticket) ∧
    ∀ (free : Pasteboard.State μ lim) b done result, free.busy = false →
      free.receive b = .ok (done,result) → done = free ∧ result = none

/-- PRIMARY SPEC
H-10, C-1. The AppKit loop starts without a paste. An input leaves exactly the pastes that the router asked
for in it. In one turn, whatever the host answers, the texts for the field stay as they are, or change in one
of three ways. The text of one finished read comes to them, with the ticket of the paste whose turn it was.
Or the first of them goes to the router of the window, with its ticket, and is taken off in the same step,
so it is given once. Or all are dropped because the window is ending. The first two add no message for the
program. So a read that ends in any other way gives no text. A read is over in the turn that began it, so
between two turns no answer is awaited. -/
def mac_field_paste_once : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits),
    (∀ (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) (services : Service.Config σ μ)
      (s : State σ μ ε ρ τ lim), start p cfg mode services = .ok s →
      s.tickets = [] ∧ s.texts = [] ∧ s.reading = false) ∧
    ∀ s : State σ μ ε ρ τ lim,
      (∀ session n, s.install session = .ok n →
        ∃ out, session.2.outputs = #[out] ∧ n.tickets = out.records.filterMap (·.request.ticket?)) ∧
      ∀ (t : Instant) act, s.plan t = .ok act →
        act.Every fun r => ∀ n, r = .ok n → s.Pastes act n ∧ (s.reading = false → n.reading = false)

/-- SECONDARY SPEC
H-10. An open window does not wait for input while a paste is still to be read or a text is still to be
given to the router. A wait reads one record of the shim, so the router has the answer before the loop reads
the next key. -/
def mac_field_paste_prompt : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)),
    s.plan t = .ok (.poll ms resume) → s.program.isSome = true → s.tickets = [] ∧ s.texts = []

end LeanGtk.Spec

import LeanGtk.Backend.Wayland.Backend

/-! # Copy and paste in the Wayland backend (Plan.md §4.10 B-7, §4.11 C-1;
docs/wayland-clipboard-plan.md §5.7)

A driver does four things with the state of the backend: `step`, `keymap` after a keymap was read,
`served` after the descriptor of a `send` was handled, and `pasted` after a read of the clipboard has
ended. The names used here are in `Backend/Wayland/Backend.lean` and `Backend/Wayland/Session.lean`:

* `State.ledger`: the approved user actions of the runtime, at the time of its clock.
* `Backend.approvals t out`: the texts of the clipboard writes among the receipts of a turn, in order,
  that `Clipboard.write` accepts with the ledger of `t`. `t` is the state at the end of the turn.
* `Session.Course`: a history of the clipboard objects, with every request that they send. It is the one
  of `wayland_device_order`. `Session.copied`: the text of a step that is a copy.
* `State.reader`: who gets the text of the open read. `reply`: the input for the runtime with this text.
* `State.Plain`: an output from a turn of the runtime that was given nothing from the clipboard.
* `passed`: an output of the runtime without the parts that the backend handles itself.
* `State.turn`: one turn of the runtime, as the program given to `start` makes it.

**Not said.** That every copy is sent: without a device or before any input it is refused, and
`State.refused` has the reason. That the compositor accepts a copy, because it does not tell. That the
field takes the text: see `Spec/Security/FieldPaste.lean`. That the loop reads the right pipe to its end.
-/

namespace LeanGtk.Spec
open Wayland
open Wayland.Registry (Handle)

/-- PRIMARY SPEC
C-1, B-7. What a turn does with the clipboard objects is a history of them, and in it:

* `set_selection` is sent only by a copy.
* The text of every copy belongs to a receipt of this turn: a clipboard write whose token
  `Clipboard.write` accepts with the ledger at the end of the turn, and the text is exactly the one that
  was asked for. The copies come in the order of their receipts, and there is at most one for each.
* The text that the program offers after the turn is one of these, or it is the text that it offered
  before.

This holds for all four things that a driver does. -/
def wayland_copy_gate : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε)
    (input : HostInput μ ρ) (bytes : ByteArray) (result : Result ByteArray),
    Backend.step s input = .ok (t,out) ∨ Backend.keymap s bytes = .ok (t,out) ∨
      Backend.served s = .ok (t,out) ∨ Backend.pasted s result = .ok (t,out) →
    (∃ ys : List (DataDevice.Turn lim), Session.Course s.session.desk ys t.session.desk ∧
      (∀ y ∈ ys, ∀ device source serial, .setSelection device source serial ∈ y.requests →
        ∃ payload, y.cause = .copy payload serial) ∧
      (ys.filterMap Session.copied).Sublist (Backend.approvals t out)) ∧
    (∀ payload ∈ Backend.approvals t out, ∃ ledger, t.ledger = some ledger ∧
      ∃ o ∈ out.outputs, ∃ r ∈ o.records, ∃ act text, r.request = .privileged act (.clipboardWrite text) ∧
        Clipboard.write lim ledger act text = .ok payload ∧
        ledger.accepts lim act = true ∧ payload.text = text) ∧
    ∀ a, t.session.clipboard.source = some a → a.payload ∈ Backend.approvals t out ∨
      ∃ b, s.session.clipboard.source = some b ∧ b.payload = a.payload

/-- PRIMARY SPEC
C-1, B-7. A text of the clipboard comes to the runtime in one way only.

* `pasted` gives it to the runtime if a read is open, the read has ended with bytes, and
  `Clipboard.decode` accepts them: they are valid UTF-8 and within `Limits.clipboard`. The runtime then
  takes one turn, whose input is the reply to the one who asked, with this payload.
* In every other case `pasted` leaves the runtime as it is and hands over no output. If a read was open,
  the reason is the first of the refusals. The program is told what went wrong. For a text field the reason
  is always the same (`Transfer.Reader.told`), because the real one can have the size of the text, and that would
  tell something about a password.
* In the other three things that a driver does, the runtime gets nothing from the clipboard. In
  particular a driver cannot give the text of a field to `step`. -/
def wayland_paste_checked : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : Backend.State σ μ ε ρ lim),
    (∀ (result : Result ByteArray) (t : Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε),
      Backend.pasted s result = .ok (t,out) →
      (∃ reader rt bytes payload, s.reader = some reader ∧ s.runtime = some rt ∧ result = .ok bytes ∧
        Clipboard.decode lim bytes = .ok payload ∧ payload.bytes = bytes ∧
        out.outputs = #[Backend.passed (s.turn rt (Backend.reply reader payload)).2]) ∨
      (out.outputs = #[] ∧ t.runtime = s.runtime ∧ (∀ reader, s.reader = some reader →
        ∃ why later, result.bind (Clipboard.decode lim) = .error why ∧
          t.refused = reader.told why :: later))) ∧
    (∀ (input : HostInput μ ρ) (bytes : ByteArray) (t : Backend.State σ μ ε ρ lim)
      (out : LeanGtk.Backend.Output μ ε),
      Backend.step s input = .ok (t,out) ∨ Backend.keymap s bytes = .ok (t,out) ∨
        Backend.served s = .ok (t,out) → ∀ o ∈ out.outputs, s.Plain o) ∧
    ∀ ticket text, ∃ e, Backend.step s (.pasted ticket text) = .error e

/-- PRIMARY SPEC
C-1, H-10. A finished read goes to the one who asked for it. For a text field the runtime gets
`HostInput.pasted` with the ticket of the request and the text of the payload, and no message is put into
the queue of the program. For the program the runtime gets the message `deliver payload` behind the
messages that wait already, and the state of the fields (`route`) stays. Either way this is the only input of the turn. -/
def wayland_paste_ticket : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε)
    (rt : Runtime.State σ μ lim) (bytes : ByteArray) (payload : Clipboard.Payload lim),
    s.runtime = some rt → Clipboard.decode lim bytes = .ok payload →
    Backend.pasted s (.ok bytes) = .ok (t,out) →
    (∀ ticket, s.reader = some (.field ticket) →
      out.outputs = #[Backend.passed (s.turn rt (.pasted ticket payload.text)).2]) ∧
    (∀ deliver, s.reader = some (.paste deliver) →
      out.outputs = #[Backend.passed (s.turn rt (.retry [{message := deliver payload}])).2]) ∧
    ∀ (p : Program σ μ ε ρ) (deliver : Clipboard.Payload lim → μ),
      let taken := Runtime.receiveInput p rt (.retry [{message := deliver payload}])
      taken.state.queue.items.toList ++ taken.retry =
        rt.host.queue.items.toList ++ [{message := deliver payload}] ∧
      taken.state.route = rt.dispatchHost.route

end LeanGtk.Spec

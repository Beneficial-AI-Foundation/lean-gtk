import LeanGtk.Backend.X11.Multi

/-! # Paste into a text field on X11 (Plan.md §4.6 H-10, §4.10 B-7; docs/requests-plan-2.md §4.3)

`Spec/Security/FieldPaste.lean` says what a field does with a text. These statements say how the X11 loop
gets that text. The request of the field waits in the clipboard slot of the runtime
(`Windows.Machine.clipboard`). The loop handles the slot in one place, `Multi.State.clipboard`, which it
runs only when the application has settled. The first run gives the read to the wire. The second one takes
the result (`SelectionWire.Completion`), empties the slot and lets the application go on
(`Multi.State.proceed`).

* `State.awaiting`: the read was given to the wire.
* `Multi.fieldText`: the text of a result. Any other result is an error.
* A text is always a `Clipboard.Payload`: complete, valid UTF-8 and within `Limits.clipboard`.

**Not said.** That a result comes. `Backend/X11/SelectionWire.lean` ends every read: with the text, a
refusal, the deadline, the end of the window or the loss of the connection. `scripts/x11-fields.sh` checks
these ends with a real server. Nor that the field takes the text: a window that loses the keyboard while
it waits takes the focus from its field, and then the text changes nothing (`field_paste_stale`). When the program ends or the connection is lost, the loop empties the slot
without an answer.
-/

namespace LeanGtk.Spec
open X11
open WindowRoster (Owner)

/-- SECONDARY SPEC
B-7. The read for a text field is the same request to the wire as a read for the program, whatever the
state is. So both have the same limits, decoder, transfer in parts and deadline. -/
def x11_paste_same_read : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (wire : MultiSession.State lim) (rt : Windows.Machine σ μ ε ρ lim)
    (o : Owner) (command command' : Cmd μ ε) (ticket : Nat) (deliver : String → μ) (tag now : Nat),
    Multi.beginSelection wire rt o ⟨command,.fieldPaste ticket⟩ tag now =
      Multi.beginSelection wire rt o ⟨command',.clipboardRead deliver⟩ tag now

/-- PRIMARY SPEC
H-10, B-7. The read of a text field has ended with a text, and the window that asked is still open. Then
the next turn belongs to that window, and its input is this text with the ticket of the request. Nothing
else is put in: no message for the program, and no turn for another window, whichever has the focus. The
slot is empty, so the text comes once. No refusal is reported. -/
def x11_paste_text : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : Multi.State σ μ ε ρ lim) (out : Windows.Output μ ε)
    (wire : MultiSession.State lim) (rt : Windows.Machine σ μ ε ρ lim) (o : Owner)
    (r : Commands.Receipt μ ε) (ticket : Nat) (c : SelectionWire.Completion lim)
    (p : Clipboard.Payload lim),
    s.session = some wire → s.runtime = some rt → rt.clipboard = some (o,r) →
    r.request = .fieldPaste ticket → s.awaiting = true →
    wire.selections.completion = some c → c.result = .ok (.text p) →
    rt.state.roster.live o = true → rt.state.stopping = false →
    s.clipboard = .ok (t,out) →
    let next := {rt with clipboard := none, todo := [(o,.pasted ticket p.text)]}
    c.owner = o ∧ rt.todo = [] ∧ out = (s.proceed next).2 ∧ t.awaiting = false ∧
    (out.exit = none → t.runtime = some (s.proceed next).1)

/-- PRIMARY SPEC
H-10, B-7. Every other end of the request of a text field: the read could not start, it ended without a
text, or the window that asked is closed. Then the slot is empty, no window gets a turn or a message for
it, and the application goes on. The reason is reported as a refusal in front of the other receipts. -/
def x11_paste_no_text : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : Multi.State σ μ ε ρ lim) (out : Windows.Output μ ε)
    (wire : MultiSession.State lim) (rt : Windows.Machine σ μ ε ρ lim) (o : Owner)
    (r : Commands.Receipt μ ε) (ticket : Nat),
    s.session = some wire → s.runtime = some rt → rt.clipboard = some (o,r) →
    r.request = .fieldPaste ticket → s.clipboard = .ok (t,out) →
    (s.awaiting = false → t.awaiting = false) →
    (s.awaiting = true → rt.state.roster.live o = true →
      ∀ c, wire.selections.completion = some c → ∀ p, c.result ≠ .ok (.text p)) →
    let next := {rt with clipboard := none}
    rt.todo = [] ∧ t.awaiting = false ∧
    (∃ e, out = {(s.proceed next).2 with
      records := #[(o,⟨r.command,.denied e⟩)] ++ (s.proceed next).2.records}) ∧
    (out.exit = none → t.runtime = some (s.proceed next).1)

/-- PRIMARY SPEC
X-6, C-5, B-7. Why the read of a text field failed is not reported. Take one state of the loop that waits for this
read, and two ends of it that are both an error of the wire: too much text, whatever its size, a text that is
no UTF-8 or has another type, fewer bytes than announced, a refusal, or the deadline. Then all that the step
gives to the host is the same, and so is the application after it. One refusal is reported, for the window
that asked, and its reason is the fixed `Clipboard.noText`. The first case is the ordinary and the class-only
launch, the second the scoped one.

It is about steps that succeed. It does not say when the answer comes, nor what the X server sees: that server
has the text. That the read failed is reported, so an observer learns whether the text was too long. -/
def x11_paste_silent : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t t' : Multi.State σ μ ε ρ lim) (out out' : Windows.Output μ ε)
    (wire wire' : MultiSession.State lim) (rt : Windows.Machine σ μ ε ρ lim) (o : Owner)
    (r : Commands.Receipt μ ε) (ticket : Nat) (c c' : SelectionWire.Completion lim) (e e' : Error),
    s.session = some wire → s.runtime = some rt → rt.clipboard = some (o,r) →
    r.request = .fieldPaste ticket → s.awaiting = true →
    wire.selections.completion = some c → c.result = .error e →
    wire'.selections.completion = some c' → c'.result = .error e' →
    let other := {s with session := some wire'}
    ((s.clipboard = .ok (t,out) ∧ other.clipboard = .ok (t',out')) ∨
      (s.grant = .ok (t,out) ∧ other.grant = .ok (t',out'))) →
    out' = out ∧ (out.exit = none → t'.runtime = t.runtime) ∧
      ∃ first rest, out.records = #[first] ++ rest ∧ first.1 = o ∧
        first.2.request = .denied Clipboard.noText

/-- SECONDARY SPEC
B-7. While the read of a text field is under way, the request stays in the slot. Starting it changes
nothing in the application and reports nothing. -/
def x11_paste_waits : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : Multi.State σ μ ε ρ lim) (out : Windows.Output μ ε),
    t.awaiting = true → s.clipboard = .ok (t,out) →
    t.runtime = s.runtime ∧ out = {}

end LeanGtk.Spec

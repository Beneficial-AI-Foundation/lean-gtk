import LeanGtk.Backend.Win.Loop

/-! # Paste into a text field on Windows (Plan.md §3.4, §4.6 H-10, §4.11 C-1; docs/requests-plan-2.md §4.3)

What the key does in the field, and what the field does with the answer, is in
`Spec/Security/FieldPaste.lean`. Here is the way in between. The router's request for a paste becomes one
read of the clipboard, and the text goes back to the router of the same window with the ticket of the
request. A Win32 loop has exactly one window, so there is no other window that could get it.

The names used here are in `Backend/Win/Loop.lean` and `Backend/Win/Clipboard.lean`:

* `State.tickets`: the pastes that an input asked for and that were not read yet.
* `State.pasting?`: the ticket of the paste whose turn it is.
* `State.texts`: the texts that were read and that the router does not have yet, with their tickets.
* `State.answers`: the messages that wait for the program.
* `State.Pastes`: what one turn may do to those texts.
* `Clipboard.paste`: the check of what the shim read. `win_clipboard_bounded` says that its text is within
  the limits.

**Not said.** That the shim reads the clipboard, and how long it tries when another program holds it. Then
its answer is `none`, as for a clipboard without text. Nor that Control+V reaches the window as a key.
`scripts/test-win.sh` tests both on a real window.
-/

namespace LeanGtk.Spec
open Win Win.Loop

/-- PRIMARY SPEC
C-1, H-10. When it is the turn of a paste into a text field, the loop reads the clipboard with the same
bound as for a paste by the program. The one answer of the shim ends the read, whatever it is, and the run
goes on. A text within the limits waits for the router with the ticket of the request. Too much text is
counted as one refusal and gives no text. The reason of this refusal is always the same, because the real
one has the size of the text, and that would tell something about a password. No answer, which stands for a
clipboard that is empty, has no text or is held by another program, gives no text either. In every case this
paste is no longer waiting, the others are, and no message for the program is made. -/
def win_field_paste_read : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (most : Nat)
    (resume : Option ByteArray → Result (State σ μ ε ρ τ lim)) (ticket : Nat),
    s.plan t = .ok (.paste most resume) → s.pasting? = some ticket →
    most = Clipboard.most lim ∧ ∀ bytes, ∃ n, resume bytes = .ok n ∧ n.backend? = s.backend? ∧
      n.answers = s.answers ∧ s.tickets = ticket :: n.tickets ∧
      match bytes.map (Clipboard.paste lim) with
      | some (.ok text) => n.texts = s.texts ++ [(ticket, text)] ∧ n.stats = s.stats
      | some (.error _) => n.texts = s.texts ∧ n.stats = s.stats.refuse [LeanGtk.Clipboard.noText]
      | none => n.texts = s.texts ∧ n.stats = s.stats

/-- PRIMARY SPEC
H-10, C-1. The Win32 loop starts without a paste. An input leaves exactly the pastes that the router asked
for in it. In one turn, whatever the host answers, the texts for the field stay as they are, or change in one
of three ways. The text of one finished read comes to them, with the ticket of the paste whose turn it was.
Or the first of them goes to the router of the window as `HostInput.pasted`, with its ticket, and is taken
off in the same step, so it is given once. Or all are dropped because the window is ending. The first two add
no message for the program. -/
def win_field_paste_once : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits),
    (∀ (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) (s : State σ μ ε ρ τ lim),
      start p cfg mode = .ok s → s.tickets = [] ∧ s.texts = []) ∧
    ∀ s : State σ μ ε ρ τ lim,
      (∀ (b : Win.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε) (out : HostOutput μ ε) n,
        o.outputs = #[out] → s.install (b, o) = .ok n →
        n.tickets = out.records.filterMap (·.request.ticket?)) ∧
      ∀ (t : Instant) act, s.plan t = .ok act → act.Every fun r => ∀ n, r = .ok n → s.Pastes act n

/-- SECONDARY SPEC
H-10. An open window does not wait for input while a paste is still to be read or a text is still to be
given to the router. A wait reads one record of the shim, so the router has the answer before the loop reads
the next key. -/
def win_field_paste_prompt : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (ns : UInt64)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)),
    s.plan t = .ok (.poll ns resume) → s.backend?.isSome = true → s.tickets = [] ∧ s.texts = []

end LeanGtk.Spec

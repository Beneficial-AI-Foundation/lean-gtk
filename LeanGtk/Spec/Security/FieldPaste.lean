import LeanGtk.App.Windows

/-! # Paste in a live text field (Plan.md §4.6 H-10, §4.4 T-3, §4.11 C-1)

Control+V (or ⌘V) in the field that has the keyboard takes two steps. The key asks the host for the text
of the clipboard, with a ticket (`Route.Clip.read`, `Commands.Request.fieldPaste`). The text comes back
later with that ticket (`HostInput.pasted`, `Route.pasted`). Copy and cut are in
`Spec/Security/FieldClipboard.lean`.

The names used here are in `App/Route.lean`:

* `State.pasting`: the open paste, its ticket and the lifetime of the field that asked. At most one.
* `State.ask owner`: the state after this field has asked. The new paste takes the place of an older one.
* `State.answered`: the same state without an open paste, and nothing else changed.
* `FieldText.fit text`: what is inserted: `Field.singleLine text` in one line, `text` in several.
* `FieldText.secret`: the field edits a secret. `FieldText.accepts b`: `b` is within the limits that only such
  a field has, `Limits.secretLength` and `Limits.secretCharacterBytes`.
* `Output.clips`, `State.liveField`, `Route.fieldChord` and `Route.unheard` are explained in
  `Spec/Security/FieldClipboard.lean`.

A field of a password may take text from the clipboard. It differs in its limits, in its one error and in
that its program hears of every paste (`docs/login-observer.md`).

**Not said.** That the host answers. A paste without an answer stays open and is in nobody's way: it
changes nothing, and the next one takes its place. The loops for X11, macOS and Windows carry out the
request, an embedding host gets it as an operation, and the loop for Wayland asks the source of the selection.
-/

namespace LeanGtk.Spec

open LeanGtk.Route

/-- PRIMARY SPEC
H-10. The key for a paste asks once for the text of the clipboard, also without a selection. The ticket
is the counter of the window, which then goes up by one. Nothing else changes: the text and the
selection stay until the answer. A paste that was open is forgotten. A held key asks in the same way each
time it repeats while no paste is open. -/
def field_paste_asks : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (f : LiveField μ lim) (k : KeyEvent),
    s.liveField = some f → fieldChord k = some .paste → f.text.composing = false →
    (k.repeat = false ∨ s.pasting = none) →
    let old := unheard cfg s now k
    native cfg s now (.key k) = {old with state := old.state.ask f.owner, clips := [.read s.tickets]} ∧
    ∀ t : State μ lim α, t.ask f.owner =
      {t with pasting := some ⟨t.tickets,f.owner⟩, tickets := t.tickets+1}

/-- PRIMARY SPEC
C-1, H-10. What a held key does. Copy and cut never repeat: of the clipboard keys only the one for a paste
does. While a paste is open, its repeats change nothing, so a held key cannot take the place of the paste
that it waits for. -/
def field_paste_held : Prop :=
  (∀ (k : KeyEvent) (action : TextField.Action), fieldChord k = some action → k.repeat = true →
    action = .paste) ∧
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (f : LiveField μ lim) (k : KeyEvent) (action : TextField.Action),
    s.liveField = some f → fieldChord k = some action → f.text.composing = false → k.repeat = true →
    s.pasting.isSome = true → native cfg s now (.key k) = unheard cfg s now k

/-- PRIMARY SPEC
C-1, H-10. Only the user can ask for a paste into a field. The router asks to read the clipboard only for
the key for a paste, while a field without an open composition has the keyboard. No other input of the
runtime asks for it. No command of a program makes this request, whatever the state is, and the request
is neither an effect nor a task. -/
def field_paste_private : Prop :=
  (∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : RawEvent) (ticket : Nat), .read ticket ∈ (native cfg s now raw).clips →
    ticket = s.tickets ∧ ∃ k f, raw = .key k ∧ fieldChord k = some .paste ∧ s.liveField = some f ∧
      f.text.composing = false) ∧
  (∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (e : HostInput μ ρ), (Runtime.receiveInput p s e).reads ≠ [] →
    ∃ k f, e = .native (.key k) ∧ fieldChord k = some .paste ∧ s.host.route.liveField = some f) ∧
  ∀ (μ ε : Type) (lim : Limits),
    (∀ (a : Activation.State) (session : Lifecycle.Session μ) owner (s : Commands.State μ lim)
      (cs : List (Cmd μ ε)), ∀ r ∈ (Commands.run a session s cs owner).records,
        ∀ ticket, r.request ≠ .fieldPaste ticket) ∧
    ∀ ticket, Commands.effect? (.fieldPaste ticket : Commands.Request μ ε) = none ∧
      Commands.task? (.fieldPaste ticket : Commands.Request μ ε) = none

/-- PRIMARY SPEC
H-10, T-3, X-6. The text comes for the open paste of the field that has the keyboard, no composition is open,
and the text fits. For a field with a secret this includes its own limits (`FieldText.accepts`). Then the field is changed by exactly one insertion in the place of its selection: of
the text as one line in a field of one line, and of the text itself in one of several lines. The program
is told the new text once, or not at all if it is the old one. The program of a secret is told also then,
because a missing message would show that a guess was right. If the history has room for a step, one
undo gives the old text with the old selection, unless the insertion changed neither. No other part of
the state changes, and the paste is no longer open. -/
def field_paste_once : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat)
    (text : String) (f : LiveField μ lim) (b : TextBuffer lim),
    s.pasting = some ⟨ticket,f.owner⟩ → s.liveField = some f → f.text.composing = false →
    text.utf8ByteSize ≤ lim.clipboard → f.text.buffer.apply (.insert (f.text.fit text)) = .ok b →
    f.text.accepts b = true →
    let old := f.text.buffer
    (f.text.fit text = match f.text with | .line _ => Field.singleLine text | .area _ => text) ∧
    b.text = old.slice 0 old.start ++ f.text.fit text ++ old.slice old.stop old.length ∧
    ∃ next, pasted cfg s ticket text = {
        state := s.answered.setField f.owner next
        emissions := if old.text == b.text && !f.text.secret then [] else
          EventDispatch.emissions (EventDispatch.run f.target (.changed b.text) cfg.handler)} ∧
      (pasted cfg s ticket text).state.liveField = some {f with text := next} ∧
      (pasted cfg s ticket text).state.pasting = none ∧
      next.buffer = b ∧ next.composing = false ∧ (b = old ∨ (0 < lim.undo → next.undone = old))

/-- PRIMARY SPEC
H-10, T-3, X-6. A text that is longer than `Limits.clipboard`, or that does not fit into the field, changes
neither the text nor the selection nor the history. The program is told nothing, the reason is reported,
and the paste is no longer open. A field for a secret gives the same reason in every case, without a
number. In the runtime the reason counts as a refusal, so it ends no driver. -/
def field_paste_refused : Prop :=
  (∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat)
    (text : String) (f : LiveField μ lim),
    s.pasting = some ⟨ticket,f.owner⟩ → s.liveField = some f → f.text.composing = false →
    (lim.clipboard < text.utf8ByteSize ∨
      (∃ e, f.text.buffer.apply (.insert (f.text.fit text)) = .error e) ∨
      ∃ b, f.text.buffer.apply (.insert (f.text.fit text)) = .ok b ∧ f.text.accepts b = false) →
    s.answered.liveField = some f ∧
    ∃ e, pasted cfg s ticket text = {state := s.answered, errors := [e]} ∧
      (f.text.secret = true → e = .secretRefused)) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (ticket : Nat)
    (text : String),
    (Runtime.receiveInput p s (.pasted ticket text)).refused =
      (Runtime.receiveInput p s (.pasted ticket text)).errors

/-- PRIMARY SPEC
H-10. An answer with another ticket, or without an open paste, changes nothing at all. An answer for a
field that is gone, was replaced or lost the keyboard, or in which a composition is open, changes nothing
but that the paste is no longer open. Neither tells the program anything or reports an error. -/
def field_paste_stale : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String),
    ((∀ p, s.pasting = some p → p.ticket ≠ ticket) → pasted cfg s ticket text = {state := s}) ∧
    ∀ p, s.pasting = some p → p.ticket = ticket →
      (∀ f, s.liveField = some f → f.owner = p.owner → f.text.composing = true) →
      pasted cfg s ticket text = {state := s.answered}

/-- SECONDARY SPEC
H-10, V-10. With a transfer slot the answer goes to the window whose paste has the slot, with the ticket
of that paste, and to no other. The slot is free afterwards, whether there is a text or the host refuses.
The model, the waiting commands and the other waiting pastes stay. -/
def field_paste_answer : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m next : Windows.Machine σ μ ε ρ lim) (o : WindowRoster.Owner)
    (text : Option String), m.completePaste o text = .ok next →
    next.state = m.state ∧ next.waiting = m.waiting ∧ next.pastes = m.pastes ∧ next.clipboard = none ∧
    ∃ r ticket, m.clipboard = some (o,r) ∧ r.request.ticket? = some ticket ∧
      (next.todo = [] ∨ ∃ s, text = some s ∧ next.todo = [(o,.pasted ticket s)])

end LeanGtk.Spec

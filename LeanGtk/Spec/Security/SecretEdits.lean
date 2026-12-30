import LeanGtk.App.Windows

/-! # What an edit of a password shows to others (Plan.md §4.9 X-6, §4.6 H-10)

`docs/login-observer.md` lists what an observer of a password field sees. Two of its lines depended on the
characters. An edit that left the text as it was sent no message, so whoever typed over a character saw
whether the guess was right. And a text could be refused because of its bytes, with their number in the
error. These statements say that both have ended. The paste is in `Spec/Security/FieldPaste.lean`.

The names used here are in `Event/SecretInput.lean` and `App/Route.lean`:

* `TextInput.guarded act result`: what an editor makes of the result of an ordinary edit.
* `TextInput.tells act`: the program hears of this act also if the text is the same.
* `FieldText.accepts b`: `b` is within `Limits.secretLength` and `Limits.secretCharacterBytes`, or the field
  is not secret.

**Not said.** That two runs with different secrets look the same: these are statements about one run. A
single character of more than `Limits.secretCharacterBytes` is refused, and this can be seen. The messages
for a deletion, undo and redo through the keyboard are tested (`Tests/App/Login.lean`), not proved.
-/

namespace LeanGtk.Spec

open LeanGtk.Route

/-- PRIMARY SPEC
X-6, S-7. When typed text is refused by an editor of a secret, if the limits fit together: exactly if the
new text has too many characters, or one of its characters alone has too many bytes. The bytes of the
whole text do not matter. The limits by default fit together, and they leave room for the bullets that
are drawn, at three bytes each. Every refusal is the same error, without a number. A deletion is never
refused. An editor that is not secret is as it was. -/
def secret_edit_class : Prop :=
  (∀ (lim : Limits) (s : TextInput lim) (text : String), s.secret = true →
    lim.secretLength * lim.secretCharacterBytes ≤ lim.paragraphBytes →
    let whole := s.buffer.slice 0 s.buffer.start ++ text ++ s.buffer.slice s.buffer.stop s.buffer.length
    ((∃ next, s.guarded .insert (s.step (.commit text)) = .ok next) ↔
      (Grapheme.clusters whole).size ≤ lim.secretLength ∧
      ∀ c ∈ Grapheme.clusters whole, c.utf8ByteSize ≤ lim.secretCharacterBytes)) ∧
  (Limits.default.secretLength * Limits.default.secretCharacterBytes ≤ Limits.default.paragraphBytes ∧
    Limits.default.secretLength * "•".utf8ByteSize ≤ Limits.default.paragraphBytes) ∧
  (∀ (lim : Limits) (s : TextInput lim) act result e, s.secret = true →
    s.guarded act result = .error e → e = .secretRefused) ∧
  (∀ (lim : Limits) (s : TextInput lim) command, command = .deleteBackward ∨ command = .deleteForward →
    ∃ next, s.guarded .rewrite (s.edit command) = .ok next) ∧
  ∀ (lim : Limits) (s : TextInput lim) act result, s.secret = false →
    s.guarded act result = result ∧ s.tells act = false

/-- PRIMARY SPEC
X-6, H-10. One finished text comes for the field that has the keyboard and edits a secret. If the edit fits
and is within the limits for a secret, the field holds the new text, there is no error, and the program
is told the new text. This is so also if it is the old text. In every other case the field keeps its text and
selection, and the one error says neither why nor how long the text was. -/
def secret_typed : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (value : String)
    (f : LiveField μ lim) (ed : Editor lim),
    s.liveField = some f → f.text = .line ed → ed.input.secret = true →
    let out := native cfg s now (.text (.commit value))
    let edit := ed.input.buffer.apply (.insert (Field.singleLine value))
    (∀ b, edit = .ok b → f.text.accepts b = true → out.errors = [] ∧
      (∃ next, out.state.liveField = some {f with text := next} ∧ next.buffer = b) ∧
      ∃ before after, out.emissions = before ++
        EventDispatch.emissions (EventDispatch.run f.target (.changed b.text) cfg.handler) ++ after) ∧
    ((∀ b, edit = .ok b → f.text.accepts b = false) → out.errors = [.secretRefused] ∧
      ∃ next, out.state.liveField = some {f with text := next} ∧ next.buffer = f.text.buffer)

/-- PRIMARY SPEC
X-6. A text that a field for a secret refuses ends no driver. The drivers end with the first error that is
no refusal (`refusals_and_failures`), and among those of an input this error never is. This holds for every
input of every program except a reading of the clock, which carries no text. -/
def secret_refusal_harmless : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (e : HostInput μ ρ),
    (∀ now, e ≠ .clock now) →
    .secretRefused ∉ Commands.failures (Runtime.receiveInput p s e).errors (Runtime.receiveInput p s e).refused

/-- PRIMARY SPEC
X-6. A request from outside to give a field for a secret a new value, as assistive technology can make one
(`Windows.Input.assist` with `setValue`). (1) No tree lists this action for such a field. (2) The request
for such a field is refused, under every policy, with one and the same error for every value and every
secret. (3) A program with windows that gets one, for a node that is such a field, is afterwards exactly as it
was: no message waits, no window changed, and there is no error to see. Otherwise only the right guess for the whole
secret would leave the caret and the undo history of the field as they were. -/
def secret_assist : Prop :=
  (∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) (focus : Option NodeId) (p : A11y.Policy μ),
    t.source.handlers.secretInput.isSome → .setValue ∉ (A11y.describe focus p t).actions) ∧
  (∀ (μ : Type) (lim : Limits) (root t : LaidOut μ lim) (id : NodeId) (value : String) (p : A11y.Policy μ),
    (A11y.nodes root).filter (fun n => n.id == id) = [t] → t.source.handlers.secretInput.isSome →
    A11y.perform root id (.setValue value) p = .error (.unsupported "unavailable accessibility action")) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Windows.Machine σ μ ε ρ lim) (o : WindowRoster.Owner)
    (birth : Nat) (expected : A11y.Entry) (value : String),
    m.state.roster.owners ≠ [] →
    (∀ w root node, m.state.windows[o]? = some w → w.host.route.root = some root →
      node ∈ A11y.nodes root → node.id = expected.id → node.source.handlers.secretInput.isSome) →
    Windows.accept m (.assist o ⟨birth,expected,.setValue value⟩) = .ok (m,[])

end LeanGtk.Spec

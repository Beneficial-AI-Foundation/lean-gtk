import LeanGtk.App.LoginOrigin

/-! # A field of one line holds one line (Plan.md §4.6 H-10, §4.3 T-3, §4.9 X-6, review/PLAN.md §4b.line)

`Field.singleLine` puts a space in the place of each line end. The router applies it to every text from outside before it
inserts it, and to the text of the program when it makes an editor. Here is what this gives: the text of the editor is one
line at every time, so another use of `Field.singleLine` leaves it as it is.

A line end is a character of the classes BK, CR, LF and NL of UAX #14 (`Unicode.LineEnd`): U+000A to U+000D, U+0085,
U+2028 and U+2029.

**Not said.** Anything about unfinished text of an input method, which is no part of the text, and about an editor of
several lines.
-/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
H-10. **A text of one line.** What `Field.singleLine` gives has no line end, whatever the text was, and it leaves a
text without a line end as it is. So doing it twice is doing it once. -/
def single_line_text : Prop :=
  ∀ text : String, (∀ c ∈ (Field.singleLine text).toList, ¬Unicode.LineEnd c) ∧
    ((∀ c ∈ text.toList, ¬Unicode.LineEnd c) → Field.singleLine text = text) ∧
      Field.singleLine (Field.singleLine text) = Field.singleLine text

/-- PRIMARY SPEC
H-10, T-3. **The editor of a field of one line has no line end.** Take any run of any program with any settings, inputs
and answers: keys, dead keys, text of an input method, replacements, pastes, cuts, undo and redo, and texts that
the program gives to its fields. In each window of the machine at the end, the text of the editor and each step that undo
or redo can bring back have no line end, and `Field.singleLine` leaves them as they are.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_line_editor`. -/
def single_line_editor : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (m : Machine σ μ ε ρ lim) (entries : List (History.Entry σ μ ε ρ lim)),
    History.Run profile p cfg .ordinary serialize m entries →
    ∀ (o : WindowRoster.Owner) (w : WindowState μ lim) (ed : Route.Editor lim), m.state.windows[o]? = some w →
      w.host.route.editor = some ed →
      ∀ b ∈ ed.input.history.current :: ed.input.history.past ++ ed.input.history.future,
        (∀ c ∈ b.text.toList, ¬Unicode.LineEnd c) ∧ Field.singleLine b.text = b.text

/-- PRIMARY SPEC
H-5, H-10. **An editor of one line belongs to a focus.** In each window of each machine that a run of any program reaches, an
editor of one line is there only while a text field of the presented tree has the keyboard, and this view is alive. So no
text stays in an editor that nobody sees.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_line_seated`. -/
def single_line_seated : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (m : Machine σ μ ε ρ lim) (entries : List (History.Entry σ μ ε ρ lim)),
    History.Run profile p cfg .ordinary serialize m entries →
    ∀ (o : WindowRoster.Owner) (w : WindowState μ lim), m.state.windows[o]? = some w → w.host.route.editor.isSome = true →
      ∃ view, Route.focused w.host.route = some view ∧ view.node.source.kind = .textField ∧
        (Lifecycle.owner? w.host.route.session view.id).isSome = true

/-- PRIMARY SPEC
X-6, H-10. **The password that the program gets is the text of the editor.** In each machine that a run of the sign-in
program reaches, a secret with the text of the editor, or with a step of its undo history, gives back that very text when the
field makes its editor from it. So after an edit has arrived, the next picture keeps the editor with its caret and its
history, whatever the password is.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_line_password`. -/
def single_line_password : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim)
    (entries : List (History.Entry Login.Model Login.Msg Empty Unit lim)),
    History.Run profile (Login.program account check) cfg .ordinary serialize m entries →
    ∀ (o : WindowRoster.Owner) (w : WindowState Login.Msg lim) (ed : Route.Editor lim), m.state.windows[o]? = some w →
      w.host.route.editor = some ed →
      ∀ b ∈ ed.input.history.current :: ed.input.history.past ++ ed.input.history.future,
        (Login.Secret.typed b.text).holds b.text = true

end LeanGtk.Spec

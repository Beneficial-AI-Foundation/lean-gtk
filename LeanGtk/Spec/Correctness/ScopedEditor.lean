import LeanGtk.App.LoginOrigin
import LeanGtk.App.ScopedEditor

/-! # The editors of a restricted application on X11
(Plan.md §4.6 H-5, H-10, §4.3 T-3, §4.9 X-6; review/PLAN.md §4b.stale, §4b.line, §4b.stale.focus)

`EditorKept`, `EditorRenewed` and `SingleLine` are about an application without restriction and about one with a profile that
allows the clipboard by class. The default launch of a restricted application on X11 gives each clipboard transfer its own
grant, and its history is `Windows.Restricted.Scoped.Trail`. Here is the same for that launch, for any profile and any
program. What the statements say is explained at the first ones. -/

namespace LeanGtk.Spec
open Presented Windows

/-- PRIMARY SPEC
H-5, H-10, X-6. What `editor_kept` says for the other launches also holds for an application with a grant for each clipboard
transfer. A view replaces the text of an editor only if the program has said something since the last one. Take two
views of one window with none between them, and assume that no entry after the first one brought a new declaration of a
changed model, and with local state no message either. If the same view has the keyboard before and after the second view,
then each editor that is there both times is the same: its text, its caret, its selection and its history.

What the host does with a grant between two calls needs no entry in the history: it can end, or its answer can arrive.
That changes no editor. A text that is pasted is typed by the next call, like a key. -/
def scoped_editor_kept : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Restricted.Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Restricted.Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim)
    (pre mid : List (History.Entry σ μ ε ρ lim)) (first last : History.Entry σ μ ε ρ lim) o picture picture',
    let did := Restricted.Scoped.Trail.Did profile mode p cfg o
    Restricted.Scoped.Trail profile p cfg config mode m (pre ++ first :: mid ++ [last]) →
    did first (.drawn picture) → (∀ e ∈ mid, did e .kept) → did last (.drawn picture') →
    (∀ e ∈ mid ++ [last], Restricted.Scoped.Trail.Silent profile mode p cfg e) →
    ∃ machine x w,
      (last.source? p cfg true).bind (Restricted.Scoped.Trail.offered? profile mode p) = some machine ∧
      History.slot? p machine o = some x ∧ m.state.windows[o]? = some w ∧
      (w.host.route.focus = x.2.host.route.focus → x.2.host.route.Keeps w.host.route)

/-- PRIMARY SPEC
H-5, H-10, X-6. What `editor_renewed` says for the other launches also holds for an application with a grant for each
clipboard transfer. The editor of a secret that began with an old view does not outlive the next new view.

1. Whenever the machine can take an input, the window shows nothing, or it shows the last thing that the program has said,
or its router has the mark `behind`.
2. A turn without a view of this window does not remove that mark, and each editor of one line keeps its own mark. An editor
that is made in this turn is marked if the view was out of date before it. The same is true for the input of a turn that
does draw the window. If the turn withdraws the view (`presentation_withdrawn`), then no editor is left at all, and the router
waits for the next view.
3. After a view that is new the router no longer takes the screen for out of date. If the editor of a secret was marked before
the view, then the editor afterwards, if there is one for a secret, has just begun: with the text that the new view
declares, the caret at its end, no selection, no history and no mark. -/
def scoped_editor_renewed : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Restricted.Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Restricted.Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim)
    (pre : List (History.Entry σ μ ε ρ lim)) (last : History.Entry σ μ ε ρ lim) o,
    let did := Restricted.Scoped.Trail.Did profile mode p cfg o last
    Restricted.Scoped.Trail profile p cfg config mode m (pre ++ [last]) →
    (m.busy = false → ∀ w, m.state.windows[o]? = some w →
      w.host.route.root = none ∨ w.renewal = .done ∨ w.host.route.behind = true) ∧
    ∀ s, last.source? p cfg true = some s →
      (did .kept → ∀ v w, s.state.windows[o]? = some v → m.state.windows[o]? = some w → w.host.route.Tags v.host.route) ∧
      (did .withdrawn → ∀ w, m.state.windows[o]? = some w →
        w.host.route.root = none ∧ w.host.route.editor = none ∧ w.host.route.behind = true) ∧
      ∀ picture, did (.drawn picture) →
        ∃ t x w, Restricted.Scoped.Trail.offered? profile mode p s = some t ∧ History.slot? p t o = some x ∧
          m.state.windows[o]? = some w ∧
          (∀ v, s.state.windows[o]? = some v → x.2.host.route.Tags v.host.route) ∧
          ((History.offeredWindow (History.remodelled p t) x.2).renewal = .due →
            w.host.route.behind = false ∧ (x.2.host.route.Outdated → w.host.route.Renewed))

/-- PRIMARY SPEC
H-10, T-3. What `single_line_editor` says for the other launches also holds for an application with a grant for each clipboard
transfer. In each window of each machine that it reaches, the text of the editor of a field of one line and each step that
undo or redo can bring back have no line end, and `Field.singleLine` leaves them as they are. That includes every text that
was pasted with a grant. -/
def scoped_line_editor : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Restricted.Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Restricted.Scoped.Config μ) (m : Machine σ μ ε ρ lim) (entries : List (History.Entry σ μ ε ρ lim)),
    Restricted.Scoped.Trail profile p cfg config .ordinary m entries →
    ∀ (o : WindowRoster.Owner) (w : WindowState μ lim) (ed : Route.Editor lim), m.state.windows[o]? = some w →
      w.host.route.editor = some ed →
      ∀ b ∈ ed.input.history.current :: ed.input.history.past ++ ed.input.history.future,
        (∀ c ∈ b.text.toList, ¬Unicode.LineEnd c) ∧ Field.singleLine b.text = b.text

/-- PRIMARY SPEC
H-5, H-10. What `single_line_seated` says for the other launches also holds for an application with a grant for each clipboard
transfer. An editor of one line is there only while a text field of the presented tree has the keyboard, and this view is
alive. So no text stays in an editor that nobody sees. -/
def scoped_line_seated : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Restricted.Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Restricted.Scoped.Config μ) (m : Machine σ μ ε ρ lim) (entries : List (History.Entry σ μ ε ρ lim)),
    Restricted.Scoped.Trail profile p cfg config .ordinary m entries →
    ∀ (o : WindowRoster.Owner) (w : WindowState μ lim), m.state.windows[o]? = some w → w.host.route.editor.isSome = true →
      ∃ view, Route.focused w.host.route = some view ∧ view.node.source.kind = .textField ∧
        (Lifecycle.owner? w.host.route.session view.id).isSome = true

/-- PRIMARY SPEC
X-6, H-10. What `single_line_password` says for the other launches also holds for the sign-in program with a grant for each
clipboard transfer. A secret with the text of the editor, or with a step of its undo history, gives back that very text when
the field makes its editor from it. -/
def scoped_line_password : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (config : Restricted.Scoped.Config Login.Msg) (m : Login.Machine lim)
    (entries : List (History.Entry Login.Model Login.Msg Empty Unit lim)),
    Restricted.Scoped.Trail profile (Login.program account check) cfg config .ordinary m entries →
    ∀ (o : WindowRoster.Owner) (w : WindowState Login.Msg lim) (ed : Route.Editor lim), m.state.windows[o]? = some w →
      w.host.route.editor = some ed →
      ∀ b ∈ ed.input.history.current :: ed.input.history.past ++ ed.input.history.future,
        (Login.Secret.typed b.text).holds b.text = true

end LeanGtk.Spec

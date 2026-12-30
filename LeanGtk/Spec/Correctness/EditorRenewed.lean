import LeanGtk.App.EditorRenewed

/-! # A new view makes an editor of a secret again that began with an old one
(Plan.md §4.6 H-5, H-10, §4.9 X-6, review/PLAN.md §4b.stale.focus)

If the program has said something and the next view could not be made, the old view stays on the screen. A field that gets the
keyboard then begins with a text that the program has replaced long ago. -/

namespace LeanGtk.Spec
open Presented

/-- PRIMARY SPEC
H-5, H-10, X-6. The editor of a secret that began with an old view does not outlive the next new view, whatever was typed into
it. Take any run of any program with a set of windows, and any window. The run is ordinary, or restricted by a profile that
allows kinds of requests. **The default restricted launch on X11**, with a grant for each clipboard transfer
(`Windows.Restricted.Scoped.Trail`), is not covered by this statement or by another.

1. The router knows whether the view on the screen is out of date. Whenever the machine can take an input, the window shows
nothing, or it shows the last thing that the program has said, or its router has the mark `behind`.
2. A turn without a view of this window does not remove that mark. It leaves each editor of one line with the mark that it
had, whatever was typed, pasted or undone. An editor that is made in this turn is marked if the view was out of date before
the turn. The same is true for the input of a turn that does draw the window. If the turn withdraws the view
(`presentation_withdrawn`), then no editor is left at all, and the router waits for the next view.
3. After a view that is new the router no longer takes the screen for out of date. If the editor of a secret was marked before
the view, then the field with the keyboard, if it is one for a secret, has an editor that has just begun: with the text that
the new view declares, the caret at its end, no selection, no history and no mark. Nothing of the marked editor is left, not
even whether its text was that of the new view.

A view is new if the program has said something since the last one and its declaration was accepted. The mark is also on
ordinary fields, but there it changes nothing: they are compared with the new view as before. Nothing is said about fields with
several lines. -/
def editor_renewed : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) (pre : List (Windows.History.Entry σ μ ε ρ lim))
    (last : Windows.History.Entry σ μ ε ρ lim) o,
    let did := Windows.History.Did profile mode p cfg serialize o last
    Windows.History.Run profile p cfg mode serialize m (pre ++ [last]) →
    (m.busy = false → ∀ w, m.state.windows[o]? = some w →
      w.host.route.root = none ∨ w.renewal = .done ∨ w.host.route.behind = true) ∧
    ∀ s, last.source? p cfg serialize = some s →
      (did .kept → ∀ v w, s.state.windows[o]? = some v → m.state.windows[o]? = some w → w.host.route.Tags v.host.route) ∧
      (did .withdrawn → ∀ w, m.state.windows[o]? = some w →
        w.host.route.root = none ∧ w.host.route.editor = none ∧ w.host.route.behind = true) ∧
      ∀ picture, did (.drawn picture) →
        ∃ t x w, Windows.History.offered? profile mode p s = some t ∧ Windows.History.slot? p t o = some x ∧
          m.state.windows[o]? = some w ∧
          (∀ v, s.state.windows[o]? = some v → x.2.host.route.Tags v.host.route) ∧
          ((Windows.History.offeredWindow (Windows.History.remodelled p t) x.2).renewal = .due →
            w.host.route.behind = false ∧ (x.2.host.route.Outdated → w.host.route.Renewed))

end LeanGtk.Spec

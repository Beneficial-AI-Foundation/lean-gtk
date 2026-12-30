import LeanGtk.App.EditorHistory

/-! # No old view replaces what a person typed (Plan.md §4.6 H-5, H-10, §4.9 X-6, review/PLAN.md §4b.stale)

A window is drawn again for many reasons that are not the program's: a new size, a new scale, an exposed window, a request
for the focus. Such a view shows the texts that the program had before. -/

namespace LeanGtk.Spec
open Presented

/-- PRIMARY SPEC
H-5, H-10, X-6. A view replaces the text of an editor only if the program has said something since the last one. Take
any run of any program with a set of windows, started without a profile or with one whose clipboard is allowed by
class alone, and two views of one window with none between them. Assume that no entry after the first view brought a
new declaration of a changed model. With local state no entry may have processed a message either, because such a
message changes the view too. What lies between can be a view that failed, a declaration that was refused, a rejected
call, a new size or scale, and anything typed. Then each editor that is there before and after the second view is the
same: its text, its caret, its selection, its history and everything else of the field with one line, and the text,
caret, selection and history of each field with several lines. The state before the view is the one after all input of
that turn.

The statement assumes that the same view has the keyboard before and after. It does not say that an editor stays: a field
that is not in the second view loses its editor. An editor that is made between the two views starts from the text of the first,
and nothing is said here about a declaration that is new.

The default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`), has its own statement, `scoped_editor_kept`. -/
def editor_kept : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) (pre mid : List (Windows.History.Entry σ μ ε ρ lim))
    (first last : Windows.History.Entry σ μ ε ρ lim) o picture picture',
    let did := Windows.History.Did profile mode p cfg serialize o
    Windows.History.Run profile p cfg mode serialize m (pre ++ first :: mid ++ [last]) →
    did first (.drawn picture) → (∀ e ∈ mid, did e .kept) → did last (.drawn picture') →
    (∀ e ∈ mid ++ [last], Windows.History.Silent profile mode p cfg serialize e) →
    ∃ machine x w,
      (last.source? p cfg serialize).bind (Windows.History.offered? profile mode p) = some machine ∧
      Windows.History.slot? p machine o = some x ∧ m.state.windows[o]? = some w ∧
      (w.host.route.focus = x.2.host.route.focus → x.2.host.route.Keeps w.host.route)

end LeanGtk.Spec

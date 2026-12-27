import LeanGtk.Backend.Win.Loop

/-! # The filter of a Win32 file dialog (Plan.md §4.11 C-1 and C-3, docs/requests-plan.md §5.8)

What the shim is told about the types of a request, and what the loop does with the path that comes back.
That a grant itself names a file of these types is in `Security/DialogTypes`. That Windows shows only such
files is outside these statements, and so is the content of a file. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
C-3. For a request for files with types that can be used, the filter of the Win32 dialog, cut at every
semicolon, is exactly the list of the types, each after a star and a dot. It has at most 303 characters,
and all are ASCII letters or digits, stars, dots or semicolons; so it has no bar, which divides filters
elsewhere, and no zero, which would end the text early. The types themselves are letters and digits only,
so no type can widen the filter. The extension for a name without one is the first type when a file is
saved, and otherwise empty. Without types, and for a folder, both are empty, and the shim then tells
Windows nothing, as before there were types. -/
def win_dialog_filter : Prop :=
  (∀ d : DialogRequest, d.validTypes = true → d.mode ≠ .directory → d.types ≠ [] →
    ((Win.Dialog.pattern d).split ';').toList.map (·.copy) = d.types.map ("*." ++ ·)) ∧
  (∀ d : DialogRequest, d.validTypes = true →
    (Win.Dialog.pattern d).toList.length ≤ 303 ∧
    (∀ c ∈ (Win.Dialog.pattern d).toList, c.isAlphanum = true ∨ c = '*' ∨ c = '.' ∨ c = ';') ∧
    (∀ t ∈ d.types, ∀ c ∈ t.toList, c.isAlphanum = true) ∧
    ∀ c ∈ (Win.Dialog.extension d).toList, c.isAlphanum = true) ∧
  (∀ (d : DialogRequest) (t : String) (rest : List String), d.types = t :: rest →
    Win.Dialog.extension d = if d.mode = .saveFile then t else "") ∧
  ∀ d : DialogRequest, d.types = [] ∨ d.mode = .directory →
    Win.Dialog.pattern d = "" ∧ Win.Dialog.extension d = ""

/-- PRIMARY SPEC
C-1, C-3. The Win32 loop shows a dialog only for a request whose list of types can be used. When it fetches
the path of a dialog, it does so for the request that is shown, and whatever Windows gives ends that dialog
with exactly one message to a program that wants it, and never ends the run. The message is a grant only if
the path passes every check, and for files with types the path then ends with a dot and one of them, in
upper or lower case. Otherwise it says that this dialog failed, and one more refusal is counted. -/
def win_dialog_typed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Win.Loop.State σ μ ε ρ τ lim) (t : Instant),
    (∀ serial d deadline next, s.plan t = .ok (.dialog serial d deadline next) → d.validTypes = true) ∧
    ∀ resume, s.plan t = .ok (.chosen resume) →
      ∃ serial d, s.asked = some (serial, d) ∧ ∀ bytes, ∃ n answer, resume bytes = .ok n ∧
        n.asked = none ∧ n.answers = s.answers ++ (s.tells.map (· answer)).toList ∧
        ((∃ g, answer = .selected g ∧ g.dialog = d ∧ n.stats.refused = s.stats.refused ∧
            (d.mode ≠ .directory → d.types ≠ [] →
              ∃ u ∈ d.types, ∃ stem, g.path.toLower = stem ++ "." ++ u.toLower)) ∨
          (answer = .failed d ∧ n.stats.refused = s.stats.refused + 1 ∧
            ∀ b, bytes = some b → ∀ g, Win.Dialog.selection lim d b ≠ .ok g))

end LeanGtk.Spec

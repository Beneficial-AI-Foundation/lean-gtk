import LeanGtk.View.Modifiers
import LeanGtk.Widgets.SecureField

/-! # The secret of a sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4a, docs/login-observer.md)

The text is a private field, so this file is the whole list of what can be done with it: start
without one, take the text of the password field, show the password field, and give it to a check.
Only the check returns something that the rest of a program can read, and that is an `Outcome`.

This helps a reader of a program that is trusted. It is no protection from a program that is not: Lean code can get
around a private constructor.
-/

namespace LeanGtk.Login

/-- The explicit result of an authentication. Nothing else about the secret is released. -/
inductive Outcome where
  | accepted
  | refused
  deriving DecidableEq, Repr

/-- What the user has typed. Neither the text nor its length can be read outside this file. There is
deliberately no `Repr` and no `ToString`. -/
structure Secret where
  private mk ::
  private text : String

namespace Secret

variable {μ : Type}

/-- No secret. -/
def empty : Secret := ⟨""⟩

/-- Take over the text of the password field. -/
def typed (text : String) : Secret := ⟨text⟩

/-- Show the secret in the standard password field, which draws one bullet for each character. An
edit sends the whole new text, already wrapped, so no message holds it as a plain string. -/
def field (s : Secret) (label : String) (changed : Secret → μ) : View μ :=
  SecureField label ⟨s.text,fun text => changed (typed text)⟩

/-- **The declared point of release.** The only function whose result depends on the text and is no
secret itself. -/
def release (s : Secret) (check : String → Outcome) : Outcome := check s.text

/-- The number of characters that the password field shows, for statements about programs. A program
does not need it. -/
def length (s : Secret) : Nat := (Grapheme.clusters s.text).size

/-- Two texts with the same number of characters give password fields that differ in their handlers alone. -/
theorem field_props (a b : Secret) (label : String) (changed : Secret → μ)
    (same : a.length = b.length) :
    (a.field label changed).one.props = (b.field label changed).one.props := by
  simp only [length] at same
  simp only [field,SecureField,ViewM.one,ViewM.nodes,ViewM.emit,A11y.masked,same]
  rfl

end Secret
end LeanGtk.Login

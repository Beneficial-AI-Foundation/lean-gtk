import LeanGtk.App.Login.Secret
import LeanGtk.App.Program
import LeanGtk.App.Restricted
import LeanGtk.View.Builder
import LeanGtk.View.Primitives

/-! # A small sign-in program with two windows (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4a)

The program for which docs/login-observer.md says who learns what about a password. Its model has two
parts. `Public` is everything that the windows show. `Secret` is what the user has typed. `next` and
the views get the public part alone, except for the password field itself. `update` uses the secret in
one place, `Secret.release`, and only when the user asks to sign in.

The check is an argument and a pure function, so the secret never leaves the program as an effect.
The program sends no command at all.
-/

namespace LeanGtk.Login

/-- Where the user stands. -/
inductive Phase where
  | signedOut
  | signedIn
  deriving DecidableEq, Repr

/-- Everything that the program knows besides the secret. -/
structure Public where
  phase : Phase := .signedOut
  /-- The last attempt was refused. It stays until the next attempt, cancel or sign-out. Typing does not
  take it away: whether the text of a field has changed at all would then be visible. -/
  failed : Bool := false
  /-- The number of the password field. Each end of an attempt gives a new field, so that the old
  editor goes, with its undo history. An empty text alone would not do that. -/
  field : Nat := 0
  deriving DecidableEq, Repr

/-- The public part and the secret, side by side. -/
structure Model where
  shown : Public := {}
  secret : Secret := .empty

/-- What the user can ask for. No secret in it. -/
inductive Action where
  /-- Give up and forget what was typed. -/
  | cancel
  /-- Leave the session. -/
  | signOut
  deriving DecidableEq, Repr

/-- The messages of the program. -/
inductive Msg where
  /-- The field with this number has this text now. -/
  | typed (field : Nat) (secret : Secret)
  /-- Sign in with what was typed. -/
  | submit
  | act (action : Action)

/-- The public part after an answer of the check. It sees the answer and not the secret. -/
def Public.answered (s : Public) : Outcome → Public
  | .accepted => {phase := .signedIn,field := s.field+1}
  | .refused => {phase := .signedOut,failed := true,field := s.field+1}

/-- The public part after a request that needs no secret. -/
def Public.next (s : Public) : Action → Public
  | .cancel => match s.phase with
    | .signedOut => {field := s.field+1}
    | .signedIn => s
  | .signOut => {field := s.field+1}

/-- One message. The secret is replaced by an edit of the current field, released by `submit` while
nobody is signed in, and forgotten by every message but an edit. -/
def step (check : String → Outcome) : Msg → Model → Model
  | .typed field secret,m =>
    -- An edit of a field that has gone must not bring a secret back.
    if m.shown.phase = .signedOut ∧ field = m.shown.field then {m with secret} else m
  | .submit,m => match m.shown.phase with
    | .signedOut => {shown := m.shown.answered (m.secret.release check)}
    | .signedIn => {shown := m.shown}
  | .act a,m => {shown := m.shown.next a}

/-- The window with the password field. Only the field gets the secret. -/
def main (account : String) (m : Model) : View Msg :=
  (VStack (spacing := 10) do
    match m.shown.phase with
    | .signedOut =>
      Text s!"Account: {account}"
      m.secret.field "Password" (.typed m.shown.field) |>.id m.shown.field
      Text (if m.shown.failed then "Wrong password." else "Enter your password.")
      HStack (spacing := 8) do
        Button "Sign in" Msg.submit
        Button "Cancel" (Msg.act .cancel)
    | .signedIn =>
      Text s!"Welcome, {account}."
      Button "Sign out" (Msg.act .signOut))
  |>.padding 16

/-- The second window. It gets no secret. -/
def status (s : Public) : View Msg :=
  (VStack (spacing := 10) do
    Text (match s.phase with | .signedOut => "Nobody is signed in." | .signedIn => "Session open.")
    Button "End session" (Msg.act .signOut))
  |>.padding 16

/-- The key of the second window. -/
def statusKey : WindowKey := .named "status"

/-- The program for one account and one check. -/
def program (account : String) (check : String → Outcome) : Program Model Msg Empty Unit where
  init := ({},[])
  update msg m := (step check msg m,[])
  scene m := (Window (match m.shown.phase with | .signedOut => "Sign in" | .signedIn => "Signed in")
    (main account m)).addWindow statusKey "Session" (status m.shown)

/-- The window runtime and a paste into the field. No other class of request is allowed, above all no
write to the clipboard, no application effect and no announcement. -/
def profile : Windows.Restricted.Profile where
  policy := ⟨[.display,.scheduling,.shutdown,.fieldPaste]⟩
  display := by decide
  scheduling := by decide
  shutdown := by decide

/-! ## First facts about the model

They are about the model of the program and not yet about a whole run with its windows. -/

/-- Signing out leaves the same model for every secret: that of a program that never had one. -/
theorem signOut_forgets (check : String → Outcome) (m : Model) :
    step check (.act .signOut) m = {shown := {field := m.shown.field+1}} := rfl

/-- Every message but an edit leaves no secret behind, whether the check accepts it or not. -/
theorem forgets (check : String → Outcome) (msg : Msg) (m : Model)
    (other : ∀ field secret, msg ≠ .typed field secret) : (step check msg m).secret = .empty := by
  cases msg with
  | typed field secret => exact absurd rfl (other field secret)
  | submit => simp only [step]; split <;> rfl
  | act a => rfl

/-- Two edits of the same field are related whatever their texts are. Other messages are related to
themselves alone. -/
inductive Msg.Related : Msg → Msg → Prop where
  | typed (field : Nat) (a b : Secret) : Related (.typed field a) (.typed field b)
  | same (msg : Msg) : Related msg msg

/-- The public part depends on the secret through the answer of the check alone. -/
theorem step_public (check : String → Outcome) (x y : Msg) (a b : Model) (msg : x.Related y)
    (shown : a.shown = b.shown) (answer : a.secret.release check = b.secret.release check) :
    (step check x a).shown = (step check y b).shown := by
  cases msg with
  | typed field s t => simp only [step,shown]; split <;> first | rfl | exact shown
  | same =>
    cases x with
    | typed field s => simp only [step,shown]; split <;> first | rfl | exact shown
    | submit => simp only [step,shown,answer]
    | act action => simp only [step,shown]

end LeanGtk.Login

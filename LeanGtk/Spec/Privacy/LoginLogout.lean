import LeanGtk.App.LoginForgets.Run

/-! # After a logout the machine of the sign-in program has no password (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c)

`login_public_trace` is about what somebody sees. This is about what the machine holds. -/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
X-6, C-5. **When the sign-in program is back at its start and waits for an input, the machine has no text of the password in the places
of `Login.Forgotten`.** These are

* the model of the program;
* each password field in the declared windows, in the tree that gets the input and in the one that the next view is made from;
* the editor of each window: its text, its undo and redo history, and the composition of an input method;
* the inputs, the commands and the messages that wait: there are none;
* the clipboard slot: it holds at most a request to paste into a field.

This is for every run from the launch on, plain or restricted by classes of requests (`.classOnly`), with any check, any number of
sessions before, and any windows, also those that could not be drawn.

**When.** `e` is a call of the driver, `s` the machine that it was given, and after it come only calls that go on with the same work
(`resume`), until the machine waits for an input (`busy = false`). In this time the program has begun a new password field, and what
it shows is again what it showed at the start (`shown = {field := …}`). **A logout gives exactly this**: `Login.signOut_forgets` says
that the model is then `{shown := {field := m.shown.field+1}}`, whatever it was. `login_signOut_forgets` says it without this
condition. "Cancel" gives the same while nobody is signed in. A wrong password does not: the program then shows that it failed.

**Not covered**, so this says nothing about

* the picture on the screen. It is not taken back, and until the next one it may show the old bullets;
* what the pointer or a touch holds, and the view under the pointer. These have the handlers of a view and at most the message of a button.
  No message there has a typed text. This was read in the code and tested (`app.login.trace`), and is not proved;
* transitions and animations that still run;
* the messages for views that come and go (the session of `Lifecycle`). The sign-in program has none;
* labels and handlers other than those of the password field;
* the default restricted launch on X11, with a grant for each transfer (`Windows.Restricted.Scoped.Trail`), Wayland, and a host with a
  single window;
* an application that is ending (`stopping`);
* the memory of the process. What Lean frees is not overwritten, and the system may have copies.

The host has quiet settings (`Login.Quiet`) and brings no edit of the password by itself (`Login.Brings`). The answer to a paste into a
field is not meant by this: it may come at any time. -/
def login_logout_forgets : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m s : Login.Machine lim)
    (pre rest : List (History.Entry Login.Model Login.Msg Empty Unit lim)) (e : History.Entry Login.Model Login.Msg Empty Unit lim),
    Login.Quiet lim cfg.host →
    History.Run profile (Login.program account check) cfg .ordinary serialize m (pre ++ e :: rest) →
    (∀ x ∈ pre ++ e :: rest, Login.Brings x) → (∀ x ∈ rest, Login.attempt x = .resume) →
    e.source? (Login.program account check) cfg serialize = some s →
    m.busy = false → m.state.stopping = false →
    s.state.model.shown.field < m.state.model.shown.field →
    m.state.model.shown = {field := m.state.model.shown.field} → Login.Forgotten m

/-- SECONDARY SPEC
X-6, C-5. **After a logout.** As `login_logout_forgets`, with a condition on the messages alone: the last message that the program
took, from the call `e` on, was the logout. It does not matter which button or service sent it, or what was typed before. The same
places are covered, and the same are not. -/
def login_signOut_forgets : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim)
    (pre rest : List (History.Entry Login.Model Login.Msg Empty Unit lim)) (e : History.Entry Login.Model Login.Msg Empty Unit lim)
    (before : List Login.Msg),
    Login.Quiet lim cfg.host →
    History.Run profile (Login.program account check) cfg .ordinary serialize m (pre ++ e :: rest) →
    (∀ x ∈ pre ++ e :: rest, Login.Brings x) → (∀ x ∈ rest, Login.attempt x = .resume) →
    (e.source? (Login.program account check) cfg serialize).isSome = true →
    Login.took (e :: rest) = before ++ [.act .signOut] →
    m.busy = false → m.state.stopping = false → Login.Forgotten m

end LeanGtk.Spec

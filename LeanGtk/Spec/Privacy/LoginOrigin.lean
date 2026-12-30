import LeanGtk.App.LoginOrigin

/-! # What a machine of the sign-in program keeps (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.inv)

These statements are about one run. They say who can send an edit of the password: the password field and nobody
else. `Login.Related` compares two machines and cannot say this (`login_origin_needed`), so the proof that a turn
keeps the relation needs both.

**Not said.** That a waiting edit carries the text of the editor. That two runs stay related is another statement.

**Which launches.** The runs are those of `Windows.History.Run`: the ordinary X11 launch, and the restricted one that allows
kinds of requests (`.classOnly`). The default restricted launch on X11 is **not covered**. It gives a grant for each transfer
of the clipboard and has a runtime of its own (`Restricted.Scoped`). The hosts with a single window are not covered either.
-/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
X-6, C-5. **Only the password field speaks about the password.** Take any run of the sign-in program with
quiet settings of the host (`Login.Quiet`), with any profile, inputs and answers. The host itself brings no edit of the
password for a window or a field that never had one. Then in the machine at the end:

* each view that a window keeps or that is declared either has no private text, takes no text and never sends an
  edit, or it is a password field of the main window, with the handlers that the program gave it;
* the text of the editor of a field of one line has no line end, now and in each step of its undo history;
* each message that waits for the program is no edit, or it is one from the main window for a field that has existed;
* no subscription, timer or setting of the host sends any other edit.

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_origin : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim)
    (entries : List (History.Entry Login.Model Login.Msg Empty Unit lim)), Login.Quiet lim cfg.host →
    History.Run profile (Login.program account check) cfg .ordinary serialize m entries →
    (∀ e ∈ entries, e.Brings fun model => Login.Sent model.shown.field) →
    m.Every (Login.Held m.state.model.shown.field) (Login.Sent m.state.model.shown.field)

/-- PRIMARY SPEC
X-6. **The relation of two machines alone is not enough.** Let every window of two related machines hear the same
additional subscriptions, whatever these send. The machines are still related. If a window is open and one of the
subscriptions can send an edit that this window must not send, then no run of the program with quiet settings reaches such a
machine: it does not have what `login_origin` says. -/
def login_origin_needed : Prop :=
  ∀ {lim : Limits} (subs : List (Sub Login.Msg)) (m n : Login.Machine lim),
    (Login.Related m n → Login.Related (Login.plant subs m) (Login.plant subs n)) ∧
    ∀ (k : Nat) (o : WindowRoster.Owner), m.state.windows[o]?.isSome → (∃ x ∈ subs, ¬x.Gives (Login.Sent k o)) →
      ¬(Login.plant subs m).Every (Login.Held k) (Login.Sent k)

/-- SECONDARY SPEC
X-6. The ordinary settings of the host are quiet, so `login_origin` holds for them. -/
def login_origin_settings : Prop := ∀ lim : Limits, Login.Quiet lim {}

end LeanGtk.Spec

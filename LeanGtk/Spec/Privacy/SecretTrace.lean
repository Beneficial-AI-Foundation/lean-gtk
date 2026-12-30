import LeanGtk.App.LoginTrace

/-! # Whole runs of the sign-in program with two passwords (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c)

`login_public_trace` is what milestone 8 is for. It joins the statements about one call (`Spec/Privacy/LoginStep.lean`) from the launch
to any later moment. `login_trace_inputs` shows that it is about something: passwords that differ are among the inputs it allows.

What the machine still holds after a logout is another question than what an observer sees. `login_logout_forgets`
(`Spec/Privacy/LoginLogout.lean`) answers it. -/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
X-6, C-5. **Whoever watches a whole run of the sign-in program learns nothing of the password but its number of characters and the
answers of the check.** This is for two launches on X11: the ordinary one, and the restricted one that allows kinds of requests
(`.classOnly`). It is **not** for the default restricted launch on X11, with a grant for each transfer (`Windows.Restricted.Scoped`), not
for Wayland, and not for a host with a single window. The host must bring no edit of the password by itself, as the message of a
service, of a task or of the clipboard (`Login.Attempt.Brings`, which is `Login.Brings` also for a call that is refused). The answer to a
paste into a field is not meant; that text is an input and may differ. **Public** are the number of characters after each edit, and the
number, the order and the kind of the inputs. Public is also whether a limit in bytes refuses a paste or a single character
(`Limits.clipboard`, `secretCharacterBytes`): two texts that differ in this are not compared. **Outside** are physical time, somebody who reads the memory, and the way of the
input through the system before it arrives here.

Two runs have the same account, settings and profile, and their checks may be different functions. Then

* **The launch** gives the same in both: the same error, or the same machine and report.
* **After the launch** compare two finite runs with the same number of calls. A call is an input (`step`), the rest of one (`resume`), or
  an action of the host between them, and one that was refused counts too. If each call of the first run may stand for that of the
  second (`Login.Together`), the two lists of observations are equal, entry by entry. So the pictures, titles, accessibility, focus,
  requests and errors are equal, a call is refused in both or in neither, with the same error, and the program ends in both
  at the same call or in neither. Afterwards the machines are related, and both have to go on with `resume` or neither.

**What two calls must have in common** is about what the host tries, never about what comes of it: the same kind, and inputs that
differ in private text alone (`Login.Attempt.Related`).

**What the check releases.** Where the check answers both runs in the same call, the answers must be equal, the first with the first and
so on (`Login.Agree`). This is asked for at those calls alone. It does not ask for equal checks, for checks that agree on other
texts, or for equal numbers of answers. With several attempts, each has its own answer, and each has to be equal. After
a logout a new session follows the same rule: its password may differ from that of the other run again, and from that of the
session before. If an answer differs, the statement says nothing from this call on, but it holds for the runs up to the call before.

The settings of the host are quiet (`Login.Quiet`). -/
def login_public_trace : Prop :=
  ∀ {lim : Limits} (account : String) (c d : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool), Login.Quiet lim cfg.host →
    History.launch profile (Login.program account c) cfg .ordinary serialize =
      History.launch profile (Login.program account d) cfg .ordinary serialize ∧
    ∀ (m n : Login.Machine lim) es fs, History.Run profile (Login.program account c) cfg .ordinary serialize m es →
      History.Run profile (Login.program account d) cfg .ordinary serialize n fs →
      (∀ e ∈ es, (Login.attempt e).Brings) → (∀ e ∈ fs, (Login.attempt e).Brings) →
      Pairs (Login.Together c d) es fs →
        es.map LoginObserver.observe = fs.map LoginObserver.observe ∧ Login.Related m n ∧ m.busy = n.busy

/-- SECONDARY SPEC
X-6. **The statement above is about different passwords, and no run is stuck.** Two runs have reached related machines, by the same
launches as above. In a window the password field has the keyboard, and what it holds is plain in both runs (`Plain`). Then any two
plain texts with the same number of characters, for example two different letters, are inputs that may stand for each other. And
each run can go on with any input: there is a longer run whose last call has tried it.

That the program takes such edits, and does not refuse them all, is not said here. The suite `app.login.trace`
(`Tests/App/SecretTrace.lean`) checks this on real runs. -/
def login_trace_inputs : Prop :=
  ∀ {lim : Limits} (m n : Login.Machine lim), Login.Related m n →
    lim.secretLength * lim.secretCharacterBytes ≤ lim.paragraphBytes → 4 ≤ lim.secretCharacterBytes →
    (∀ (o : WindowRoster.Owner) a b, Login.typing m o = some a → Login.typing n o = some b → a.input.secret = true →
      Plain a.input.buffer.text → Plain b.input.buffer.text →
      ∀ s t, Plain s → Plain t → s.toList.length = t.toList.length →
        Login.Attempt.Related m n (.step (.native o (.text (.commit s)))) (.step (.native o (.text (.commit t))))) ∧
    ∀ (account : String) (c : String → Login.Outcome) (profile : Option Restricted.Profile) (cfg : Runtime.Config Login.Msg lim)
      (serialize : Bool) es, History.Run profile (Login.program account c) cfg .ordinary serialize m es →
      ∀ i, ∃ next e, History.Run profile (Login.program account c) cfg .ordinary serialize next (es ++ [e]) ∧
        e.prior = some m ∧ Login.attempt e = .step i

end LeanGtk.Spec

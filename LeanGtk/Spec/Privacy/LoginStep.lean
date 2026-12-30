import LeanGtk.App.LoginChange
import LeanGtk.App.LoginHost
import LeanGtk.App.LoginHost.Cut
import LeanGtk.App.LoginHost.End
import LeanGtk.App.LoginPublish
import LeanGtk.App.LoginRun
import LeanGtk.App.LoginTurn.Accept
import LeanGtk.App.LoginTurn.Declare
import LeanGtk.App.LoginTurn.Shift
import LeanGtk.App.LoginTurn.Turn

/-! # Two runs with different passwords stay related (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.step)

`login_public_step` is the result: one call of `step` or of `resume`, for a whole machine. The other statements are its parts, or
what it asks of a machine: the actions of the host between two turns, what one window does with an input and its messages, the
publication of a window, and the steps around them. docs/login-observer.md says for each part of a turn which one covers it.

**Not said.** Which launch is covered depends on the statement. Those about one window or two machines hold for each machine
that has their conditions. That a run gives such a machine is proved for `Windows.History.Run` alone: the ordinary X11 launch,
and the restricted one that allows kinds of requests (`.classOnly`). The default restricted launch on X11 (`Restricted.Scoped`)
has a grant for each transfer of the clipboard and other functions for a turn and for a paste. It is **not covered**, and
neither are the hosts with a single window. -/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
X-6, C-5. **Every action of the host between two turns keeps two runs related and shows the same.** The action is any
`History.Change`: the answer to a request for the clipboard, the text for a paste or its absence, a drop of files, the
choice of the clock, an interruption, and the end of a request that nobody waits for. The two actions may differ in
the text of a paste (`Login.Change.Related`). If the first run does it, the second does it too, the machines are related
afterwards and the observer sees the same. If the first run refuses it, the second refuses it with the same
error, and the observer sees the same. The host's functions must not look at a private text (`Login.Discreet`).

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_step_changes : Prop :=
  ∀ {lim : Limits} (m n : Login.Machine lim), Login.Related m n →
    (∀ (o : WindowRoster.Owner) v, m.state.windows[o]? = some v → Login.Discreet lim v.cfg.host) →
    ∀ c d, Login.Change.Related m n c d →
      (∀ m', History.Between m c m' → ∃ n', History.Between n d n' ∧ Login.Related m' n' ∧
        LoginObserver.look .host {} m' = LoginObserver.look .host {} n') ∧
      ∀ e, Login.changes m c = .error e → Login.changes n d = .error e ∧
        LoginObserver.look (.rejected e) {} m = LoginObserver.look (.rejected e) {} n

/-- SECONDARY SPEC
X-6. `Login.changes` in the statement above is the relation of the histories: it succeeds with exactly the machines that
`History.Between` allows. -/
def login_changes_exact : Prop :=
  ∀ {lim : Limits} (m n : Login.Machine lim) (c : History.Change Login.Msg lim),
    History.Between m c n ↔ Login.changes m c = .ok n

/-- PRIMARY SPEC
X-6, C-5. **One input and one portion of messages in a window.** Two machines are related. The same window is open in both and
gets an input: an event, the answer to a paste, a reading of the clock, the answer to a task or an effect, the appearance, a
new scale, or messages that come back. The two inputs may differ in the private text alone (`Host.InputAlike`). The window
does what a turn does with it before the picture: it takes the input (a restricted profile may forbid a cut), then the program
takes one portion of messages, and then come animations, scrolling, size and focus. If the check gives both runs the same
answers, then

* the errors, refusals, requests for the clipboard and the number of messages without room are equal after the input;
* the two windows differ in the private text alone after the portion, and so do the messages that the program has taken;
* the public models are equal, and both secrets have the same outline in the password field.

**What it asks of a window.** The handlers are those of the program and the views are plain (`Route.State.Ready`), which
`login_route_run` proves for every run, and the window hears no subscription. `login_step_run` proves both for each machine of a
run at which a budget begins, also with a restricted profile.

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_step_window : Prop :=
  ∀ {lim : Limits} (account : String) (c d : String → Login.Outcome) (profile : Option Restricted.Profile)
    (m n : Login.Machine lim) (o : WindowRoster.Owner) (v w : WindowState Login.Msg lim) (k : Nat)
    (i j : HostInput Login.Msg Unit) (drive : Scheduler.Drive), Login.Related m n → m.state.windows[o]? = some v →
    n.state.windows[o]? = some w → Login.Quiet lim v.cfg.host → v.subscriptions = [] →
    v.host.route.Ready (Login.Held k o) → w.host.route.Ready (Login.Held k o) →
    Host.InputAlike (Login.Msg.Alike lim) v.host.route w.host.route i j →
      let x := Login.taken profile account c (m.single v) i drive
      let y := Login.taken profile account d (n.single w) j drive
      (Login.intake profile account c (m.single v) i).Alike (Login.Msg.Alike lim)
        (Login.intake profile account d (n.single w) j) ∧
      (Login.answers c m.state.model x.processed = Login.answers d n.state.model y.processed →
        x.Alike (Login.Msg.Alike lim) y ∧
        Login.WindowAlike {x.state with model := ()} {y.state with model := ()} ∧
        x.state.model.shown = y.state.model.shown ∧ x.state.model.secret.Alike lim y.state.model.secret)

/-- PRIMARY SPEC
X-6. **The editor of the password and the secret of the program stay in step in both runs or in neither.** The text of the
editor is the one that the program has, or will have when all waiting messages have arrived (`Login.level`, which is
`Login.settled` for a window of a machine). If that has the same answer in both runs before an input and a portion of messages,
it has the same answer after it. This decides whether the next picture keeps the editor with its caret. The checks may answer
differently here.

**It is for every input.** Most inputs leave the keyboard in its field (`Login.Kept`): a text, a key other than Tab, the answer to
a paste, the clock, the answer of a task, and all that does not reach the router. The clock and a task must bring no edit of the
password. Tab, the pointer and an event of the window may give the keyboard to another field, whose editor begins with the text
on the screen. For them the statement asks that no message waits in the window and that the screen shows the text of the
program, or the route knows that the screen is behind (`Login.Shown`).

**What it asks**, besides the conditions of `login_step_window`, for both runs or for the first of two related ones:
* every text field on the screen tells the program its text;
* while a protected button is held, the command that its press kept is no edit of the password (`Route.State.Vowed`);
* no waiting edit is for a later field than that of the program;
* every waiting message reaches the program (`Login.Arrives`). A message may belong to a view, as the one of a button that a
  screen reader presses, and that view is still there;
* the field with the keyboard is the one whose edits the program takes, or the secret is about to be empty (`Login.Current`);
* no later input brings an edit.

`login_step_run` proves all but the last for each machine of a run at which a budget begins. The later inputs come from the
publication, and `login_step_publish` proves for one window that they are no edits. That each input is of one of the two kinds is
`login_step_shown`.

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_step_level : Prop :=
  ∀ {lim : Limits} (account : String) (c d : String → Login.Outcome) (profile : Option Restricted.Profile)
    (m n : Login.Machine lim) (o : WindowRoster.Owner) (v w : WindowState Login.Msg lim)
    (i j : HostInput Login.Msg Unit) (later later' : List (Host.Pending Login.Msg)) (drive : Scheduler.Drive),
    Login.Related m n → m.state.windows[o]? = some v → n.state.windows[o]? = some w → Login.Quiet lim v.cfg.host →
    v.subscriptions = [] → v.host.route.Ready (Login.Held m.state.model.shown.field o) →
    w.host.route.Ready (Login.Held m.state.model.shown.field o) →
    v.host.route.Vowed Login.Msg.Plain → w.host.route.Vowed Login.Msg.Plain →
    (∀ r, v.host.route.root = some r → r.Each Login.Telling) → (∀ r, w.host.route.root = some r → r.Each Login.Telling) →
    Host.InputAlike (Login.Msg.Alike lim) v.host.route w.host.route i j →
    (Login.Kept v.host i ∨ (∃ e, i = .native e) ∧ Login.Shown m.state.model v.host ∧ Login.Shown n.state.model w.host) → Pairs (Host.Pending.Alike (Login.Msg.Alike lim)) later later' →
    (∀ x ∈ later, x.message.Plain) → Login.Timely m.state.model.shown.field (Login.waiting v.host i.unread) →
    Login.Arrives v.host i.unread → Login.Current m.state.model v.host i.unread → Login.Current n.state.model w.host j.unread →
    Login.level m.state.model v.host (i.unread ++ later) = Login.level n.state.model w.host (j.unread ++ later') →
      let x := Login.taken profile account c (m.single v) i drive
      let y := Login.taken profile account d (n.single w) j drive
      Login.level x.state.model x.state.host ((Login.intake profile account c (m.single v) i).retry ++ later) =
        Login.level y.state.model y.state.host ((Login.intake profile account d (n.single w) j).retry ++ later')

/-- SECONDARY SPEC
X-6. In every run of the sign-in program, each text field on the screen tells the program its new text.

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_step_telling : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim)
    (entries : List (History.Entry Login.Model Login.Msg Empty Unit lim)),
    History.Run profile (Login.program account check) cfg .ordinary serialize m entries →
    ∀ (o : WindowRoster.Owner) (w : WindowState Login.Msg lim), m.state.windows[o]? = some w →
      ∀ r, w.host.route.root = some r → r.Each Login.Telling

/-- PRIMARY SPEC
X-6, C-5. **A window ends, a refused declaration leaves the old view, and the next wake-up.** Two windows differ in the
private text alone. Then both end in the same way: the same tasks are cancelled, with the same errors and equally many
messages. Both keep the old view in the same way. And both want to be woken at the same time and want a picture or not. -/
def login_step_end : Prop :=
  ∀ {lim : Limits} (s t : Runtime.State Login.Model Login.Msg lim) (k : Nat) (o : WindowRoster.Owner),
    s.Alike (Login.Msg.Alike lim) t →
      (Login.Quiet lim s.cfg.host → s.host.route.Ready (Login.Held k o) → t.host.route.Ready (Login.Held k o) →
        (Runtime.shutdown s).Related (Login.Msg.Alike lim) (Runtime.shutdown t)) ∧
      s.keepView.Related (Login.Msg.Alike lim) t.keepView ∧
      ∀ xs ys, Pairs (Host.Pending.Alike (Login.Msg.Alike lim)) xs ys → Runtime.schedule s xs = Runtime.schedule t ys

/-- PRIMARY SPEC
X-6, C-5. **What the statements about one window ask of a machine holds in every run.** The machine is one that a run of the
sign-in program reaches, or the one that has just accepted the next input (`Login.Reached`), with quiet settings, with or
without a restricted profile. Then

* no command waits, and neither a window nor the application hears a subscription;
* in each window the handlers are those of the program, the views are plain and each text field tells the program its text;
* while a protected button is held, the command that its press kept is no edit of the password;
* for each input that waits for a window: every message in it and in the queue of the window reaches the program, none is an edit
  of a later field than that of the program, and the view with the keyboard is not behind the program in a way that counts: its
  field is the one whose edits the program takes, or the secret is about to be empty.

**What it asks of the host.** It brings no edit of the password by itself, not even one for the field of the program now: not as
a message of a service, of a finished task or of the clipboard (`Login.Brings`). The answer to a paste into a field is not meant;
that text is an input and may differ. This is more than `login_origin` asks, and it is needed. An edit of the host can give the
program a secret while the screen still shows an older field. -/
def login_step_run : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim), Login.Quiet lim cfg.host →
    Login.Reached profile account check cfg serialize m →
      (m.waiting = [] ∧ m.state.subscriptions = []) ∧
      ∀ (o : WindowRoster.Owner) (w : WindowState Login.Msg lim), m.state.windows[o]? = some w →
        w.subscriptions = [] ∧ w.host.route.Ready (Login.Held m.state.model.shown.field o) ∧
        (∀ r, w.host.route.root = some r → r.Each Login.Telling) ∧ w.host.route.Vowed Login.Msg.Plain ∧
        ∀ i, (o,i) ∈ m.todo → Login.Arrives w.host i.unread ∧
          Login.Timely m.state.model.shown.field (Login.waiting w.host i.unread) ∧
          Login.Current m.state.model w.host i.unread

/-- PRIMARY SPEC
X-6, C-5. **The publication of a window.** At the end of a turn the publisher draws a window, or gives it only a new
focus, or keeps the old view because the declaration was refused, or withdraws it because a password field is gone and the new
view cannot be drawn, or ends the window (`History.paint`). Two windows differ
in the private text alone, and so do their declarations. Then the publisher does the same with both:
* Nobody can tell the two results apart: the same picture and title, the same focus and errors, the same tasks to cancel, and
  equally many messages of views that come or go, which differ in the private text alone.
* No message that the publication leaves is an edit of the password.
* **The editor of the password stays in both runs or in neither**, so the caret shows nothing. After the publication the text
  of the editor is the secret of the program in both runs or in neither (`Login.level`), whatever messages wait for other
  windows that are no edits.

**What it asks**, besides quiet settings and a window without waiting messages (the publisher runs only when nothing waits):
* before the publication the editor is in step with the secret in both runs or in neither (`login_step_level` keeps that);
* what `Login.Drawable` says of each run: the declaration is that of the program, for its model of now or an older one. If the
  window is up to date or gets a new view, it has the private text of now. So has the view on the screen if the window is up to
  date and nothing has to be drawn.

Except for the editor that is in step, all this holds in every run with quiet settings (`login_step_drawable`). -/
def login_step_publish : Prop :=
  ∀ {lim : Limits} (account : String) (a b : Login.Model) (o : WindowRoster.Owner) (v w : WindowState Login.Msg lim)
    (x y : WindowRoster.Slot Login.Msg) (failed changed : Bool) (native : WindowKey → List (Sub Login.Msg)),
    Login.WindowAlike v w → Login.DeclaredAlike lim x.window y.window → Login.Quiet lim v.cfg.host → v.subscriptions = [] →
    (∀ key, native key = []) → v.host.queue.items.toList = [] →
    Login.Drawable account a o failed changed v x.window → Login.Drawable account b o failed changed w y.window →
    Login.level a v.host [] = Login.level b w.host [] →
      let p := History.paint .ordinary failed changed native (x,v)
      let q := History.paint .ordinary failed changed native (y,w)
      p.Related (Login.Msg.Alike lim) q ∧ Login.WindowAlike p.state q.state ∧
      (∀ z ∈ p.state.host.queue.items.toList ++ p.retry, z.message.Plain) ∧
      ∀ later later', Pairs (Host.Pending.Alike (Login.Msg.Alike lim)) later later' → (∀ z ∈ later, z.message.Plain) →
        Login.level a p.state.host later = Login.level b q.state.host later'

/-- PRIMARY SPEC
X-6, C-5. **What the publication of a window asks holds in every run.** The machine is one that a run of the sign-in program
reaches with quiet settings, or the one that has just accepted the next input (`Login.Reached`), with or without a restricted
profile. The input and its messages are worked off (`History.staged`), and nothing waits any more, so the publisher runs. Then
for each window that it selects (`History.selection`):

* The window has quiet settings, hears no subscription, gets none, and no message waits in it.
* The handlers and the views are those of the program (`Login.Drawable.ready`).
* If the declaration was accepted, it is that of the program for its model of now or for an older one. A window that is up to
  date, or that gets a new view, has the private text of now, in the declaration and on the screen.

So `login_step_publish` applies to each window of such a run as it stands. It covers also a window that the host closed and
opened again after a limit had refused a declaration: that window knows that its declaration is an old one.

The default restricted launch on X11 (`Windows.Restricted.Scoped.Trail`) is not covered. The host must bring no edit of the password by
itself (`Login.Brings`), as in `login_step_run`. -/
def login_step_drawable : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim), Login.Quiet lim cfg.host →
    Login.Reached profile account check cfg serialize m →
      let p := Login.program account check
      let next := (History.staged profile .ordinary p m).1
      next.busy = false → (∀ key, History.heard p next key = []) ∧
        ∀ x ∈ (History.selection p next).2.2.1.toList,
          Login.Drawable account next.state.model x.1.owner (History.refused p next) (History.remodelled p next) x.2 x.1.window ∧
          Login.Quiet lim x.2.cfg.host ∧ x.2.subscriptions = [] ∧ x.2.host.queue.items.toList = []

/-- PRIMARY SPEC
X-6, C-5. **The start of a turn: an input is accepted** (`Windows.accept`). `m` is a machine that a run of the sign-in program
reaches with quiet settings, with or without a restricted profile, and `n` is related to it. No input is being worked on. The two
inputs may stand for each other (`Login.Input.Related`). Then both machines accept, with the same errors, and are related
afterwards, or both refuse with the same error. This is for every kind of input, also for the clock, whose timers may send
messages, and for a screen reader.

The conditions on the run and on the settings are for one of the two machines alone. What the turn does with the accepted input is in
the other statements of this group. -/
def login_step_accept : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m n : Login.Machine lim), Login.Quiet lim cfg.host →
    Login.Discreet lim cfg.host → Login.Reached profile account check cfg serialize m → m.busy = false → Login.Related m n →
    ∀ i j, Login.Input.Related m n i j →
      Both (fun x y => x.2 = y.2 ∧ Login.Related x.1 y.1) (accept m i) (accept n j)

/-- PRIMARY SPEC
X-6, C-5. **The new declaration** (`History.selection`). At the end of a turn the program declares its windows for its model of
now. Two related machines get the same result, whatever their two checks say: the same windows open and close, those that are open
afterwards are the same and in the same order, their states and their declarations differ in the private text alone, and if a
limit refuses the declaration, it does so in both, with the same error.

This is about any two related machines. It does not say that the declaration is accepted. -/
def login_step_declare : Prop :=
  ∀ {lim : Limits} (account : String) (c d : String → Login.Outcome) (m n : Login.Machine lim), Login.Related m n →
    let x := History.selection (Login.program account c) m
    let y := History.selection (Login.program account d) n
    Pairs (Login.DeclaredAlike lim) x.1.windows y.1.windows ∧
    (x.2.1.state = y.2.1.state ∧ x.2.1.added = y.2.1.added ∧ x.2.1.removed = y.2.1.removed) ∧
    Pairs (fun a b => a.1.owner = b.1.owner ∧ Login.DeclaredAlike lim a.1.window b.1.window ∧
      a.2.Alike (Login.Msg.Alike lim) b.2) x.2.2.1.toList y.2.2.1.toList ∧
    x.2.2.2 = y.2.2.2

/-- PRIMARY SPEC
X-6, C-5. **The last steps of a turn** (`closing`): the next wake-up, the end of the program, the shape of the pointer and the
requests for a paste, which a restricted profile may refuse. `m` and `n` are related and their outputs so far are alike. Then the
machines stay related, the observer sees the same after any call, and the answer to whether another turn is allowed is the
same (`Machine.permit`).

These steps come at the end of every turn (`History.afterStage_closing`), however the host stages a paste. -/
def login_step_close : Prop :=
  (∀ {lim : Limits} (m n : Login.Machine lim), Login.Related m n →
    (∀ (o : WindowRoster.Owner) v, m.state.windows[o]? = some v → Login.Discreet lim v.cfg.host) →
    ∀ (profile : Option Restricted.Profile) (waits : Bool) (a b : Windows.Output Login.Msg Empty),
      a.Alike (Login.Msg.Alike lim) b →
      let x := closing profile (m,a) waits
      let y := closing profile (n,b) waits
      Login.Related x.1 y.1 ∧ x.2.Alike (Login.Msg.Alike lim) y.2 ∧ x.1.permit x.2 = y.1.permit y.2 ∧
        ∀ call, LoginObserver.look call x.2 x.1 = LoginObserver.look call y.2 y.1) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (portion : Machine σ μ ε ρ lim × Windows.Output μ ε),
    History.afterStage profile mode p portion = closing profile (History.beforeOutput profile mode p portion) portion.1.busy

/-- SECONDARY SPEC
X-6. **No command waits for the end of a turn.** The sign-in program sends no commands, and its secret field asks for no copy or
cut. In every run with quiet settings no command waits, neither before a turn nor after its input and the messages
(`History.staged`). The step that carries out the waiting commands (`flushCommands`) then does nothing at all, so it cannot show
how long a text in a command is. The second flush, after the last window has closed, is not in this statement. -/
def login_step_commands : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim), Login.Quiet lim cfg.host →
    Login.Reached profile account check cfg serialize m →
      let next := (History.staged profile .ordinary (Login.program account check) m).1
      (m.waiting = [] ∧ next.waiting = []) ∧
        ∀ out : Windows.Output Login.Msg Empty, History.flushCommands profile next out = (next,out)

/-- SECONDARY SPEC
X-6. **What `login_step_level` asks of an input holds in every run.** Each input that waits leaves the keyboard in its field and
brings no edit of its own from a timer or a task (`Login.Kept`), or it is an event, no message waits in its window, and the screen
shows the text of the program or the route knows that it is behind (`Login.Shown`). The machine is one that `Login.Reached` names,
with quiet settings and a host that brings no edit of the password (`Login.Brings`).

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_step_shown : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim), Login.Quiet lim cfg.host →
    Login.Reached profile account check cfg serialize m →
    ∀ (o : WindowRoster.Owner) (w : WindowState Login.Msg lim), m.state.windows[o]? = some w → ∀ i, (o,i) ∈ m.todo →
      Login.Kept w.host i ∨ (∃ e, i = .native e) ∧ Login.Shown m.state.model w.host

/-- PRIMARY SPEC
X-6, C-5. **One call of the runtime shows nothing of the password but its number of characters and the answer of the check.** This
is for two launches of the sign-in program on X11: the ordinary one, and the restricted one that allows kinds of requests
(`.classOnly`). It is **not** for the default restricted launch on X11, with a grant for each transfer
(`Windows.Restricted.Scoped`), not for Wayland, and not for a host with a single window. The host must bring no edit of the
password by itself, as the message of a service, of a task or of the clipboard (`Login.Brings`). The answer to a paste into a field
is not meant; that text is an input and may differ.

**A limit in bytes is public too.** Two pastes may stand for each other only if both have more bytes than `Limits.clipboard` or
neither, and two edits only if both are refused or neither. A character of more than `secretCharacterBytes` bytes is refused where a
plain letter is taken. So passwords with equally many characters are not compared if such a limit parts them.

Two runs have the same account, settings and profile, and their checks may be different functions. Each has reached a machine, and
the two are related: they differ in the characters of the password alone (`Login.Related`). Then

* **`step`**: both runs get inputs that may stand for each other (`Login.Input.Related`). Both calls fail with the same error, and
  the observer sees the same, or both succeed.
* **`resume`**: both runs go on without an input. This cannot fail.

After a call that succeeds (`Login.Turned`) the machines are related again, so the next call can follow. The reports differ in the
password alone. The limits allow another turn in both runs or in neither. And the observer sees the same: pictures, titles,
accessibility, focus, errors, requests, the next wake-up, the end, and the number of messages.

**What it asks besides:**
* The check gives both runs the same answers to the messages that this call has taken. This is the authorized release.
* The settings of the host are quiet (`Login.Quiet`).

**What may be seen:** the number of characters after each edit, and the number, the order and the kind of the inputs. Related inputs
have these in common. -/
def login_public_step : Prop :=
  ∀ {lim : Limits} (account : String) (c d : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m n : Login.Machine lim), Login.Quiet lim cfg.host →
    Login.Related m n →
    (∀ es fs, History.Run profile (Login.program account c) cfg .ordinary serialize m es →
      History.Run profile (Login.program account d) cfg .ordinary serialize n fs →
      (∀ e ∈ es, Login.Brings e) → (∀ e ∈ fs, Login.Brings e) →
      ∀ i j, Login.Input.Related m n i j → i.Gives (fun _ => Login.Msg.Plain) →
        let x := History.advance profile (Login.program account c) m i .ordinary
        let y := History.advance profile (Login.program account d) n j .ordinary
        (∀ a b, x = .ok a → y = .ok b → Login.answers c m.state.model (a.2.processed.map Prod.snd) =
          Login.answers d n.state.model (b.2.processed.map Prod.snd)) →
        Both Login.Turned x y ∧
          ∀ e, x = .error e → LoginObserver.look (.rejected e) {} m = LoginObserver.look (.rejected e) {} n) ∧
    (Login.Reached profile account c cfg serialize m → Login.Reached profile account d cfg serialize n →
      let x := History.proceed profile (Login.program account c) m .ordinary
      let y := History.proceed profile (Login.program account d) n .ordinary
      Login.answers c m.state.model (x.2.processed.map Prod.snd) = Login.answers d n.state.model (y.2.processed.map Prod.snd) →
        Login.Turned x y)

end LeanGtk.Spec

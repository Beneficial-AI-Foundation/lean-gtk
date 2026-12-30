import LeanGtk.App.LoginChange
import LeanGtk.App.LoginHost
import LeanGtk.App.LoginHost.Cut
import LeanGtk.App.LoginHost.End
import LeanGtk.App.LoginPublish
import LeanGtk.App.LoginRun

/-! # Two runs with different passwords stay related (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.step)

**So far this group has the actions of the host between two turns, and what one window does in a turn, with
the publication at its end.** The whole turns, `step` and `resume`, are not proved yet, and docs/login-observer.md says what
they need.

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
error, and the observer sees the same. The host's functions must not look at a private text (`Login.Discreet`). -/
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
run at which a budget begins, also with a restricted profile. -/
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

**It is proved for these inputs** (`Login.Kept`): a text, a key other than Tab, the answer to a paste, and all inputs that do
not reach the router. **It is open** for Tab, the pointer, events of the window, the clock and the answer of a task.

**What it asks**, besides the conditions of `login_step_window`, for both runs or for the first of two related ones:
* every text field on the screen tells the program its text;
* no waiting edit is for a later field than that of the program;
* every waiting message reaches the program (`Login.Arrives`). A message may belong to a view, as the one of a button that a
  screen reader presses, and that view is still there;
* the field with the keyboard is the one whose edits the program takes, or the secret is about to be empty (`Login.Current`);
* no later input brings an edit.

`login_step_run` proves all but the last for each machine of a run at which a budget begins. **The last is not proved for every
run.** Later inputs come from the publication, and that this sends no edit is open. -/
def login_step_level : Prop :=
  ∀ {lim : Limits} (account : String) (c d : String → Login.Outcome) (profile : Option Restricted.Profile)
    (m n : Login.Machine lim) (o : WindowRoster.Owner) (v w : WindowState Login.Msg lim)
    (i j : HostInput Login.Msg Unit) (later later' : List (Host.Pending Login.Msg)) (drive : Scheduler.Drive),
    Login.Related m n → m.state.windows[o]? = some v → n.state.windows[o]? = some w → Login.Quiet lim v.cfg.host →
    v.subscriptions = [] → v.host.route.Ready (Login.Held m.state.model.shown.field o) →
    w.host.route.Ready (Login.Held m.state.model.shown.field o) →
    (∀ r, v.host.route.root = some r → r.Each Login.Telling) → (∀ r, w.host.route.root = some r → r.Each Login.Telling) →
    Host.InputAlike (Login.Msg.Alike lim) v.host.route w.host.route i j → Login.Kept v.host.route i →
    Login.Kept w.host.route j → Pairs (Host.Pending.Alike (Login.Msg.Alike lim)) later later' →
    (∀ x ∈ later, x.message.Plain) → Login.Timely m.state.model.shown.field (Login.waiting v.host i.unread) →
    Login.Arrives v.host i.unread → Login.Current m.state.model v.host i.unread → Login.Current n.state.model w.host j.unread →
    Login.level m.state.model v.host (i.unread ++ later) = Login.level n.state.model w.host (j.unread ++ later') →
      let x := Login.taken profile account c (m.single v) i drive
      let y := Login.taken profile account d (n.single w) j drive
      Login.level x.state.model x.state.host ((Login.intake profile account c (m.single v) i).retry ++ later) =
        Login.level y.state.model y.state.host ((Login.intake profile account d (n.single w) j).retry ++ later')

/-- SECONDARY SPEC
X-6. In every run of the sign-in program, each text field on the screen tells the program its new text. -/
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
* for each input that waits for a window: every message in it and in the queue of the window reaches the program, none is an edit
  of a later field than that of the program, and the view with the keyboard is not behind the program in a way that counts: its
  field is the one whose edits the program takes, or the secret is about to be empty.

**What it asks of the host.** It brings no edit of the password by itself, not even one for the field of the program now: not as
a message of a service, of a finished task or of the clipboard (`Login.Brings`). This is more than `login_origin` asks, and it is
needed. An edit of the host can give the program a secret while the screen still shows an older field. -/
def login_step_run : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim), Login.Quiet lim cfg.host →
    Login.Reached profile account check cfg serialize m →
      (m.waiting = [] ∧ m.state.subscriptions = []) ∧
      ∀ (o : WindowRoster.Owner) (w : WindowState Login.Msg lim), m.state.windows[o]? = some w →
        w.subscriptions = [] ∧ w.host.route.Ready (Login.Held m.state.model.shown.field o) ∧
        (∀ r, w.host.route.root = some r → r.Each Login.Telling) ∧
        ∀ i, (o,i) ∈ m.todo → Login.Arrives w.host i.unread ∧
          Login.Timely m.state.model.shown.field (Login.waiting w.host i.unread) ∧
          Login.Current m.state.model w.host i.unread

/-- PRIMARY SPEC
X-6, C-5. **The publication of a window.** At the end of a turn the publisher draws a window, or gives it only a new
focus, or keeps the old view because the declaration was refused, or ends the window (`History.paint`). Two windows differ
in the private text alone, and so do their declarations. Then the publisher does the same with both:
* Nobody can tell the two results apart: the same picture and title, the same focus and errors, the same tasks to cancel, and
  equally many messages of views that come or go, which differ in the private text alone.
* No message that the publication leaves is an edit of the password.
* **The editor of the password stays in both runs or in neither**, so the caret shows nothing. After the publication the text
  of the editor is the secret of the program in both runs or in neither (`Login.level`), whatever messages wait for other
  windows that are no edits.

**What it asks**, besides quiet settings and a window without waiting messages (the publisher runs only when nothing waits):
* before the publication the editor is in step with the secret in both runs or in neither (`login_step_level` keeps that);
* **not proved for every run** (`Login.Drawable`; a test looks at the text on the screen in real runs): the declaration is that of the program, for its model of
  now or an older one. If the window is up to date or gets a new view, it has the private text of now. So has the view on
  the screen if the window is up to date and nothing has to be drawn.

**One case is known in which the last condition fails.** The program's declaration was refused by a limit, and then the host
closes a window and opens it again. The new window shows the old declaration and counts as up to date. The statement says
nothing about that window until the program declares again. -/
def login_step_publish : Prop :=
  ∀ {lim : Limits} (account : String) (a b : Login.Model) (o : WindowRoster.Owner) (v w : WindowState Login.Msg lim)
    (x y : WindowRoster.Slot Login.Msg) (failed changed : Bool) (native : WindowKey → List (Sub Login.Msg)),
    Login.WindowAlike v w → Login.DeclaredAlike lim x.window y.window → Login.Quiet lim v.cfg.host → v.subscriptions = [] →
    (∀ key, native key = []) → v.host.queue.items.toList = [] →
    Login.Drawable account a o changed v x.window → Login.Drawable account b o changed w y.window →
    Login.level a v.host [] = Login.level b w.host [] →
      let p := History.paint .ordinary failed changed native (x,v)
      let q := History.paint .ordinary failed changed native (y,w)
      p.Related (Login.Msg.Alike lim) q ∧ Login.WindowAlike p.state q.state ∧
      (∀ z ∈ p.state.host.queue.items.toList ++ p.retry, z.message.Plain) ∧
      ∀ later later', Pairs (Host.Pending.Alike (Login.Msg.Alike lim)) later later' → (∀ z ∈ later, z.message.Plain) →
        Login.level a p.state.host later = Login.level b q.state.host later'

end LeanGtk.Spec

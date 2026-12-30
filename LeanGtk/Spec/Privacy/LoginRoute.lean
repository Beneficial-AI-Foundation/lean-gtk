import LeanGtk.App.LoginRoute

/-! # What the router does in two runs of the sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

Two routes are alike if they differ in the characters of a password alone. These statements take one function of the
router each. From alike routes and inputs that may take each other's place, it makes alike routes, the same errors and
the same requests for the clipboard, and it sends equally many messages, which differ in the characters alone.

Both routes keep only views of the sign-in program (`Login.Held`), and the texts of their editors have no line end.
`login_origin` says that this is so in every run with quiet settings.

`login_route` puts them together: one call of the router by its host, whichever it is.

**Not said.** That the runtime above the router keeps the relation is the subject of `Spec.Privacy.LoginStep`. There
`login_step_publish` also says that the editor of the password stays in both runs or in neither when a new view comes
(`State.keepsText`).

**Which launches.** The statements about one function of the router hold for each host that calls it. `login_route_run` is
about the runs of `Windows.History.Run` alone, as `login_origin` is: the default restricted launch on X11, which gives a grant
for each transfer of the clipboard, is **not covered**.
-/

namespace LeanGtk.Spec

open Route

/-- PRIMARY SPEC
X-6, C-5. **A paste.** Two answers of the clipboard come for the same request. If the password field takes them, they give
equal shapes and both or neither are above the limit of the clipboard, and otherwise they are equal (`Route.PasteAlike`).
Then nobody can tell the two routes apart after it, nor what the router has sent. -/
def login_route_paste : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (k : Nat)
    (o : WindowRoster.Owner) (ticket : Nat) (x y : String), cfg.Blind → s.Alike t →
    s.Every (Login.Held k o) → t.Every (Login.Held k o) → PasteAlike s t ticket x y →
      (pasted cfg s ticket x).Alike (Login.Msg.Alike lim) (pasted cfg t ticket y)

/-- PRIMARY SPEC
X-6, C-5. **A text event**, from the keyboard or an input method. If the password field has the keyboard, the two texts may
take each other's place there (`Route.TextAlike`), and otherwise they are equal. Then nobody can tell the two routes apart
after it, nor what the router has sent.

The first route has an editor of one line only while a view has the keyboard (`State.Seated`). This is so in every run
(`single_line_seated`). Without it an editor could stay behind that no view shows, and the same text could be too long for
one of the two. -/
def login_route_text : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (k : Nat)
    (o : WindowRoster.Owner) (now : Instant) (x y : TextEvent), cfg.Blind → s.Alike t →
    s.Every (Login.Held k o) → t.Every (Login.Held k o) → s.Seated → TextsAlike s t x y →
      (native cfg s now (.text x)).Alike (Login.Msg.Alike lim) (native cfg t now (.text y))

/-- PRIMARY SPEC
X-6, C-5. **A key**: a character, a correction, a movement, a dead key, a key of the clipboard, Tab, Enter, a shortcut. If
the password field has the keyboard, the two keys may take each other's place there, and otherwise they are equal
(`Route.EventAlike`). Then nobody can tell the two routes apart after it, nor what the router has sent.

The settings have no shortcut on a key that types, and the program does not listen to keys (`Config.Deaf`).

**Two conditions on the first route**, and every run of the sign-in program with quiet settings has both
(`login_route_run`). An editor of one line is there only while a text field has the keyboard (`State.Seated`). And the view
with the keyboard edits one text, and has no handler for taps if it is a password field (`State.Fielded`). Without that,
Space would press the field and a letter would not. -/
def login_route_keys : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (n : Nat)
    (o : WindowRoster.Owner) (now : Instant) (k l : KeyEvent), cfg.Blind → cfg.Deaf → s.Alike t →
    s.Every (Login.Held n o) → t.Every (Login.Held n o) → s.Seated → s.Fielded → EventAlike s t (.key k) (.key l) →
      (native cfg s now (.key k)).Alike (Login.Msg.Alike lim) (native cfg t now (.key l))

/-- PRIMARY SPEC
X-6, C-5. **What the statements here ask of a route is so in every run.** Take any run of the sign-in program, with quiet
settings of the host, any profile, inputs and answers, where the host itself brings no edit of the password for a window
or a field that never had one. In each window at the end, the views have the handlers of the program, an editor of one line
belongs to the text field with the keyboard, this view has no editor of several lines, and a password field has no handler
for taps. The last part of the statement says more about the tree: no view edits a text of several lines, and no text field
has a handler for taps.

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_route_run : Prop :=
  ∀ {lim : Limits} (account : String) (check : String → Login.Outcome) (profile : Option Windows.Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (serialize : Bool) (m : Login.Machine lim)
    (entries : List (Windows.History.Entry Login.Model Login.Msg Empty Unit lim)), Login.Quiet lim cfg.host →
    Windows.History.Run profile (Login.program account check) cfg .ordinary serialize m entries →
    (∀ e ∈ entries, e.Brings fun model => Login.Sent model.shown.field) →
    ∀ (o : WindowRoster.Owner) (w : Windows.WindowState Login.Msg lim), m.state.windows[o]? = some w →
      w.host.route.Every (Login.Held m.state.model.shown.field o) ∧ w.host.route.Seated ∧ w.host.route.Fielded ∧
        w.host.route.Plain

/-- PRIMARY SPEC
X-6, C-5. **A cut that the clipboard refuses.** Both routes have a text to cut or neither has, and it is never that of the
password field. Then nobody can tell the two routes apart after the refusal, nor what the router has sent. -/
def login_route_refused_cut : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (now : Instant)
    (k : KeyEvent), s.Alike t →
    (cutTarget? s k).isSome = (cutTarget? t k).isSome ∧
    ∀ f g (hit : cutTarget? s k = some f) (hit' : cutTarget? t k = some g),
      (refusedCut cfg s now k f hit).Alike (Login.Msg.Alike lim) (refusedCut cfg t now k g hit')

/-- PRIMARY SPEC
X-6, C-5. **A request for the focus** by the program or an assistive tool. Nobody can tell the two routes apart after it,
and the router sends nothing that differs. -/
def login_route_request_focus : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (id : NodeId), s.Alike t →
    (requestFocus cfg s id).Alike (Login.Msg.Alike lim) (requestFocus cfg t id)

/-- PRIMARY SPEC
X-6, C-5. **The window gets another scale.** The press, the gesture and the pinch that go on are broken off, and the views
hear of it. Nobody can tell the two routes apart after it, nor what the router has sent. -/
def login_route_rescale : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (ratio : Rat), cfg.Blind →
    cfg.Unread → s.Alike t → (rescale cfg s ratio).Alike (Login.Msg.Alike lim) (rescale cfg t ratio)

/-- PRIMARY SPEC
X-6, C-5. **The window ends.** Everything that goes on is broken off, the editor is gone, and each view hears that it has
left. Nobody can tell the two routes apart after it, nor what the router has sent. -/
def login_route_close : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α), cfg.Blind → cfg.Unread →
    s.Alike t → (close cfg s).Alike (Login.Msg.Alike lim) (close cfg t)

/-- SECONDARY SPEC
X-6. Quiet settings of the host are blind for the router, whatever the program listens to, and they decide about the
pointer and about the keyboard without a look at a private text (`Config.Unread`, `Config.FocusBlind`). So the statements
here about such settings apply to them. And nothing hears a key that types, because the sign-in program listens to nothing. -/
def login_route_settings : Prop :=
  ∀ {lim : Limits} (cfg : Host.Config Login.Msg lim), Login.Quiet lim cfg →
    (∀ subs : List (Sub Login.Msg), (Host.routing cfg subs).Blind ∧ (Host.routing cfg subs).Unread ∧
        (Host.routing cfg subs).FocusBlind) ∧
      (Host.routing cfg []).Deaf

/-- PRIMARY SPEC
X-6, C-5. **The clock.** Both routes ask to be woken at the same time, or neither does (`Route.deadline`). So the time at
which the program wakes up tells nothing. And when the clock is read, a long press is recognized, the wait for a second
press ends, and a press on a protected view that lasts too long is broken off, in both routes or in neither. Then nobody can
tell the two routes apart, nor what the router has sent. -/
def login_route_time : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α), s.Alike t →
    deadline s = deadline t ∧ (cfg.Blind → cfg.Unread →
      (expired cfg s).Alike (Login.Msg.Alike lim) (expired cfg t) ∧
      ∀ now : Instant, (clock cfg s now).Alike (Login.Msg.Alike lim) (clock cfg t now))

/-- PRIMARY SPEC
X-6, C-5. **A new view of the program** reaches the router. The two views differ in the private text alone. Then both routes
keep the same press, gesture, pinch, place of the pointer and focus, or break them off. The same views are told that they
came or went. An editor for a password is made in both or in neither, with equally many characters. So nobody can tell the
two routes apart after it, nor what the router has sent.

**One condition, for a fresh view.** The router keeps the editor of the password, with its caret and its undo history, if its
text is that of the view and it did not begin with an old one (`Editor.stale`), and makes a new one otherwise. This has to be
so in both routes or in neither (`State.keepsText`). Without it, one caret could stay where it is and the other go to
the end. **It is not proved here that two alike runs have this.** `login_step_publish` shows it for a window that the publisher
draws, with conditions on what the window knows. A view that is not fresh changes no editor, so it needs no
condition (`editor_kept`). `Login.Related.settled` says it about the text that the program has, and the step from there to
the view belongs to the runtime. A test compares it in two real runs. -/
def login_route_present : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (now : Instant)
    (x y : LaidOut Login.Msg lim) (fresh : Bool), cfg.Blind → cfg.Unread → cfg.FocusBlind → s.Alike t → x.veil = y.veil →
    (fresh = true → s.keepsText x = t.keepsText y) →
      (present cfg s now x fresh).Alike (Login.Msg.Alike lim) (present cfg t now y fresh)

/-- PRIMARY SPEC
X-6, C-5. **The pointer**: movements, buttons, the wheel, a pinch, and events of the window itself, such as the loss of the
input (`Route.spatial`: every event that is no key and no text). Such an event is the same in both runs. Then nobody can tell
the two routes apart after it, nor what the router has sent. The same is true when the pointing device is gone.

A press in the password field puts the caret before one of the bullets, and a drag selects bullets. Where that is depends on
the picture of the field and on the old caret, so on the number of characters and never on the characters. A second or third
press selects no word.

If the message of a button changes while it is held, the router sends the one that the button has when it is let go. This
statement holds for that, because both buttons differ in the private text alone. -/
def login_route_pointer : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (now : Instant), cfg.Blind →
    cfg.Unread → s.Alike t →
      (∀ e : RawEvent, spatial e = true → (native cfg s now e).Alike (Login.Msg.Alike lim) (native cfg t now e)) ∧
      (cancelPointer cfg s now).Alike (Login.Msg.Alike lim) (cancelPointer cfg t now)

/-- PRIMARY SPEC
X-6, C-5. **The whole router.** The settings are quiet settings of the host, as the sign-in program has them. Two routes are
alike, and both are such as every run makes them (`State.Ready`, by `login_route_run`). The host makes one call of the router
in each (`Route.Call`): native events, one or several at once, the loss of the pointing device, an answer of the clipboard, a
reading of the clock, a new view, a refused cut, a request for the focus, the start of a drag, another scale, or the end of
the window. The two calls may take each other's place (`Route.CallAlike`). Then:

* nobody can tell the two routes apart after it, nor what the router has sent;
* both routes ask to be woken at the same time;
* both routes are ready for the next call, if a new view has the handlers of the program and is plain.

**In a group of events** each pair has to be one that may take each other's place when it arrives, after the events before it
in the group (`Route.BatchAlike`). For one event this is `Route.EventAlike`.

**One condition stays with the caller.** For a view that the program has made after its last message, `CallAlike` asks
that the editor of the password stays in both routes or in neither (`State.keepsText`). It is not proved here that two alike
runs have this. See `login_step_publish`. -/
def login_route : Prop :=
  ∀ {lim : Limits} (cfg : Host.Config Login.Msg lim) (s t : State Login.Msg lim SecureAction.State) (k : Nat)
    (o : WindowRoster.Owner) (a b : Call Login.Msg lim), Login.Quiet lim cfg → s.Alike t → s.Ready (Login.Held k o) →
    t.Ready (Login.Held k o) → CallAlike (Host.routing cfg []) s t a b →
      (call (Host.routing cfg []) s a).Alike (Login.Msg.Alike lim) (call (Host.routing cfg []) t b) ∧
      deadline (call (Host.routing cfg []) s a).state = deadline (call (Host.routing cfg []) t b).state ∧
      (a.Fits (Login.Held k o) → (call (Host.routing cfg []) s a).state.Ready (Login.Held k o)) ∧
      (b.Fits (Login.Held k o) → (call (Host.routing cfg []) t b).state.Ready (Login.Held k o))

end LeanGtk.Spec

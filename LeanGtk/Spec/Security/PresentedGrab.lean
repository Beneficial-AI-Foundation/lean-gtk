import LeanGtk.App.Deliveries
import LeanGtk.App.ScopedPresented

/-! # Who holds the pointer (Plan.md §4.6 H-1, H-4, H-8, §3.3, review/PLAN.md §6)

A press chooses a view, and that view holds the pointer until the release. `Trace` lists what every entry
of a real run gave to the targets of the pointer. It is computed from the calls and from the state before
each of them, and never from the grab that is stored after them. So `grab_trace` compares two things.

`grab_continues`, `grab_begins`, `grab_ends` and `grab_quiet` say what one step does, from any state.
`grab_heard` and `grab_speakers` connect the deliveries with the messages of the program.

A cover ends the grab of a protected view and of no other one. An overlay that leaves an ordinary button
enabled leaves it the pointer. A release over the overlay still goes to that button, but it is no tap. A
sheet disables what is behind it, and so it does cancel. -/

namespace LeanGtk.Spec
open Presented

/-- What the grammar of a trace means. Each release and each cancellation answers a press of the same
button on the same lifetime, and between the two nobody but this lifetime was given anything, and only
observations. If the pointer is held, then by the last press, and since then only the holder was given
something. -/
def OnlyOwner {μ : Type} {lim : Limits} (all : List (Grab.Delivery μ lim)) (held : Option Grab.Token) :
    Prop :=
  (∀ pre d rest b, all = pre ++ d :: rest →
    (d.signal = .cancel b ∨ ∃ p tap, d.signal = .up b p tap) →
    ∃ before r p mid, pre = before ++ ⟨r,.down b p⟩ :: mid ∧ r.owner = d.recipient.owner ∧
      ∀ x ∈ mid, Grab.observation x.signal ∧ x.recipient.owner = d.recipient.owner) ∧
  ∀ k, held = some k → ∃ pre r p mid, all = pre ++ ⟨r,.down k.button p⟩ :: mid ∧ r.owner = k.owner ∧
    ∀ x ∈ mid, Grab.observation x.signal ∧ x.recipient.owner = k.owner

/-- PRIMARY SPEC
H-4. In every initialized run of a set of windows, started without a profile or with one whose clipboard is allowed by
class alone, and for each window lifetime, everything that was given to the targets of the pointer is one trace of
presses, observations, releases and cancellations. It is a function of the entries. It begins with nothing held and
ends with what the router of the stored window holds, and with nothing held if the window is gone. So a press ends
with exactly one release or one cancellation, both to the view that it chose, and nobody else is given anything before
that. Views that fail, disappear or are replaced, refused calls, retries, a new scale and the end of the window are
entries of such a run. The default restricted launch, with a grant for each transfer, is in `scoped_grab_trace`. -/
def grab_trace : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ o, let held := (m.state.windows[o]?).bind fun w => Grab.token w.host.route.grab
      ∃ all, Windows.History.Trace profile mode p cfg serialize o entries all ∧
        (∀ other, Windows.History.Trace profile mode p cfg serialize o entries other → other = all) ∧
        Grab.Paired none all held ∧ OnlyOwner all held

/-- PRIMARY SPEC
H-4. The same for one window, and so for embedding, the headless hosts and the X11 host of one window by
`route_last_publication_hosts`. -/
def grab_trace_single : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) model initial (s : Runtime.State σ μ lim) out entries,
    Runtime.History.Run p cfg mode model initial s out entries →
      let held := Grab.token s.host.route.grab
      ∃ all, Runtime.History.Trace mode p entries all ∧
        (∀ other, Runtime.History.Trace mode p entries other → other = all) ∧
        Grab.Paired none all held ∧ OnlyOwner all held

/-- PRIMARY SPEC
H-4, H-8. What an accepted event gives while a view holds the pointer, in any state. If the holder is
still in the presented tree, then it gets the event, and nobody else gets anything, wherever the pointer
is: over another view, outside the window or on the way out. The release of its button ends the grab, and
one that the validator made up is a cancellation. So is one that comes `Limits.secureHold` or longer after the press on a
protected holder, by the stamps of the display (`Grab.Recipient.overheld`). The release is a tap only if the front view at its place
is the holder. If the holder is no longer there, then it gets one cancellation first, and the event does
what it does while nothing is held. -/
def grab_continues : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (e : Event)
    (h : Grab.Held μ lim) (ctx : Grab.Context μ lim), s.grab = some h →
    Route.context cfg s = some ctx →
    ((∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) →
    (∀ q, Grab.refresh ctx h.recipient = some q → q.owner = h.recipient.owner ∧
      match e.raw with
      | .pointer p =>
        if p.action = .up h.button then
          if e.synthetic || q.overheld p then Route.sent cfg s e = [⟨q,.cancel h.button⟩]
          else ∃ tap, Route.sent cfg s e = [⟨q,.up h.button p tap⟩] ∧
            (tap = true → (Grab.pick ctx p.position).map Grab.Recipient.owner = some h.recipient.owner)
        else Route.sent cfg s e = [⟨q,.input e⟩] ∨ Route.sent cfg s e = [⟨q,.chord p⟩]
      | _ => Route.sent cfg s e = [⟨q,.input e⟩]) ∧
    (Grab.refresh ctx h.recipient = none → Route.sent cfg s e =
      ⟨h.recipient,.cancel h.button⟩ :: Route.sent cfg {s with grab := none} e)

/-- PRIMARY SPEC
H-1, H-4. Only a press that hits a view starts a grab. If nothing was held and one input of the display
leaves the pointer held, then the input was a press of that button, and the holder is the view that a
fresh hit finds at its place in the presented tree. So a press that hits nothing starts no grab. -/
def grab_begins : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (raw : RawEvent),
    s.host.route.grab = none →
    ∀ t, Grab.token (Runtime.receiveInput p s (.native raw)).state.route.grab = some t →
      ∃ press place r, raw = .pointer press ∧ press.action = .down t.button ∧
        RawEvent.clamp lim raw = .pointer place ∧
        freshHit (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route place.position = some r ∧
        r.owner = t.owner

/-- PRIMARY SPEC
H-4, H-8, H-9. When a turn ends a grab, from any state. The end of the window gives the holder one
cancellation. A new view gives it nothing or one cancellation. It gives nothing exactly if the scale
stayed, a view with the same identity and lifetime is still eligible at the corner of its own visible
frame, and the policy of protected actions still approves it. For a protected holder this includes that no
other layer lies over any part of it, also none that takes no input, and that it still shows the texts that it
showed at the press. A view that is hidden, disabled, fully
transparent or does not take input, itself or by a view around it, is eligible nowhere. That another view
lies over a holder that is not protected is not asked. -/
def grab_ends : Prop :=
  ∀ {σ μ : Type} {lim : Limits} (s : Runtime.State σ μ lim) (h : Grab.Held μ lim),
    s.host.route.Anchored → s.host.route.grab = some h →
    Runtime.endedSent s = [⟨h.recipient,.cancel h.button⟩] ∧
    (∀ root, let routing := Host.routing s.cfg.host []
      let ctx : Grab.Context μ lim :=
        {root, session := (Lifecycle.step s.host.route.session (some root.source)).1,
          accept := routing.accept}
      (Runtime.drawnSent s root = [] ∨ Runtime.drawnSent s root = [⟨h.recipient,.cancel h.button⟩]) ∧
      (Runtime.drawnSent s root = [] ↔ s.rescaling = none ∧
        ∃ q, Grab.refresh ctx h.recipient = some q ∧
          (∀ a ∈ q.target.ancestors, routing.secure a.id = false) ∧
          (routing.secure q.target.id = true → s.host.route.approved = some q.owner ∧
            SecureAction.Uncovered root q.target.id ∧
            ∀ p, q.press = some p → q.target.node.words = p.words)) ∧
      (Grab.refresh ctx h.recipient = none ↔
        Lifecycle.owner? ctx.session h.recipient.target.id ≠ some h.recipient.owner ∨
        ∀ n ∈ HitTarget.frontToBack root, n.id = h.recipient.target.id →
          EventDispatch.soundPath n = true →
          ¬n.Eligible ctx.accept ⟨n.node.visibleFrame.x0,n.node.visibleFrame.y0⟩)) ∧
    ∀ (n : HitTarget μ lim) accept at',
      ((∃ a ∈ n.node :: n.ancestors, a.style.hidden = true ∨ a.style.disabled = true ∨
        a.source.props.hidden = true ∨ a.source.props.disabled = true ∨ a.source.props.opacity = 0) ∨
        accept n.node.source = false) → ¬n.Eligible accept at'

/-- PRIMARY SPEC
H-4, H-8. What leaves a grab alone. Every input that is neither an event of the display nor the time keeps
it: answers of the clipboard, a staged scale, messages. Time keeps it too, with one exception. If the
holder is a protected view and its press began `Limits.secureHold` ago or longer, then time ends the hold
with one cancellation. That is measured on the input clock of the window. A publisher that shows no new view
keeps it too, unless it ends the window or withdraws the view (`presentation_withdrawn`), and then the holder gets one cancellation and
nothing is held. That covers a view that failed, a waiting retry, an idle turn and a repair of the focus. A
request for the focus keeps it as well. -/
def grab_quiet : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ),
    (∀ (s : Runtime.State σ μ lim) (i : HostInput μ ρ), s.host.route.Anchored → (∀ raw, i ≠ .native raw) →
      (∀ t, i ≠ .clock t) →
      Runtime.inputSent s i = [] ∧ Grab.token (Runtime.receiveInput p s i).state.route.grab =
        Grab.token s.host.route.grab) ∧
    (∀ (s : Runtime.State σ μ lim) (t : Instant) (h : Grab.Held μ lim), s.host.route.Anchored →
      s.host.route.grab = some h →
      let r := s.host.route
      let late := r.approved.isSome = true ∧
        r.approvedAt + lim.secureHold ≤ max r.activation.now (max s.host.clock.now t)
      let i : HostInput μ ρ := .clock t
      (¬late → Runtime.inputSent s i = [] ∧
        (Runtime.receiveInput p s i).state.route.grab = some h) ∧
      (late → Runtime.inputSent s i = [⟨h.recipient,.cancel h.button⟩] ∧
        (Runtime.receiveInput p s i).state.route.grab = none)) ∧
    (∀ (incoming : Host.Output μ lim) (w : Runtime.Work σ μ ε lim), w.state.host.route.Anchored →
      let post := Runtime.publish mode p incoming w
      post.published = false → (incoming.retry.isEmpty && w.state.ending) = false →
        if post.withdrawn then post.state.host.route.grab = none ∧ ∀ h, w.state.host.route.grab = some h →
          Runtime.endedSent w.state = [⟨h.recipient,.cancel h.button⟩]
        else post.state.host.route.grab = w.state.host.route.grab) ∧
    (∀ (s : Runtime.State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ)), s.host.route.Anchored →
      let post := Runtime.publishWindow mode s w subs
      post.published = false → s.ending = false →
        if post.withdrawn then post.state.host.route.grab = none ∧ ∀ h, s.host.route.grab = some h →
          Runtime.endedSent s = [⟨h.recipient,.cancel h.button⟩]
        else post.state.host.route.grab = s.host.route.grab) ∧
    ∀ {α : Type} (cfg : Route.Config μ lim α) (r : Route.State μ lim α) id,
      (Route.requestFocus cfg r id).state.grab = r.grab

/-- PRIMARY SPEC
H-4. Every delivery is told. For each delivery of a batch of native events, of a new view, of a new scale
and of the end of a window, the handlers of its target ran, and the program gets all their messages. A
release may be told without its tap, if a gesture or a drag has claimed the press. The release of a protected
view is told with the message that the view had at the press (`Route.calls`). -/
def grab_heard : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant),
    (∀ raw, let start := {s with activation := s.activation.tick lim now}
      ∀ pre e post, (Validator.run lim s.stream raw).events = pre ++ e :: post →
        let before := Route.after cfg start pre
        ∀ d ∈ Route.sent cfg before e, Route.Hears (cfg.during (before.activation.observe e).2)
          before.approvedCommand d
          (Route.batch cfg s now raw).messages) ∧
    (∀ root fresh, ∀ d ∈ Route.presentSent cfg s root,
      Route.Hears cfg s.approvedCommand d (Route.present cfg s now root fresh).messages) ∧
    ∀ ratio, ∀ d ∈ Route.settled cfg s, Route.Hears cfg s.approvedCommand d (Route.rescale cfg s ratio).messages ∧
      Route.Hears cfg s.approvedCommand d (Route.close cfg s).messages

/-- PRIMARY SPEC
H-4, H-8. Nobody else speaks. A message of a batch of native events belongs to one accepted event. If that
is an event of the pointer, then the message comes from a handler, an adjustment or an edit of a view that
was given the event, from a gesture or a drag of such a view or of the one whose gesture was open, from a
view that the pointer enters, leaves or hovers over, from the target of a completed drop, or from a
subscription. A cancellation and a release without a tap run no ordinary handler. -/
def grab_speakers : Prop :=
  (∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant) raw,
    let start := {s with activation := s.activation.tick lim now}
    ∀ m ∈ (Route.batch cfg s now raw).messages, ∃ pre e post,
      (Validator.run lim s.stream raw).events = pre ++ e :: post ∧
      (((∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) →
        Route.Speaker cfg (Route.after cfg start pre) e m)) ∧
  ∀ {μ : Type} {lim : Limits} id (slot : EventDispatch.Slot μ lim) b p,
    EventDispatch.controls id (.cancel b) slot = {} ∧ EventDispatch.controls id (.up b p false) slot = {}

/-- SECONDARY SPEC
H-4, H-8. A click does work. From any state with nothing held or pending, a press and a release of the left
button on the same view give the message of its tap handler, for the token of the release. The policy of
protected actions must allow the press. No recognizer and no drag competes for it, the release comes in
time and near the press, and the view is eligible at the corner of its own visible frame. -/
def grab_click : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α)
    (now later : Instant) (root : LaidOut μ lim) (press release place place' : PointerEvent)
    (r : Grab.Recipient μ lim) (m : μ),
    s.root = some root → s.grab = none → s.contest = none → s.transfer = none → s.dragClaim = none →
    1 ∉ s.stream.held → press.action = .down 1 → release.action = .up 1 →
    RawEvent.clamp lim (.pointer press) = .pointer place →
    RawEvent.clamp lim (.pointer release) = .pointer place' →
    release.gestureTimeMs = press.gestureTimeMs → later ≤ max s.activation.now now + 250000000 →
    Gesture.Press.distSq place.position place'.position ≤ 512 ^ 2 →
    cfg.handler = EventDispatch.controls → r.target.handlers.onTap = some m →
    cfg.recognizers r.target = [] →
    (∀ n ∈ r.target.node :: r.target.ancestors, n.source.handlers.drag = none) →
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let ledger := s.activation.tick lim now
    Grab.pick ctx place.position = some r → Grab.pick ctx place'.position = some r →
    Grab.refresh ctx r = some r →
    Route.allowed cfg ctx {s with
      activation := ledger, gate := cfg.observe s.gate ctx ledger.now (some place.position)}
      r.target place.position = true →
    let t := (Route.native cfg s now (.pointer press)).state
    let token := ((t.activation.tick lim later).observe ⟨.pointer place',false⟩).2
    cfg.told token r.target m ∈ (Route.native cfg t later (.pointer release)).messages

/-- PRIMARY SPEC
H-8. **The click of a protected button sends the message that the button had at the press**, not the one that it has at the
release. If the release counts as a click, the handlers of the view say this message and nothing else; otherwise they say
nothing. A button of a menu may have a command that wants the token of the user's action. Then it is the command of the press,
with the token of the release. `d.recipient.press` is what the press kept, and `HeldShort` says of which view.

**What the statement asks:** the host has the ordinary handlers (`EventDispatch.controls`). A handler of its own may say what it
wants. **Not said:** messages of a gesture or a drag. They come from the view of now, unless the visible text changed
(`secure_change_ends`). So a protected button should use its own action, not `onGesture`. -/
def secure_click_message : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (d : Grab.Delivery μ lim)
    (p : Grab.Press μ) b q tap (token : Option UserActivation),
    cfg.handler = EventDispatch.controls → d.signal = .up b q tap → d.recipient.press = some p →
      EventDispatch.messages (Route.calls (cfg.during token) s.approvedCommand d) =
        if tap && EventDispatch.soundPath d.recipient.target then p.said s.approvedCommand token else []

/-- PRIMARY SPEC
H-8. **What a press keeps stays the same until the hold ends.** After an accepted event somebody may hold the pointer. Then it is
the same hold as before the event, with the same texts, message and command. Or the event is the press that began it, and what
is kept is what the view showed and said at this moment, and the stamp of the press. Only a protected view keeps something. A published view leaves the hold
with all this, or nobody holds the pointer afterwards. -/
def secure_message_kept : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α),
    (∀ e g, let t := Route.after cfg s [e]
      let used := cfg.during (s.activation.observe e).2
      t.grab = some g →
        (Grab.token s.grab = Grab.token t.grab ∧ t.pressed = s.pressed ∧ t.approvedCommand = s.approvedCommand) ∨
        ∃ p ctx r, e = ⟨.pointer p,false⟩ ∧ p.action = .down g.button ∧ Route.context cfg s = some ctx ∧
          Grab.pick ctx p.position = some r ∧ r.owner = g.recipient.owner ∧
          t.pressed = (if cfg.secure r.target.id then some (.of r.target p.gestureTimeMs) else none) ∧
          t.approvedCommand = if cfg.secure r.target.id then (Grab.commandOf r.target).bind used.table else none) ∧
    ∀ now root fresh, let t := (Route.present cfg s now root fresh).state
      t.grab = none ∨ Grab.token t.grab = Grab.token s.grab ∧ t.pressed = s.pressed ∧ t.approvedCommand = s.approvedCommand

/-- PRIMARY SPEC
H-8. **If the visible text of a protected button changes while it is held, the press is cancelled.** The holder gets exactly one
cancellation. After it nobody holds the pointer, and no gesture recognizer and no drag of this press is left. So the same press
can give no message in this way either. The second part is for a gesture that goes on after the release, as a double tap: it ends
if the protected view shows other texts than when the gesture last saw it. Of a view that is not protected nothing is said here.

Visible are the texts and labels in the button that are not hidden, with the names for screen readers (`LaidOut.words`). A
password counts with its bullets. That this function gives the text that a person can see is checked by tests and not
proved: here "visible text" means exactly its result. Texts beside the button, pictures and colours are not compared. -/
def secure_change_ends : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant) (root : LaidOut μ lim) fresh,
    let ctx : Grab.Context μ lim :=
      {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept}
    let t := (Route.present cfg s now root fresh).state
    (∀ h p q, s.grab = some h → h.recipient.press = some p → cfg.secure h.recipient.target.id = true →
      Grab.refresh ctx h.recipient = some q → q.target.node.words ≠ p.words →
        Route.presentSent cfg s root = [⟨h.recipient,.cancel h.button⟩] ∧
          t.grab = none ∧ t.contest = none ∧ t.dragClaim = none) ∧
    ∀ c q, s.contest = some c → cfg.secure c.recipient.target.id = true → Grab.refresh ctx c.recipient = some q →
      q.target.node.words ≠ c.recipient.target.node.words → t.contest = none

/-- PRIMARY SPEC
H-8. **If the text stays the same and nothing else ends the hold, the click counts**, and it sends the message of the press. The
view may have been published again any number of times, also with another message. The release comes on an ordinary control
(`Grab.control`) that is alive and in front at this place, before `Limits.secureHold` is over, by our clock and by the stamps
of the display. If a stamp is missing, or the clock of the display went back, our clock decides alone (`Grab.tooLong`). On Windows and macOS
the driver compares the stamps and has not marked the hold (`Grab.Press.spent`). No gesture recognizer and no drag
competes for it. -/
def secure_click_counts : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (h : Grab.Held μ lim) (p : Grab.Press μ) (release place : PointerEvent) (r q : Grab.Recipient μ lim),
    cfg.handler = EventDispatch.controls → s.root = some root → s.grab = some h → h.recipient.press = some p →
    h.button = 1 → s.contest = none → s.transfer = none → s.dragClaim = none → 1 ∈ s.stream.held →
    release.action = .up 1 → RawEvent.clamp lim (.pointer release) = .pointer place →
    Grab.tooLong lim p.stamp place.gestureTimeMs = false → p.spent = false →
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    Grab.refresh ctx h.recipient = some q → Grab.control q.target = true → Grab.pick ctx place.position = some r →
    r.owner = h.recipient.owner →
    let token := ((s.activation.tick lim now).observe ⟨.pointer place,false⟩).2
    ∀ m ∈ p.said s.approvedCommand token, m ∈ (Route.native cfg s now (.pointer release)).messages

/-- PRIMARY SPEC
H-4, H-8. **A press on a protected button is too long by the stamps of the display too.** Then the release is one cancellation,
which sends nothing, and nobody holds the pointer afterwards. That is so also if the program was stuck and read the press and the
release together, when little time passed between the two readings. A stamp counts milliseconds and wraps after 2³². With `d` from the press
to the release, `d` of 2³¹ or more means that the clock of the display went back. Then, and if a stamp is missing, the stamps say nothing, and our
own clock decides alone (`secure_hold_reachable`). `Anchored` holds in every run. `Limits.secureHold` zero is no limit. The drivers of Windows and
macOS give the router no stamps. They compare them and mark the hold (`Grab.Press.spent`, `native_stamps_short`), and
then the release ends in the same way. -/
def secure_stamps_short : Prop :=
  ∀ {μ α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (h : Grab.Held μ lim) (p : Grab.Press μ)
    (ctx : Grab.Context μ lim) (q : Grab.Recipient μ lim) (release : PointerEvent),
    s.grab = some h → h.recipient.press = some p → Route.context cfg s = some ctx → Grab.refresh ctx h.recipient = some q →
    release.action = .up h.button →
    (p.spent = true ∨ ∃ a b, p.stamp = some a ∧ release.gestureTimeMs = some b ∧
      let d := (b - a).toNat
      d < 2 ^ 31 ∧ 0 < lim.secureHold ∧ lim.secureHold ≤ d * 1000000) →
      Route.sent cfg s ⟨.pointer release,false⟩ = [⟨q,.cancel h.button⟩] ∧
        (s.Anchored → (Route.after cfg s [⟨.pointer release,false⟩]).grab = none)

/-- PRIMARY SPEC
H-4, C-1. `grab_trace` for a scoped application, the default of a restricted launch. For each window
lifetime, everything that was given to the targets of the pointer is one trace, a function of the entries
of its history. It ends with what the router of the stored window holds, and with nothing held if the
window is gone. So a press ends with exactly one release or one cancellation, both to the view that it
chose, and nobody else is given anything before that. `scoped_presented_x11` gives such a history for the
X11 connection. -/
def scoped_grab_trace : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Windows.Restricted.Profile)
    (config : Windows.Restricted.Scoped.Config μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.Restricted.Scoped.Trail profile p cfg config mode m entries →
    ∀ o, let held := (m.state.windows[o]?).bind fun w => Grab.token w.host.route.grab
      ∃ all, Windows.Restricted.Scoped.Trail.Trace profile mode p cfg o entries all ∧
        (∀ other, Windows.Restricted.Scoped.Trail.Trace profile mode p cfg o entries other → other = all) ∧
        Grab.Paired none all held ∧ OnlyOwner all held

end LeanGtk.Spec

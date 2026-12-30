import LeanGtk.App.Fast.Latency

/-! # The pinch gesture (Plan.md §4.6 H-1/H-3/H-4, §4.7 V-10; issue #45)

A trackpad reports a pinch as `RawEvent.magnify`. The innermost view under the pointer with
`.onMagnify` gets the gesture.

* **The stream.** What the system sends is repaired: every `began` has exactly one end before the next
  one (`magnify_paired`), and it is ended when the input is lost (`event_reset` of
  `Spec/Stability/EventStreams.lean`). Every number is within limits (`magnify_bounded`).
* **The view.** It is chosen at `began` (`magnify_choice`). It gets every later event, or is told
  `cancelled` once and then nobody gets the rest (`magnify_owner`).
* **Everything else.** An event of a pinch changes nothing else and is no user action
  (`magnify_alone`). A program without a handler is told nothing (`magnify_silent`), and to have a
  handler is not to take other input (`magnify_passive`).
* **No loss.** Changes multiply and are never merged (`magnify_kept`).

What happens with other input during a gesture: a press, a scroll or a drag that starts then goes on
as usual, and the gesture too. A gesture that begins while a button is held goes to nobody.
-/

namespace LeanGtk.Spec

/-- The phase of a pinch in an input event. -/
def magnifyPhase (e : Event) : Option MagnifyPhase := e.magnify?.map (·.phase)

/-- PRIMARY SPEC
H-3. Take any input, also with phases that are missing, doubled or out of order. Between a `began` that
is delivered and the next one, exactly one event ends the gesture, with `ended` or `cancelled`. Before
it come only changes of the gesture, and after it nothing of a pinch. Without an open gesture only
`began` is delivered, and during one everything but `began`. -/
def magnify_paired : Prop :=
  ∀ (lim : Limits) (s : Validator.State) (raw : List RawEvent),
    let events := (Validator.run lim s raw).events
    (∀ (pre mid post : List Event) (x y : Event), events = pre ++ x :: (mid ++ y :: post) →
      magnifyPhase x = some .began → magnifyPhase y = some .began →
      (∀ e ∈ mid, magnifyPhase e ≠ some .began) →
      ∃ before last after, mid = before ++ last :: after ∧
        (magnifyPhase last = some .ended ∨ magnifyPhase last = some .cancelled) ∧
        (∀ e ∈ before, magnifyPhase e = none ∨ magnifyPhase e = some .changed) ∧
        ∀ e ∈ after, magnifyPhase e = none) ∧
    ∀ (pre post : List Event) (e : Event) (phase : MagnifyPhase), events = pre ++ e :: post →
      magnifyPhase e = some phase →
      ((pre.foldl Validator.State.advance s).pinch = none ↔ phase = .began)

/-- PRIMARY SPEC
H-3. Whatever number the system sends, one delivered event changes the scale by a factor between a half
and two, so never to zero or below, and a cancellation changes nothing. Its place is within the limits
for coordinates. A number within these limits is delivered as it was sent. The scale that
`MagnifyEvent.zoom` gives stays within the limits of the program and, away from them, differs from the
exact product by at most 1/2097152. -/
def magnify_bounded : Prop :=
  (∀ (lim : Limits) (s : Validator.State) (raw : List RawEvent),
    ∀ e ∈ (Validator.run lim s raw).events, ∀ m, e.magnify? = some m →
      -32768 ≤ m.change ∧ m.change ≤ 65536 ∧ (m.phase = .cancelled → m.change = 0) ∧
      1/2 ≤ m.factor ∧ m.factor ≤ 2 ∧ RawEvent.PositionInRange lim m.position) ∧
  (∀ (lim : Limits) (m : MagnifyEvent), -32768 ≤ m.change → m.change ≤ 65536 → m.phase ≠ .cancelled →
    ∃ p, RawEvent.clamp lim (.magnify m) = .magnify {m with position := p}) ∧
  ∀ (m : MagnifyEvent) (scale low high : Rat), low ≤ scale → scale ≤ high →
    let next := m.zoom scale low high
    low ≤ next ∧ next ≤ high ∧
    (low ≤ scale * m.factor - 1/2097152 → scale * m.factor + 1/2097152 ≤ high →
      scale * m.factor - 1/2097152 ≤ next ∧ next ≤ scale * m.factor + 1/2097152)

/-- PRIMARY SPEC
H-1, H-5. The view that a gesture goes to is a live view of the presented tree with a handler. Neither
it nor a view around it is hidden or disabled, and the place is inside its frame and inside all clips
around it. The hit test for the views that take input or handle a pinch finds a front view, and the
chosen one is this or the first around it with a handler there. So a control in front, a sheet or the
bar of a full-screen window covers what lies behind it, as for a click. No button is held. -/
def magnify_choice : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (p : Point)
    (r : Grab.Recipient μ lim), Route.magnifyTarget cfg s p = some r →
    s.grab = none ∧ ∃ root, s.root = some root ∧
      Lifecycle.owner? s.session r.target.id = some r.owner ∧
      HitTarget.Route root r.target.node r.target.ancestors ∧
      r.target.Eligible (·.handlers.onMagnify.isSome) p ∧
      ∃ front, hitTest root p (fun x => cfg.accept x || x.handlers.onMagnify.isSome) = some front ∧
        ∃ inner, front.node :: front.ancestors = inner ++ r.target.node :: r.target.ancestors ∧
          ∀ i ∈ inner, i.frame.contains p → i.source.handlers.onMagnify = none

/-- PRIMARY SPEC
H-3, H-4. `Follows` says that an operation tells the views a piece of a history in which each gesture
belongs to one lifetime of one view, from its `began` to exactly one end (`Magnify.Told`), and that the
messages of these views are among those that go to the program, in this order. All operations of a
window are such pieces: input, a new presentation, a new scale, the loss of the pointing device and
the end of the window. After the last three, after a barrier such as the loss of the focus, and as soon
as a new presentation has the view no longer, or hidden, disabled or without a handler, nobody follows
the gesture. While somebody does, the stream has it open. -/
def magnify_owner : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant),
    (∀ raw, Route.Follows s (Route.batch cfg s now raw) ∧
      (s.Followed → (Route.batch cfg s now raw).state.Followed)) ∧
    (∀ raw, raw.resets = true → s.Followed → (Route.native cfg s now raw).state.pinch = none) ∧
    (∀ root fresh, let out := Route.present cfg s now root fresh
      Route.Follows s out ∧ (s.Followed → out.state.Followed) ∧
      ∀ h, out.state.pinch = some h → Magnify.owner s.pinch = some h.recipient.owner ∧
        h.recipient.target ∈ HitTarget.frontToBack root ∧
        ∃ p, h.recipient.target.Eligible (·.handlers.onMagnify.isSome) p) ∧
    (∀ ratio, (Route.rescale cfg s ratio).state.pinch = none ∧ Route.Follows s (Route.rescale cfg s ratio)) ∧
    (s.Followed → (Route.cancelPointer cfg s now).state.pinch = none ∧
      Route.Follows s (Route.cancelPointer cfg s now)) ∧
    ((Route.close cfg s).state.pinch = none ∧ Route.Follows s (Route.close cfg s)) ∧
    (Route.clock cfg s now).state.pinch = s.pinch ∧
    ∀ id, (Route.requestFocus cfg s id).state.pinch = s.pinch

/-- PRIMARY SPEC
H-4, C-1. An event of a pinch does nothing but run `Magnify.step` on the validated events, with the
view under the place at each `began`. The messages of the views that it tells are the only ones. The
tree, the held button, the hovered view, the pointer, the focus and the scroll position stay as they
are, and no user action is recorded. -/
def magnify_alone : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (m : MagnifyEvent),
    let out := Route.native cfg s now (.magnify m)
    let r := Magnify.run (Route.magnifyTarget cfg s) s.pinch (out.events.filterMap Event.magnify?)
    out.state.pinch = r.1 ∧ out.messages = Magnify.messages r.2 ∧ out.errors = [] ∧
      out.state.root = s.root ∧ out.state.session = s.session ∧ out.state.grab = s.grab ∧
      out.state.hover = s.hover ∧ out.state.pointer = s.pointer ∧ out.state.focus = s.focus ∧
      out.state.scrollTo = s.scrollTo ∧ out.state.activation = s.activation.tick lim now

/-- PRIMARY SPEC
V-10. If no view of the presented tree has `.onMagnify` and no gesture is followed, the program is told
nothing by a pinch. With `magnify_alone` it is as if there had been none. -/
def magnify_silent : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (m : MagnifyEvent), s.pinch = none →
    (∀ root, s.root = some root →
      ∀ n ∈ HitTarget.paintOrder root, n.node.source.handlers.onMagnify = none) →
    let out := Route.native cfg s now (.magnify m)
    out.messages = [] ∧ out.state.pinch = none

/-- SECONDARY SPEC
H-1. To handle a pinch is not to take other input. The default rules for who takes pointer input and
the focus do not look at it, so clicks, hover, scrolling and grabs go where they went before. -/
def magnify_passive : Prop :=
  ∀ (μ : Type) (r : Retained μ) (handler : Option (MagnifyEvent → μ)),
    HitTarget.defaultAccept {r with handlers.onMagnify := handler} = HitTarget.defaultAccept r ∧
    Focus.defaultFocusable {r with handlers.onMagnify := handler} = Focus.defaultFocusable r

/-- SECONDARY SPEC
H-9. Merging of pointer moves keeps every event of a pinch, unchanged and in order, and no late sample
overtakes one. -/
def magnify_kept : Prop :=
  (∀ (mode : Coalesce.Mode) (s : Validator.State) (events : List Event),
    (Coalesce.run mode s events).filterMap Event.magnify? = events.filterMap Event.magnify?) ∧
  ∀ (α : Type) (view : α → Option RawEvent) (a : α) (m : MagnifyEvent), view a = some (.magnify m) →
    Latency.barrier view a = true

end LeanGtk.Spec

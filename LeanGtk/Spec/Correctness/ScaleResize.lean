import LeanGtk.App.Windows

/-! # A change of the scale alone tells the new logical size (Plan.md §3.3, §4.6 H-2, §4.7 V-5/V-10, §5.7)

On X11 a window keeps its size in device pixels when its scale changes, so its size in logical pixels
is another one. The runtime tells it as `.resized` to `Sub.windowEvents` (`Runtime.State.heed`). It is
an ordinary message of the input that brings the scale, so the program answers it before the view with
the new scale is made. The drivers of macOS, Windows and Wayland do not use this input: they bring
the scale together with a `.resized` of the window system.

* **Which size, and once.** `scale_resize_messages`.
* **Before the scale.** `scale_resize_order`, for the message of `Sub.scale` (`Correctness/ScaleReport`).
* **To whom.** Only to the window concerned (`scale_resize_window`).
* **Without a view.** If the view with the new scale fails, the old size is told again
  (`scale_resize_failed`).
* **Existing programs.** Without a new scale nothing changes (`scale_resize_plain`).
-/

namespace LeanGtk.Spec

open LeanGtk.Windows WindowRoster

/-- What the `.windowEvents` in `subs` are told when the layout goes from the constraints `old` to
`new`: the new logical size, in declaration order, and nothing if it is the old one. -/
def resizeNews {μ : Type} (subs : List (Sub μ)) (old new : Constraints) : List μ :=
  match Runtime.extent new with
  | some size =>
    if Runtime.extent old = some size then []
    else subs.filterMap fun | .windowEvents f => some (f (.resized size)) | _ => none
  | none => []

/-- PRIMARY SPEC
V-5, V-10. What an input with a scale puts into the queue of a window, exactly: one `.resized` for
each `.windowEvents`, with the logical size for which the next view is laid out, and nothing if that
size is the present one. `drawn` is the state from which that view is made. Either the scale was
taken, and the size times the scale is the unchanged size in device pixels, or the geometry is the old
one. The message is no action of the user and no event for the views. -/
def scale_resize_messages : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (value : Scale) (commands : List (Cmd μ ε)),
    let input : HostInput μ ρ := .scale value
    let told := Runtime.receiveInput p s input
    let drawn := (Runtime.update mode p s told commands input).state
    told.state.queue.items.toList ++ told.retry = s.host.queue.items.toList ++
      (resizeNews s.subscriptions s.cfg.context.constraints drawn.cfg.context.constraints).map
        ({message := ·}) ∧
    told.state.route = s.dispatchHost.route ∧ told.events = [] ∧ told.errors = [] ∧
    drawn.cfg.target.w = s.cfg.target.w ∧ drawn.cfg.target.h = s.cfg.target.h ∧
    ((drawn.cfg.context.scale = s.cfg.context.scale ∧
        drawn.cfg.context.constraints = s.cfg.context.constraints) ∨
      (drawn.cfg.context.scale = value ∧ ∃ size : Size,
        drawn.cfg.context.constraints = .tight size ∧
        value.edge size.w = s.cfg.target.w ∧ value.edge size.h = s.cfg.target.h))

/-- PRIMARY SPEC
V-5. The new size comes before the new scale. If a window without waiting messages gets a scale and
shows a view in the same step, the program has already answered exactly the messages of
`scale_resize_messages`, and that view is made from its answer. The message with the scale of this
view, if it is another one than the one told last, is the next in the queue. -/
def scale_resize_order : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (value : Scale) (commands : List (Cmd μ ε)),
    let input : HostInput μ ρ := .scale value
    let drawn := (Runtime.update mode p s (Runtime.receiveInput p s input) commands input).state
    let next := (Runtime.stepWith mode p s input commands).1
    let out := (Runtime.stepWith mode p s input commands).2
    out.published → s.host.queue.items = #[] →
      out.processed =
        resizeNews s.subscriptions s.cfg.context.constraints drawn.cfg.context.constraints ∧
      next.model = drawn.model ∧
      (s.reported ≠ some next.cfg.context.scale →
        (Route.scale next.subscriptions next.cfg.context.scale).map ({message := ·}) <+:
          next.host.queue.items.toList ++ out.retry)

/-- PRIMARY SPEC
H-2, V-10. In an application with several windows only the window with the new scale is told its new
size: every message that the step processes comes from the queue of this window. And of the program's
subscriptions only those hear it whose wrappers all name the window. The two lists are the one of a
window of a set and the one of the only window of a driver, as in `window_subs_events`. -/
def scale_resize_window : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m next : Machine σ μ ε ρ lim) (o : Owner) (value : Scale) (out : Windows.Output μ ε),
    Windows.step p m (.scale o value) mode = .ok (next,out) →
      ∀ x ∈ out.processed, x.1 = o) ∧
  ∀ (μ : Type) (key : WindowKey) (subs : List (Sub μ)) (old new : Constraints),
    let mine := (subs.filter (·.heard (· == key))).map Sub.bare
    ∀ list ∈ [windowSubs key subs,Sub.resolve (· == key) subs],
      resizeNews list old new = resizeNews mine old new

/-- PRIMARY SPEC
V-5, V-10. If no view can be made with the new scale, the window keeps the picture and the geometry that it
has, and the program is told the old logical size again, if it was told another one. So the size that a
program heard last is the one for which its next view is laid out. The first part is about a step
of the only window of a driver that tries to make a view and fails, the second about a window of a
set, in full screen too. The third is about what a window of a set does when the program's list of
windows is refused. A driver that stages the new scale on both sides, as those of
macOS, Windows and Wayland do, restores the geometry itself, and then nothing is told here. The window keeps its view too, and tells nothing else,
unless that view is withdrawn (`presentation_withdrawn`). Then the messages of its departing parts come last. -/
def scale_resize_failed : Prop :=
  ∀ (μ : Type) (lim : Limits),
    let back {σ : Type} (s : Runtime.State σ μ lim) (post : Runtime.Publication σ μ lim) : Prop :=
      post.state.cfg.context = s.beforeScale.getD s.cfg.context ∧ post.state.beforeScale = none ∧
      post.state.front.map Runtime.Cache.toFront = s.front.map Runtime.Cache.toFront ∧
      ∃ departures, (post.withdrawn = false → departures = [] ∧ post.state.front = s.front) ∧
      post.state.host.queue.items.toList ++ post.retry = s.host.queue.items.toList ++
        ((match s.beforeScale with
          | some old => if old.scale = s.cfg.context.scale then []
            else resizeNews s.subscriptions s.cfg.context.constraints old.constraints
          | none => []).map ({message := ·})) ++ departures
    (∀ (σ ε ρ : Type) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
      (w : Runtime.Work σ μ ε lim),
      let post := Runtime.publish mode p incoming w
      incoming.retry = [] → w.state.host.queue.items = #[] →
      w.state.closed = false → w.state.closing = false →
      (w.state.dirty || w.state.cfg.target.force) = true → post.published = false →
        back w.state post) ∧
    (∀ (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ)),
      let post := Runtime.publishWindow mode s w subs
      s.host.queue.items = #[] → s.closed = false → s.closing = false →
      (s.dirty || s.cfg.target.force) = true → post.published = false → back s post) ∧
    ∀ (σ : Type) (s : Runtime.State σ μ lim), back s s.keepView

/-- PRIMARY SPEC
V-10. A program whose scale does not change gets exactly the messages of before, and so does one
that does not use `.windowEvents`. Every input reaches the window as it is, and a view that fails
leaves no message. -/
def scale_resize_plain : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim),
    let deaf := ∀ f, Sub.windowEvents f ∉ s.subscriptions
    (∀ e : HostInput μ ρ, (deaf ∨ ∀ value, e = .scale value → value = s.cfg.context.scale) →
      Runtime.receiveInput p s e =
        Host.input {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host
          s.dispatchHost e) ∧
    ((deaf ∨ ∀ old, s.beforeScale = some old → old.scale = s.cfg.context.scale) →
      s.keepView = {state := {s.rollbackScale with dirty := false,cfg.target.force := false}})

end LeanGtk.Spec

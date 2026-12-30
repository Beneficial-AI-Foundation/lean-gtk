import LeanGtk.App.Windows

/-! # The program is told the scale of its windows (Plan.md §3.3, §4.6 H-2, §4.7 V-5/V-10, §5.7)

`Sub.scale f` sends `f scale` when a window shows its first view, and again when it shows a view with
another scale. The message is made in one place, where a view is installed, so the statements hold for
every driver. `Runtime.stepWith` is a driver with one window (macOS, Wayland, Windows, headless), and
`Runtime.publishWindow` draws one window of a set (X11).

* **Which scale.** A told scale is that of the view published with it (`scale_report_view`).
* **When.** The messages of a published view are known exactly (`scale_report_messages`). So the first
  view tells the scale (`scale_report_first`) and nothing is told twice (`scale_report_once`).
* **To whom.** Only to subscriptions that hear this window (`scale_report_window`).
* **Existing programs.** Without `.scale` and `.fullScreen` nothing changes (`scale_report_plain`).

The macOS driver sends `Sub.fullScreen` (`Correctness/MacFullScreen`). What sending it does is `scale_report_full_screen`.

The scale follows the view, so in an input with a new size and a new scale the `.resized` message comes
first: the view with the new scale is only made after the program has answered it (V-5).
-/

namespace LeanGtk.Spec

open LeanGtk.Windows WindowRoster

/-- PRIMARY SPEC
V-5. Every scale that a program is told is the one of a view that is now on the screen. When a
window publishes a view, the scale in the messages of `scale_report_messages`, which is the one that
the window keeps, is the scale with which this view was laid out and painted. The first part is for
the only window of a driver, the second for a window of a set, in full screen too. -/
def scale_report_view : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (e : HostInput μ ρ) (commands : List (Cmd μ ε)),
    let drawn := (Runtime.update mode p s (Runtime.receiveInput p s e) commands e).state
    let next := (Runtime.stepWith mode p s e commands).1
    let out := (Runtime.stepWith mode p s e commands).2
    out.published →
      next.cfg.context.scale = drawn.cfg.context.scale ∧
      ∃ (view : Snapshot.Frame σ μ ε lim) (a : Runtime.Prepared σ μ ε lim) (shown : Runtime.Cache lim),
        Snapshot.buildWith mode.prepare drawn.cfg.context p drawn.tree ⟨next.model,[]⟩ = .ok view ∧
        drawn.prepare view = .ok a ∧ next.front = some shown ∧
        shown.surface = Presentation.fresh drawn.cfg.target (a.frame drawn).displayList) ∧
  ∀ (μ : Type) (lim : Limits) (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim)
    (w : WindowSpec μ) (subs : List (Sub μ)),
    let post := Runtime.publishWindow mode s w subs
    post.published →
      post.state.cfg.context.scale = s.cfg.context.scale ∧
      ∃ view : Runtime.WindowFrame mode s w subs post,
        view.drawn.cfg.context.scale = post.state.cfg.context.scale

/-- PRIMARY SPEC
V-5. The messages that a published view leaves for the program, exactly and in order: the scale,
if this is the window's first view or the scale is not the one that it told last, and then those of
the views that appear, change or go (`Runtime.State.lifecycleNews`). `s` is the state that is drawn.
What does not fit into the queue is returned for a retry, in the same order. The window remembers the
scale as long as somebody hears it. -/
def scale_report_messages : Prop :=
  ∀ (μ : Type) (lim : Limits) (mode : Runtime.Mode μ),
    let exact {σ : Type} (s next : Runtime.State σ μ lim) (retry : List (Host.Pending μ)) : Prop :=
      let scale := s.cfg.context.scale
      let known := s.front.isSome && s.reported == some scale
      next.reported = (if Route.hearsScale next.subscriptions then some scale else none) ∧
      ∃ root, next.host.route.root = some root ∧
        next.host.queue.items.toList ++ retry =
          (if known then [] else (Route.scale next.subscriptions scale).map ({message := ·})) ++
            s.lifecycleNews next.subscriptions root
    (∀ (σ ε ρ : Type) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (e : HostInput μ ρ)
      (commands : List (Cmd μ ε)),
      let r := Runtime.stepWith mode p s e commands
      r.2.published →
        exact (Runtime.update mode p s (Runtime.receiveInput p s e) commands e).state r.1 r.2.retry) ∧
    ∀ (s : Runtime.State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ)),
      let post := Runtime.publishWindow mode s w subs
      post.published → exact s post.state post.retry

/-- PRIMARY SPEC
V-5, V-10. The first published view of a window tells the program its scale, before any other message of
that view. This holds for the start of a program with one window, and for every window of a set that
has not shown anything yet, so also for one that was closed and opened again. -/
def scale_report_first : Prop :=
  ∀ (μ : Type) (lim : Limits) (mode : Runtime.Mode μ),
    let told {σ : Type} (next : Runtime.State σ μ lim) (retry : List (Host.Pending μ)) : Prop :=
      (Route.scale next.subscriptions next.cfg.context.scale).map ({message := ·}) <+:
        next.host.queue.items.toList ++ retry
    (∀ (σ ε ρ : Type) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim),
      let r := Runtime.startWith mode p cfg
      r.2.published → told r.1 r.2.retry) ∧
    (∀ (σ ε ρ : Type) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (e : HostInput μ ρ)
      (commands : List (Cmd μ ε)), s.front = none →
      let r := Runtime.stepWith mode p s e commands
      r.2.published → told r.1 r.2.retry) ∧
    ∀ (s : Runtime.State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ)), s.front = none →
      let post := Runtime.publishWindow mode s w subs
      post.published → told post.state post.retry

/-- PRIMARY SPEC
V-10. No scale is told twice in a row. If a window has shown a view that somebody heard the scale
of, then the next view with the same scale leaves only the other messages. So the answer of a program
to `.scale`, which leads to a new view, does not lead to another `.scale`. Steps in between that show
no view keep this knowledge, unless they close the window. They keep the picture on the screen too, and what is kept for the next
one, unless they withdraw the view (`presentation_withdrawn`). -/
def scale_report_once : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (e : HostInput μ ρ) (commands : List (Cmd μ ε)),
    let drawn := (Runtime.update mode p s (Runtime.receiveInput p s e) commands e).state
    let r := Runtime.stepWith mode p s e commands
    if r.2.published then
      r.1.front.isSome ∧
      (Route.hearsScale r.1.subscriptions → r.1.reported = some r.1.cfg.context.scale) ∧
      (s.front.isSome → s.reported = some r.1.cfg.context.scale →
        ∃ root, r.1.host.route.root = some root ∧
          r.1.host.queue.items.toList ++ r.2.retry = drawn.lifecycleNews r.1.subscriptions root)
    else (r.1.reported = s.reported ∧ r.1.front.map Runtime.Cache.toFront = s.front.map Runtime.Cache.toFront ∧
        (r.2.withdrawn = false → r.1.front = s.front)) ∨ (r.1.reported = none ∧ r.1.front = none)) ∧
  ∀ (μ : Type) (lim : Limits) (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim)
    (w : WindowSpec μ) (subs : List (Sub μ)),
    let post := Runtime.publishWindow mode s w subs
    post.published → s.front.isSome → s.reported = some post.state.cfg.context.scale →
      ∃ root, post.state.host.route.root = some root ∧
        post.state.host.queue.items.toList ++ post.retry = s.lifecycleNews post.state.subscriptions root

/-- PRIMARY SPEC
H-2, V-10. Who hears the scale and full screen of the window `key`: the subscriptions of the program,
in their order, but only those whose wrappers all name this window. The two lists are the one of a
window of a set and the one of the only window of a driver, as in `window_subs_events`. -/
def scale_report_window : Prop :=
  ∀ (μ : Type) (key : WindowKey) (subs : List (Sub μ)),
    let mine := (subs.filter (·.heard (· == key))).map Sub.bare
    ∀ list ∈ [windowSubs key subs,Sub.resolve (· == key) subs],
      (∀ value, Route.scale list value = Route.scale mine value) ∧
      Route.hearsScale list = Route.hearsScale mine ∧
      ∀ on, Route.fullScreen list on = Route.fullScreen mine on

/-- PRIMARY SPEC
V-10. A program without `.scale` and `.fullScreen` runs as before. A published view leaves only the
messages that it always did, the window remembers no scale, and there is nobody to tell about full
screen. In a list with them, all other sources send what they send without them. -/
def scale_report_plain : Prop :=
  ∀ (μ : Type) (subs : List (Sub μ)),
    let isNew : Sub μ → Bool := fun | .scale _ | .fullScreen _ => true | _ => false
    ((∀ x ∈ subs, isNew x = false) →
      (∀ value, Route.scale subs value = []) ∧ (∀ on, Route.fullScreen subs on = []) ∧
      ∀ (σ : Type) (lim : Limits) (s : Runtime.State σ μ lim),
        s.scaleNews subs = [] ∧ Host.enqueue s.dispatchHost (s.scaleNews subs) = {state := s.dispatchHost} ∧
        Route.hearsScale subs = false) ∧
    let rest := subs.filter (!isNew ·)
    (∀ e token, Route.subscribed subs e token = Route.subscribed rest e token) ∧
    (∀ info, Route.frames subs info = Route.frames rest info) ∧
    (∀ look, Route.appearance subs look = Route.appearance rest look) ∧
    (Route.periodic subs).map Prod.snd = (Route.periodic rest).map Prod.snd ∧
    Host.animation subs = Host.animation rest

/-- SECONDARY SPEC
H-2, C-1. Telling a window about full screen queues one message for each `.fullScreen` that it hears,
in order, behind what already waits. It is no action of the user: the record of user actions, the
focus and everything else in the routing state stay as they are. -/
def scale_report_full_screen : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (on : Bool),
    let out := Runtime.receiveInput p s (s.fullScreenInput on)
    out.state.queue.items.toList ++ out.retry =
      s.host.queue.items.toList ++ (Route.fullScreen s.subscriptions on).map ({message := ·}) ∧
    out.state.route = s.dispatchHost.route ∧ out.events = [] ∧ out.errors = []

end LeanGtk.Spec

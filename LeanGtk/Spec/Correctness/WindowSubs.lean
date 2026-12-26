import LeanGtk.App.Windows

/-! # Subscriptions of one window (Plan.md §3.3, §5.7, §4.6 H-2, §4.7 V-5/V-9/V-10)

`Sub.inWindow key sub` is `sub` for the window with that key and nothing for every other window. The
runtime reads the program's list in one place for each driver and resolves it there:

* `Runtime.stepWith` has one window (macOS, Wayland, Windows, headless). It installs
  `Sub.resolve (· == .main)` of the list.
* `Windows.resume` has any number (X11). The application keeps `Sub.resolve (fun _ => false)` of
  the list, and each window installs `Windows.windowSubs` with its own key.

Input is then routed with the installed list alone (`Runtime.receiveInput`).

* **Existing programs.** Without `.inWindow` both lists are what they were (`window_subs_plain`).
* **The right window.** What an installed list hears of an event (`window_subs_events`), and which
  list is installed in a window at every moment (`window_subs_installed`, `window_subs_single`).
* **Closing.** A window stays open on a close request only for a subscription that hears it
  (`window_subs_close`).
* **The application's sources.** `.frames`, `.every` and `.appearance` are the same with and without
  a wrapper, and a period keeps its timer (`window_subs_periodic`).
-/

namespace LeanGtk.Spec

open LeanGtk.Windows WindowRoster

/-- PRIMARY SPEC
V-10. A program that does not use `.inWindow` is not affected by it. Its list resolves to itself,
for every choice of windows, and each window of a set hears all its subscriptions to input. -/
def window_subs_plain : Prop :=
  ∀ (μ : Type) (subs : List (Sub μ)), (∀ s ∈ subs, s.wrapped = false) →
    (∀ here, Sub.resolve here subs = subs) ∧
    ∀ key, windowSubs key subs = subs.filter (!·.shared)

/-- PRIMARY SPEC
H-2, V-10. What the window `key` hears of an event: the subscriptions of the program, in their
order, each without its wrappers, but only those whose wrappers all name this window. So a
subscription wrapped for another window sends nothing for an event of this one. The first line is
for a window of a set, the second for the only window of a driver. -/
def window_subs_events : Prop :=
  ∀ (μ : Type) (key : WindowKey) (subs : List (Sub μ)) (e : Event) (token : Option UserActivation),
    let heard := subs.flatMap fun s =>
      if s.heard (· == key) then Route.subscribed [s.bare] e token else []
    Route.subscribed (windowSubs key subs) e token = heard ∧
    Route.subscribed (Sub.resolve (· == key) subs) e token = heard ∧
    ∀ other sub, other ≠ key → (Sub.inWindow other sub : Sub μ).heard (· == key) = false

/-- PRIMARY SPEC
H-2, V-5. In an application with any number of windows, each window has only its own part of the
program's subscriptions installed, or none. This is so after the start and stays so in every turn,
every input, every clipboard answer and every file drop. A window that a turn draws gets its part of
the list that the application then has, and after a message this is the list for the final model. -/
def window_subs_installed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ),
    (∀ (cfg : Runtime.Config μ lim) serialize (next : Machine σ μ ε ρ lim) out,
      Windows.start p cfg mode serialize = .ok (next,out) → next.Heard p) ∧
    ∀ m : Machine σ μ ε ρ lim,
      (m.Heard p →
        (Windows.resume p m mode).1.Heard p ∧
        (∀ input next out, Windows.step p m input mode = .ok (next,out) → next.Heard p) ∧
        (∀ o msg next, m.completeClipboard o msg = .ok next → next.Heard p) ∧
        (∀ o d next, m.fileDrop o d = some next → next.Heard p)) ∧
      let next := (Windows.resume p m mode).1
      let out := (Windows.resume p m mode).2
      (∀ f ∈ out.frames, ∃ w, next.state.windows[f.owner]? = some w ∧
        w.subscriptions = windowSubs f.owner.key next.state.subscriptions) ∧
      (out.frames ≠ #[] → next.state.stopping = false →
        (m.changed || !(mode.application (out.processed.map Prod.snd)).isEmpty) = true →
        ∀ key, windowSubs key next.state.subscriptions =
          windowSubs key (p.subscriptions next.state.model))

/-- PRIMARY SPEC
H-2, V-5. In a driver with one window, a step that draws installs the program's list for the new
model, resolved for `.main`. Any other step leaves the installed list alone, or the window has
closed and hears nothing. -/
def window_subs_single : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (e : HostInput μ ρ) (commands : List (Cmd μ ε)),
    let next := (Runtime.stepWith mode p s e commands).1
    let out := (Runtime.stepWith mode p s e commands).2
    if out.published then
      next.subscriptions = Sub.resolve (· == .main) (p.subscriptions next.model)
    else next.subscriptions = s.subscriptions ∨ next.subscriptions = []

/-- PRIMARY SPEC
V-10. When the user asks to close the window `key`, it closes unless a `.windowEvents` of the
program hears this window. A `.windowEvents` for another window does not keep it open. -/
def window_subs_close : Prop :=
  ∀ (σ μ : Type) (lim : Limits) (key : WindowKey) (subs : List (Sub μ))
    (s : Runtime.State σ μ lim) (e : Event), e.raw = .window .closeRequested →
    let kept := subs.any fun x => x.heard (· == key) && x.bare matches .windowEvents _
    (s.subscriptions = windowSubs key subs ∨ s.subscriptions = Sub.resolve (· == key) subs) →
      (Runtime.window s e).closing = (s.closing || !kept)

/-- PRIMARY SPEC
V-9. Frames, periods and the appearance belong to the application. For them, resolving a list gives
the same as leaving out all wrappers, whatever window they name: the same messages, the same places
of the periods in the list, the same demand for frames, and the same timers after
`Host.reconcile`. -/
def window_subs_periodic : Prop :=
  ∀ (μ : Type) (lim : Limits) (here : WindowKey → Bool) (subs : List (Sub μ)),
    let resolved := Sub.resolve here subs
    let bare := subs.map Sub.bare
    Route.periodic resolved = Route.periodic bare ∧
    (∀ info, Route.frames resolved info = Route.frames bare info) ∧
    (∀ look, Route.appearance resolved look = Route.appearance bare look) ∧
    Host.animation resolved = Host.animation bare ∧
    ∀ (timers : Scheduler.Timers lim μ) now,
      Host.reconcile timers now resolved = Host.reconcile timers now bare

end LeanGtk.Spec

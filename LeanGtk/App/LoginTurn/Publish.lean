import LeanGtk.App.Windows

/-! # What the publisher of a window leaves (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

`publishWindow` draws a declared window, or ends it, or keeps the view that it has. Three facts about the messages that it
leaves, for any program:

* It leaves only messages that belong to no view, if no message waited before (`publishWindow_free`, `shutdown_free`).
* If it draws nothing, the window keeps only what it had. The new declaration adds nothing (`publishWindow_undrawn`).

No running code uses this module. -/

namespace LeanGtk

variable {μ : Type} {lim : Limits}

namespace Host

/-- No message belongs to a view: not one that waits here and not one that found no place. -/
def Output.Free (o : Output μ lim) : Prop := ∀ x ∈ o.state.queue.items.toList ++ o.retry, x.owner = none

/-- No waiting message belongs to a view. -/
def State.Free (s : State μ lim) : Prop := ∀ x ∈ s.queue.items.toList, x.owner = none

theorem Output.Free.state {o : Output μ lim} (h : o.Free) : o.state.Free := fun x mem => h x (List.mem_append_left _ mem)

theorem Output.Free.retry {o : Output μ lim} (h : o.Free) : ∀ x ∈ o.retry, x.owner = none :=
  fun x mem => h x (List.mem_append_right _ mem)

private theorem offer_free {s : State μ lim} (h : s.Free) {xs : List (Pending μ)} (new : ∀ x ∈ xs, x.owner = none) :
    (offer s xs).Free := by
  intro x mem
  rw [offer_order] at mem
  exact (List.mem_append.mp mem).elim (h x) (new x)

theorem enqueue_free {s : State μ lim} (h : s.Free) (xs : List μ) : (enqueue s xs).Free :=
  offer_free h fun x mem => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl

private theorem transactions_free {s : State μ lim} (h : s.Free) (xs : List (μ × Option Animation)) :
    (enqueueTransactions s xs).Free :=
  offer_free h fun x mem => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl

theorem rescale_free (cfg : Config μ lim) (subs : List (Sub μ)) {s : State μ lim} (h : s.Free) (ratio : Option Rat) :
    (rescale cfg subs s ratio).Free := by
  cases ratio with
  | none => intro x mem; exact h x (by simpa [rescale] using mem)
  | some k => exact transactions_free (s := {s with route := _}) h _

-- Copies of private functions of `App/Host.lean`, equal to them by definition.
private def armed (s : State μ lim) (subs : List (Sub μ)) : State μ lim :=
  if animation subs then {s with frameAnchor := s.frameAnchor <|> some s.clock.now}
  else {s with frameAnchor := none, clock.lastFrame := none}

private def reported (out : Output μ lim) (blocked : List Nat) : Output μ lim :=
  if blocked.isEmpty then out else
    { out with
      blockedSlots := blocked
      errors := out.errors ++ [.limitExceeded .eventQueue (lim.eventQueue + blocked.length) lim.eventQueue] }

private theorem armed_free {s : State μ lim} (h : s.Free) (subs : List (Sub μ)) : (armed s subs).Free := by
  unfold armed; split <;> exact h

theorem present_free (cfg : Config μ lim) (subs : List (Sub μ)) {s : State μ lim} (h : s.Free) (root : LaidOut μ lim)
    (fresh : Bool) : (present cfg subs s root fresh).Free := by
  let r := Route.present (routing cfg subs) s.route s.clock.now root fresh
  let commands := (Commands.cancelDead r.state.session s.commands).1
  let next := armed {s with commands := {commands with timers := (reconcile commands.timers s.clock.now subs).1}} subs
  have free : next.Free := armed_free (s := {s with commands := {commands with timers := _}}) h subs
  have out : (enqueueTransactions {next with route := r.state} r.emissions).Free :=
    transactions_free (s := {next with route := r.state}) free _
  change (reported _ _).Free
  unfold reported
  split <;> exact out

theorem close_free (cfg : Config μ lim) {s : State μ lim} (h : s.Free) : (close cfg s).Free :=
  transactions_free (s := {armed {s with commands := _} [] with route := _}) (armed_free (s := {s with commands := _}) h []) _

private def sampled (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (drive : Scheduler.Drive) :
    State μ lim × List μ :=
  match s.frameAnchor,drive.pace s.paced cfg.interval with
  | some anchor,some pace =>
    if s.clock.now < anchor + pace then (s,[]) else
      let (clock,info) := drive.publish s.clock cfg.interval cfg.frameCap
      ({s with clock, frameAnchor := some clock.now}, Route.frames subs info)
  | _,_ => (s,[])

/-- The time brings messages of held gestures, timers and frames, behind the ones that wait. -/
theorem clock_offers (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (now : Instant) (drive : Scheduler.Drive) :
    ∃ t xs, t.queue = s.queue ∧ (clock cfg subs s now drive).state.queue = (enqueueTransactions t xs).state.queue ∧
      (clock cfg subs s now drive).retry = (enqueueTransactions t xs).retry := by
  let c := s.clock.tick now
  let r := Route.clock (routing cfg subs) s.route c.now
  let d := due (reconcile s.commands.timers c.now subs).1 c.now
  let next : State μ lim := {s with route := r.state, clock := c, commands.timers := d.1}
  let t := sampled cfg subs (armed {next with commands.timers := (reconcile next.commands.timers next.clock.now subs).1} subs) drive
  have same : t.1.queue = s.queue := by
    change (sampled cfg subs (armed _ subs) drive).1.queue = _
    unfold sampled armed
    repeat' split
    all_goals rfl
  refine ⟨t.1,r.emissions ++ (d.2 ++ t.2).map (·,none),same,?_⟩
  change (reported _ _).state.queue = _ ∧ (reported _ _).retry = _
  unfold reported
  split <;> exact ⟨rfl,rfl⟩

end Host

namespace Runtime

variable {P : Handlers μ → Prop} {Q : μ → Prop}

-- What `publishWindow` can end in. Copies of private functions, equal by definition.
private def focused (s : State Unit μ lim) : State Unit μ lim × List Error :=
  match s.focus with
  | none => (s,[])
  | some id =>
    let r := Route.requestFocus (Host.routing s.cfg.host s.subscriptions) s.host.route id
    ({s with host := {s.host with route := r.state}, focus := none},r.errors)

private def failed (s : State Unit μ lim) (e : Error) : Publication Unit μ lim :=
  let kept := s.keepView
  {kept with
    state := {kept.state with
      host.route.scrollTo := none
      host.route.behind := s.host.route.behind || s.renewal != .done
      transitions := {}, scrollFix := [], animation.scroll := {}, animation.controls := {},
      animation.tracks := [], animation.pending := none, animation.clock.lastFrame := none}
    errors := [e]}

private def installed (p : Program Unit μ Empty Unit) (s : State Unit μ lim) (f : Rendered Unit μ Empty lim)
    (front : Option (Cache lim)) : Publication Unit μ lim :=
  let subs := Sub.resolve (· == .main) (p.subscriptions s.model)
  let ratio := s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor
  let told := Host.enqueue s.dispatchHost (s.scaleNews subs)
  let moved := Host.rescale s.cfg.host s.subscriptions told.state ratio
  let h := Host.present s.cfg.host subs moved.state f.snapshot.layout.root (s.renewal == .due)
  let (next,errors) := focused {s with
    beforeScale := none, host := h.state, stagedDrag := none, animation := f.animation, scrollFix := f.scrollFix
    transitions := f.transitions, front, tree := some f.snapshot.tree, subscriptions := subs, reported := if Route.hearsScale subs then some s.cfg.context.scale else none
    title := f.snapshot.title, dirty := false, renewal := s.renewal.shown, cfg.target.force := false}
  let stale := ControlInput.ofRoute next.host.route != next.cfg.context.controls
  { state := {next with dirty := stale || !f.scrollFix.isEmpty}, retry := told.retry ++ moved.retry ++ h.retry
    errors := f.errors ++ moved.errors ++ h.errors ++ errors, ops := f.ops
    cancelTasks := h.cancelTasks, blockedSlots := h.blockedSlots, published := true }

-- What a publication with a new view is.
private theorem publishWindow_new (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ))
    (yes : (publishWindow mode s w subs).published = true) :
    ∃ f front, publishWindow mode s w subs = installed (windowProgram w subs) s f front := by
  revert yes
  unfold publishWindow
  dsimp only
  split
  · split
    · rename_i post ok
      intro _
      iterate 9
        try (conv at ok => lhs; whnf)
        try (split at ok <;> try contradiction)
      cases ok
      exact ⟨_,_,rfl⟩
    · intro yes
      conv at yes => lhs; whnf
      cases yes
  · simp only [publish]
    split
    · exact nofun
    split
    · exact nofun
    split
    · split
      · intro yes
        conv at yes => lhs; whnf
        cases yes
      · exact fun _ => ⟨_,_,rfl⟩
    · exact nofun

-- What a publication without one is.
private theorem publishWindow_plain (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ))
    (no : (publishWindow mode s w subs).published = false) :
    (publishWindow mode s w subs) = {state := s} ∨ (publishWindow mode s w subs) = shutdown s ∨
    (∃ e, (publishWindow mode s w subs) = failed s e) ∨ (publishWindow mode s w subs) = {state := (focused s).1,errors := (focused s).2} := by
  revert no
  unfold publishWindow
  dsimp only
  split
  · split
    · rename_i post ok
      intro no
      exfalso
      iterate 9
        try (conv at ok => lhs; whnf)
        try (split at ok <;> try contradiction)
      cases ok
      conv at no => lhs; whnf
      cases no
    · exact fun _ => .inr (.inr (.inl ⟨_,rfl⟩))
  · simp only [publish]
    split
    · exact fun _ => .inl rfl
    split
    · exact fun _ => .inr (.inl rfl)
    split
    · split
      · exact fun _ => .inr (.inr (.inl ⟨_,rfl⟩))
      · intro no
        conv at no => lhs; whnf
        cases no
    · exact fun _ => .inr (.inr (.inr rfl))
/-- **A window that ends leaves no message that belongs to a view.** -/
theorem shutdown_free {s : State Unit μ lim} (h : s.host.Free) :
    ∀ x ∈ (shutdown s).state.host.queue.items.toList ++ (shutdown s).retry, x.owner = none := Host.close_free s.cfg.host h

private theorem focused_queue (s : State Unit μ lim) : (focused s).1.host.queue = s.host.queue := by
  unfold focused; split <;> rfl

/-- **A publication leaves no message that belongs to a view**, if none waited. -/
theorem publishWindow_free (mode : Mode μ) {s : State Unit μ lim} (h : s.host.Free) (w : WindowSpec μ) (subs : List (Sub μ)) :
    ∀ x ∈ (publishWindow mode s w subs).state.host.queue.items.toList ++ (publishWindow mode s w subs).retry, x.owner = none := by
  cases drawn : (publishWindow mode s w subs).published with
  | true =>
    obtain ⟨f,front,eq⟩ := publishWindow_new mode s w subs drawn
    rw [eq]
    unfold installed
    dsimp only
    rw [focused_queue]
    dsimp only
    have told := Host.enqueue_free (s := s.dispatchHost) h (s.scaleNews (Sub.resolve (· == .main) ((windowProgram w subs).subscriptions s.model)))
    have moved := Host.rescale_free s.cfg.host s.subscriptions told.state
      (s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor)
    have shown := Host.present_free s.cfg.host (Sub.resolve (· == .main) ((windowProgram w subs).subscriptions s.model)) moved.state
      f.snapshot.layout.root (s.renewal == .due)
    intro x mem
    simp only [List.mem_append] at mem
    rcases mem with mem | (mem | mem) | mem
    · exact shown.state x mem
    · exact told.retry x mem
    · exact moved.retry x mem
    · exact shown.retry x mem
  | false =>
    rcases publishWindow_plain mode s w subs drawn with eq | eq | ⟨e,eq⟩ | eq <;> rw [eq]
    · intro x mem; exact h x (by simpa using mem)
    · exact shutdown_free h
    · exact Host.enqueue_free (s := s.host) h s.restoredNews
    · dsimp only; rw [focused_queue]; intro x mem; exact h x (by simpa using mem)

/-- **A window without a new view keeps only what it had.** The declaration that it did not draw adds nothing. -/
theorem publishWindow_undrawn [Unicode.LineEndsAlone] (mode : Mode μ) {s : State Unit μ lim} (gives : ∀ h, P h → h.Gives Q)
    (h : s.Every P Q) (w : WindowSpec μ) (subs : List (Sub μ)) (no : (publishWindow mode s w subs).published = false) :
    (publishWindow mode s w subs).Says P Q := by
  rcases publishWindow_plain mode s w subs no with eq | eq | ⟨e,eq⟩ | eq <;> rw [eq]
  · exact ⟨h,by simp⟩
  · exact shutdown_says gives h
  · have kept := keepView_says h
    exact ⟨⟨⟨kept.1.1.1,kept.1.1.2⟩,h.2⟩,kept.2⟩
  · refine ⟨?_,by simp⟩
    dsimp only
    unfold focused
    split
    · exact h
    · exact ⟨⟨⟨(Route.requestFocus_says (Q := Q) h.1.1.1 _).1,Route.requestFocus_seated _ _ _⟩,h.1.2⟩,h.2⟩

end Runtime
end LeanGtk

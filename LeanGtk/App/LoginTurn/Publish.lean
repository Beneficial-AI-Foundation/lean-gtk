import LeanGtk.App.Windows

/-! # What the publisher of a window leaves (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

`publishWindow` draws a declared window, or ends it, or keeps the view that it has. Facts about the messages that it
leaves, for any program:

* It leaves only messages that belong to no view, if no message waited before (`publishWindow_free`, `shutdown_free`).
* If it draws nothing, the window keeps only what it had. The new declaration adds nothing (`publishWindow_undrawn`).
* A window that hears nothing gets no timer from an input or a publication (`receiveInput_timed`, `publishWindow_timed`).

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

theorem withdraw_free (cfg : Config μ lim) {s : State μ lim} (h : s.Free) (first : List μ) : (withdraw cfg s first).Free :=
  transactions_free (s := {s with commands := _,route := _}) h _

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

/-- **A clock sample for a window that hears nothing.** The new messages wait at the end and belong to no view. They have `Q` if
those of the router and of the timers have it. The route is that of the router. -/
theorem clock_alone {Q : μ → Prop} (cfg : Config μ lim) (s : State μ lim) (now : Instant) (drive : Scheduler.Drive)
    (timers : ∀ t ∈ s.commands.timers.entries, Q t.message)
    (route : ∀ m ∈ (Route.clock (routing cfg []) s.route (s.clock.tick now).now).messages, Q m) :
    (clock cfg [] s now drive).state.route = (Route.clock (routing cfg []) s.route (s.clock.tick now).now).state ∧
    ∃ new, (clock cfg [] s now drive).state.queue.items.toList ++ (clock cfg [] s now drive).retry =
        s.queue.items.toList ++ new ∧ ∀ x ∈ new, x.owner = none ∧ Q x.message := by
  let c := s.clock.tick now
  let r := Route.clock (routing cfg []) s.route c.now
  let d := due (reconcile s.commands.timers c.now []).1 c.now
  let next : State μ lim := {s with route := r.state, clock := c, commands.timers := d.1}
  let t := sampled cfg [] (armed {next with commands.timers := (reconcile next.commands.timers next.clock.now []).1} []) drive
  have same : t.1.queue = s.queue ∧ t.1.route = r.state ∧ t.2 = [] := by
    change (sampled cfg [] (armed _ []) drive).1.queue = _ ∧ (sampled cfg [] (armed _ []) drive).1.route = _ ∧
      (sampled cfg [] (armed _ []) drive).2 = _
    unfold sampled armed
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl⟩
  have ticks := (due_gives (reconcile_gives (subs := []) (fun _ no => by cases no) timers c.now) c.now).2
  let xs := r.emissions ++ (d.2 ++ t.2).map (·,none)
  have whole : (clock cfg [] s now drive).state.route = t.1.route ∧
      (clock cfg [] s now drive).state.queue = (enqueueTransactions t.1 xs).state.queue ∧
      (clock cfg [] s now drive).retry = (enqueueTransactions t.1 xs).retry := by
    change (reported _ _).state.route = _ ∧ (reported _ _).state.queue = _ ∧ (reported _ _).retry = _
    unfold reported
    split <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨whole.1.trans same.2.1,xs.map fun x => ⟨x.1,none,x.2⟩,?_,fun x mem => ?_⟩
  · rw [whole.2.1,whole.2.2,← same.1]; exact offer_order ..
  · obtain ⟨y,sent,rfl⟩ := List.mem_map.mp mem
    refine ⟨rfl,?_⟩
    rcases List.mem_append.mp sent with mem | mem
    · exact route _ (List.mem_map_of_mem mem)
    · rw [same.2.2,List.append_nil] at mem
      obtain ⟨m,here,rfl⟩ := List.mem_map.mp mem
      exact ticks m here

/-! ### Timers

A window that hears nothing gets no timer but that of a command. -/

variable {Q : μ → Prop}

/-- Each timer has a message with `Q`. -/
def State.Timed (Q : μ → Prop) (s : State μ lim) : Prop := ∀ t ∈ s.commands.timers.entries, Q t.message

private theorem armed_timed {s : State μ lim} (h : s.Timed Q) (subs : List (Sub μ)) : (armed s subs).Timed Q := by
  unfold armed; split <;> exact h

private theorem reconciled {s : State μ lim} (h : s.Timed Q) (now : Instant) :
    ∀ t ∈ (reconcile s.commands.timers now []).1.entries, Q t.message :=
  reconcile_gives (subs := []) (fun _ no => by cases no) h now

theorem clock_timed (cfg : Config μ lim) {s : State μ lim} (h : s.Timed Q) (now : Instant) (drive : Scheduler.Drive) :
    (clock cfg [] s now drive).state.Timed Q := by
  let c := s.clock.tick now
  let r := Route.clock (routing cfg []) s.route c.now
  let d := due (reconcile s.commands.timers c.now []).1 c.now
  let next : State μ lim := {s with route := r.state, clock := c, commands.timers := d.1}
  let t := sampled cfg [] (armed {next with commands.timers := (reconcile next.commands.timers next.clock.now []).1} []) drive
  have fired : next.Timed Q := (due_gives (reconciled h c.now) c.now).1
  have fine : t.1.Timed Q := by
    have := armed_timed (s := {next with commands.timers := (reconcile next.commands.timers next.clock.now []).1})
      (reconciled fired next.clock.now) []
    change (sampled cfg [] (armed _ []) drive).1.Timed Q
    unfold sampled
    repeat' split
    all_goals exact this
  have whole : (clock cfg [] s now drive).state.commands = t.1.commands := by
    change (reported _ _).state.commands = _
    unfold reported
    split <;> rfl
  unfold State.Timed
  rw [whole]; exact fine

theorem present_timed (cfg : Config μ lim) {s : State μ lim} (h : s.Timed Q) (root : LaidOut μ lim) (fresh : Bool) :
    (present cfg [] s root fresh).state.Timed Q := by
  let r := Route.present (routing cfg []) s.route s.clock.now root fresh
  let commands := (Commands.cancelDead r.state.session s.commands).1
  let next := armed {s with commands := {commands with timers := (reconcile commands.timers s.clock.now []).1}} []
  have fine : next.Timed Q := armed_timed (s := {s with commands := {commands with timers := (reconcile commands.timers s.clock.now []).1}}) (reconciled (s := s) h s.clock.now) []
  change (reported _ _).state.Timed Q
  unfold reported
  split <;> exact fine

theorem rescale_timed (cfg : Config μ lim) (subs : List (Sub μ)) {s : State μ lim} (h : s.Timed Q) (ratio : Option Rat) :
    (rescale cfg subs s ratio).state.Timed Q := by
  cases ratio <;> exact h

theorem taskDone_timed {s : State μ lim} (h : s.Timed Q) (id : TaskId) (m : μ) : (taskDone s id m).state.Timed Q := by
  change ∀ t ∈ (Commands.taskDone s.route.session s.commands id m).1.timers.entries, Q t.message
  have kept : (Commands.taskDone s.route.session s.commands id m).1.timers = s.commands.timers := by
    unfold Commands.taskDone
    split
    · rfl
    · dsimp only; split <;> rfl
  rw [kept]; exact h

end Host

namespace Runtime

variable {P : Handlers μ → Prop} {Q : μ → Prop}

-- What a drawn window becomes. `installFrame` with any picture to keep, so that no proof about its size is needed.
private def installed (p : Program Unit μ Empty Unit) (s : State Unit μ lim) (f : Rendered Unit μ Empty lim)
    (front : Option (Cache lim)) : Publication Unit μ lim :=
  let subs := Sub.resolve (· == .main) (p.subscriptions s.model)
  let ratio := s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor
  let told := Host.enqueue s.dispatchHost (s.scaleNews subs)
  let moved := Host.rescale s.cfg.host s.subscriptions told.state ratio
  let h := Host.present s.cfg.host subs moved.state f.snapshot.layout.root (s.renewal == .due)
  let (next,errors) := applyFocus {s with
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
      rw [fallback_published] at yes
      cases yes
  · simp only [publish]
    split
    · exact nofun
    split
    · exact nofun
    split
    · split
      · intro yes
        rw [fallback_published] at yes
        cases yes
      · exact fun _ => ⟨_,_,rfl⟩
    · exact nofun

/-- What a publication without one is: nothing, the end of the window, the old view with an error, its
withdrawal, or a new focus. -/
theorem publishWindow_plain (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ))
    (no : (publishWindow mode s w subs).published = false) :
    (publishWindow mode s w subs) = {state := s} ∨ (publishWindow mode s w subs) = shutdown s ∨
    (∃ e, (publishWindow mode s w subs) = failedFrame s e) ∨
    (∃ e, (publishWindow mode s w subs) = withdrawFrame s e) ∨ (publishWindow mode s w subs) =
        {state := (applyFocus s).1,errors := (applyFocus s).2} := by
  have fell (p : Program Unit μ Empty Unit) (e : Error) : fallback mode p s e = {state := s} ∨ fallback mode p s e = shutdown s ∨
      (∃ e', fallback mode p s e = failedFrame s e') ∨ (∃ e', fallback mode p s e = withdrawFrame s e') ∨
      fallback mode p s e = {state := (applyFocus s).1,errors := (applyFocus s).2} := by
    unfold fallback
    split
    · exact .inr (.inr (.inr (.inl ⟨e,rfl⟩)))
    · exact .inr (.inr (.inl ⟨e,rfl⟩))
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
    · exact fun _ => fell _ _
  · simp only [publish]
    split
    · exact fun _ => .inl rfl
    split
    · exact fun _ => .inr (.inl rfl)
    split
    · split
      · exact fun _ => fell _ _
      · intro no
        conv at no => lhs; whnf
        cases no
    · exact fun _ => .inr (.inr (.inr (.inr rfl)))

/-- **A window that ends leaves no message that belongs to a view.** -/
theorem shutdown_free {s : State Unit μ lim} (h : s.host.Free) :
    ∀ x ∈ (shutdown s).state.host.queue.items.toList ++ (shutdown s).retry, x.owner = none := Host.close_free s.cfg.host h

theorem applyFocus_queue (s : State Unit μ lim) : (applyFocus s).1.host.queue = s.host.queue := by
  unfold applyFocus; split <;> rfl

/-- **A publication leaves no message that belongs to a view**, if none waited. -/
theorem publishWindow_free (mode : Mode μ) {s : State Unit μ lim} (h : s.host.Free) (w : WindowSpec μ) (subs : List (Sub μ)) :
    ∀ x ∈ (publishWindow mode s w subs).state.host.queue.items.toList ++ (publishWindow mode s w subs).retry, x.owner = none := by
  cases drawn : (publishWindow mode s w subs).published with
  | true =>
    obtain ⟨f,front,eq⟩ := publishWindow_new mode s w subs drawn
    rw [eq]
    unfold installed
    dsimp only
    rw [applyFocus_queue]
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
    rcases publishWindow_plain mode s w subs drawn with eq | eq | ⟨e,eq⟩ | ⟨e,eq⟩ | eq <;> rw [eq]
    · intro x mem; exact h x (by simpa using mem)
    · exact shutdown_free h
    · exact Host.enqueue_free (s := s.host) h s.restoredNews
    · exact Host.withdraw_free s.cfg.host h s.restoredNews
    · dsimp only; rw [applyFocus_queue]; intro x mem; exact h x (by simpa using mem)

/-- **A window without a new view keeps only what it had.** The declaration that it did not draw adds nothing. -/
theorem publishWindow_undrawn [Unicode.LineEndsAlone] (mode : Mode μ) {s : State Unit μ lim} (gives : ∀ h, P h → h.Gives Q)
    (h : s.Every P Q) (w : WindowSpec μ) (subs : List (Sub μ)) (no : (publishWindow mode s w subs).published = false) :
    (publishWindow mode s w subs).Says P Q := by
  rcases publishWindow_plain mode s w subs no with eq | eq | ⟨e,eq⟩ | ⟨e,eq⟩ | eq <;> rw [eq]
  · exact ⟨h,by simp⟩
  · exact shutdown_says gives h
  · have kept := keepView_says h
    exact ⟨⟨⟨kept.1.1.1,kept.1.1.2⟩,h.2⟩,kept.2⟩
  · exact withdrawFrame_says gives h e
  · refine ⟨?_,by simp⟩
    dsimp only
    unfold applyFocus
    split
    · exact h
    · exact ⟨⟨⟨(Route.requestFocus_says (Q := Q) h.1.1.1 _).1,Route.requestFocus_seated _ _ _⟩,h.1.2⟩,h.2⟩

private theorem focus_timed {σ : Type} {Q : μ → Prop} {s : State σ μ lim} (h : s.host.Timed Q) : (applyFocus s).1.host.Timed Q := by
  unfold applyFocus; split <;> exact h

/-- **An input to a window that hears nothing** starts no timer. -/
theorem receiveInput_timed {σ ε ρ : Type} {Q : μ → Prop} (p : Program σ μ ε ρ) {s : State σ μ lim} (h : s.host.Timed Q)
    (deaf : s.subscriptions = []) (i : HostInput μ ρ) : (receiveInput p s i).state.Timed Q := by
  have base : s.dispatchHost.Timed Q := h
  unfold receiveInput
  rw [deaf]
  have all (j : HostInput μ ρ) :
      (Host.input {p with subscriptions := fun _ => []} s.model s.cfg.host s.dispatchHost j).state.Timed Q := by
    cases j with
    | clock now => exact Host.clock_timed s.cfg.host base now .grid
    | taskDone id m => exact Host.taskDone_timed base id m
    | _ => exact base
  exact all _

/-- **A publication to a window that hears nothing** starts no timer. -/
theorem publishWindow_timed {Q : μ → Prop} (mode : Mode μ) {s : State Unit μ lim} (h : s.host.Timed Q) (w : WindowSpec μ) :
    (publishWindow mode s w []).state.host.Timed Q := by
  cases drawn : (publishWindow mode s w []).published with
  | true =>
    obtain ⟨f,front,eq⟩ := publishWindow_new mode s w [] drawn
    rw [eq]
    unfold installed
    refine focus_timed (s := {s with host := _,beforeScale := _,stagedDrag := _,animation := _,scrollFix := _,transitions := _
                                     front := _,tree := _,subscriptions := _,reported := _,title := _,dirty := _,renewal := _
                                     cfg := _}) ?_
    exact Host.present_timed s.cfg.host (Host.rescale_timed _ _ (by exact h) _) _ _
  | false =>
    rcases publishWindow_plain mode s w [] drawn with eq | eq | ⟨e,eq⟩ | ⟨e,eq⟩ | eq <;> rw [eq]
    · exact h
    · exact fun t no => by cases no
    · exact h
    · exact h
    · exact focus_timed h

/-- **Messages without a command** start no timer. -/
theorem update_timed {σ ε ρ : Type} {Q : μ → Prop} {p : Program σ μ ε ρ} (calm : ∀ msg m, (p.update msg m).2 = [])
    {s : State σ μ lim} {incoming : Host.Output μ lim} (h : incoming.state.Timed Q) (clips : incoming.clips = [])
    (i : HostInput μ ρ) (drive : Scheduler.Drive) : (update .ordinary p s incoming [] i drive).state.host.Timed Q := by
  have none_ (ms : List μ) (m : σ) : (Snapshot.fold p m ms).commands = [] := by
    rw [Snapshot.fold_eq]
    have all (acc : Snapshot.Batch σ μ ε) (empty : acc.commands = []) :
        (ms.foldl (Snapshot.update p) acc).commands = [] := by
      induction ms generalizing acc with
      | nil => exact empty
      | cons x xs ih => exact ih _ (by simp only [Snapshot.update,calm,empty]; rfl)
    exact all _ rfl
  refine Commands.run_gives (Q := Q) _ _ h fun c mem => ?_
  have writes : (incoming.writes : List (Cmd μ ε)) = [] := by unfold Host.Output.writes; rw [clips]; rfl
  rw [writes,none_] at mem
  cases mem

end Runtime
end LeanGtk

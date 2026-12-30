import LeanGtk.App.LoginRoute.Whole

/-! # The queue, the timers and the frames of two hosts (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

Two hosts are alike if their routes are (`Route.State.Alike`), if equally many messages wait and these are related in
pairs, and if everything else is equal (`State.Alike`): the clock, the timers, the tasks and the effects. This file has
what the functions of `App/Host.lean` share. It is about any program and any relation `r` of messages, and publication
uses it too.

No running code uses this module. -/

namespace LeanGtk

variable {μ ν : Type} {lim : Limits}

/-! ## Lists of related entries -/

theorem Pairs.nil {β γ : Type} {r : β → γ → Prop} : Pairs r [] [] := ⟨rfl,fun _ _ _ left => by cases left⟩

theorem Pairs.cons {β γ : Type} {r : β → γ → Prop} {x : β} {y : γ} {xs : List β} {ys : List γ} (head : r x y)
    (tail : Pairs r xs ys) : Pairs r (x :: xs) (y :: ys) := by
  refine ⟨congrArg (· + 1) tail.1,fun i a b left right => ?_⟩
  cases i with
  | zero => cases left; cases right; exact head
  | succ i => exact tail.2 i a b left right

/-- Two such lists are both empty, or both have a first entry. -/
theorem Pairs.elim {β γ : Type} {r : β → γ → Prop} {xs : List β} {ys : List γ} (h : Pairs r xs ys) :
    (xs = [] ∧ ys = []) ∨ ∃ x y us vs, xs = x :: us ∧ ys = y :: vs ∧ r x y ∧ Pairs r us vs := by
  cases xs with
  | nil => exact .inl ⟨rfl,List.length_eq_zero_iff.mp h.1.symm⟩
  | cons x us => cases ys with
    | nil => exact absurd h.1 (by simp)
    | cons y vs => exact .inr ⟨x,y,us,vs,rfl,rfl,h.2 0 x y rfl rfl,Nat.succ.inj h.1,
        fun i a b left right => h.2 (i+1) a b left right⟩

theorem Pairs.mono {β γ : Type} {r q : β → γ → Prop} (weaker : ∀ x y, r x y → q x y) {xs : List β} {ys : List γ}
    (h : Pairs r xs ys) : Pairs q xs ys := ⟨h.1,fun i x y left right => weaker x y (h.2 i x y left right)⟩

theorem Pairs.map {β γ δ κ : Type} {r : β → γ → Prop} {q : δ → κ → Prop} {f : β → δ} {g : γ → κ}
    (each : ∀ x y, r x y → q (f x) (g y)) {xs : List β} {ys : List γ} (h : Pairs r xs ys) :
    Pairs q (xs.map f) (ys.map g) := by
  induction xs generalizing ys with
  | nil => rcases h.elim with ⟨_,rfl⟩ | ⟨_,_,_,_,no,_⟩
           · exact .nil
           · cases no
  | cons x xs ih => rcases h.elim with ⟨no,_⟩ | ⟨_,_,_,_,eq,rfl,head,tail⟩
                    · cases no
                    · cases eq; exact .cons (each _ _ head) (ih tail)

theorem Pairs.filterMap {β γ δ κ : Type} {r : β → γ → Prop} {q : δ → κ → Prop} {f : β → Option δ} {g : γ → Option κ}
    (each : ∀ x y, r x y → Option.Rel q (f x) (g y)) {xs : List β} {ys : List γ} (h : Pairs r xs ys) :
    Pairs q (xs.filterMap f) (ys.filterMap g) := by
  induction xs generalizing ys with
  | nil => rcases h.elim with ⟨_,rfl⟩ | ⟨_,_,_,_,no,_⟩
           · exact .nil
           · cases no
  | cons x xs ih =>
    rcases h.elim with ⟨no,_⟩ | ⟨_,y,_,_,eq,rfl,head,tail⟩
    · cases no
    cases eq
    have one := each _ _ head
    rw [List.filterMap_cons,List.filterMap_cons]
    cases a : f x <;> cases b : g y <;> rw [a,b] at one <;> cases one
    · exact ih tail
    · rename_i same; exact .cons same (ih tail)

theorem Pairs.take {β γ : Type} {r : β → γ → Prop} (n : Nat) {xs : List β} {ys : List γ} (h : Pairs r xs ys) :
    Pairs r (xs.take n) (ys.take n) := by
  refine ⟨by simp only [List.length_take,h.1],fun i x y left right => ?_⟩
  rw [List.getElem?_take] at left right
  split at left
  · rename_i small; rw [ite_eq_left small] at right; exact h.2 i x y left right
  · cases left

theorem Pairs.drop {β γ : Type} {r : β → γ → Prop} (n : Nat) {xs : List β} {ys : List γ} (h : Pairs r xs ys) :
    Pairs r (xs.drop n) (ys.drop n) := by
  refine ⟨by simp only [List.length_drop,h.1],fun i x y left right => ?_⟩
  rw [List.getElem?_drop] at left right
  exact h.2 _ x y left right

/-! ## Events -/

/-- **The validator makes events of one kind from two inputs that nobody can tell apart.** Only the key or the text may
differ. -/
theorem Route.EventAlike.events {α : Type} {s t : Route.State μ lim α} {e f : RawEvent} (event : EventAlike s t e f)
    (v : Validator.State) :
    (Validator.run lim v [e]).events.map Event.kind = (Validator.run lim v [f]).events.map Event.kind := by
  cases event <;> rfl

namespace Host

/-! ## Alike hosts -/

/-- Two messages that wait. -/
structure Pending.Alike (r : μ → μ → Prop) (a b : Pending μ) : Prop where
  message : r a.message b.message
  owner : a.owner = b.owner
  animation : a.animation = b.animation

theorem Pending.Alike.refl {r : μ → μ → Prop} (refl : ∀ m, r m m) (a : Pending μ) : a.Alike r a := ⟨refl _,rfl,rfl⟩

/-- **Two hosts that nobody can tell apart**, up to the relation `r` of messages. -/
structure State.Alike (r : μ → μ → Prop) (a b : State μ lim) : Prop where
  route : a.route.Alike b.route
  queue : Pairs (Pending.Alike r) a.queue.items.toList b.queue.items.toList
  rest : {a with route := .initial {},queue := {}} = {b with route := .initial {},queue := {}}

theorem State.Alike.refl {r : μ → μ → Prop} (refl : ∀ m, r m m) (s : State μ lim) : s.Alike r s :=
  ⟨.refl _,.refl (Pending.Alike.refl refl) _,rfl⟩

/-- **The two results of a function of the host** that nobody can tell apart. As in the router, the events are not in it:
they have the keys and texts of the input. Only an input has any (`input_events`), and `events_alike` says what they
have in common. -/
structure Output.Alike (r : μ → μ → Prop) (x y : Output μ lim) : Prop where
  state : x.state.Alike r y.state
  retry : Pairs (Pending.Alike r) x.retry y.retry
  errors : x.errors = y.errors
  cancelTasks : x.cancelTasks = y.cancelTasks
  blockedSlots : x.blockedSlots = y.blockedSlots
  clips : x.clips = y.clips
  refused : x.refused = y.refused

variable {r : μ → μ → Prop} {s t : State μ lim}

/-- The first host is the second one with another route and other messages. -/
theorem State.Alike.eq (same : s.Alike r t) : s = {t with route := s.route,queue := s.queue} :=
  congrArg (fun u : State μ lim => {u with route := s.route,queue := s.queue}) same.rest

theorem State.Alike.part {β : Type} (same : s.Alike r t) (f : State μ lim → β)
    (public_ : ∀ (u : State μ lim) route queue, f {u with route,queue} = f u := by intros; rfl) : f s = f t := by
  rw [same.eq,public_]

theorem State.Alike.commands (same : s.Alike r t) : s.commands = t.commands := same.part (·.commands)
theorem State.Alike.clock (same : s.Alike r t) : s.clock = t.clock := same.part (·.clock)
theorem State.Alike.anchor (same : s.Alike r t) : s.frameAnchor = t.frameAnchor := same.part (·.frameAnchor)

/-- Another route in both. -/
theorem State.Alike.reroute (same : s.Alike r t) {a b : Route.State μ lim SecureAction.State} (route : a.Alike b) :
    ({s with route := a} : State μ lim).Alike r {t with route := b} := ⟨route,same.queue,same.rest⟩

/-- The same new commands, clock and start of the last frame in both. -/
theorem State.Alike.with_ (same : s.Alike r t) (commands : Commands.State μ lim) (clock : Scheduler.Clock)
    (frameAnchor : Option Instant) :
    ({s with commands,clock,frameAnchor} : State μ lim).Alike r {t with commands,clock,frameAnchor} :=
  ⟨same.route,same.queue,rfl⟩

/-- The same new commands in both. -/
theorem State.Alike.command (same : s.Alike r t) (commands : Commands.State μ lim) :
    ({s with commands} : State μ lim).Alike r {t with commands} :=
  ⟨same.route,same.queue,congrArg (fun u : State μ lim => {u with commands}) same.rest⟩

/-- Nothing but the state. -/
theorem Output.Alike.quiet (same : s.Alike r t) : ({state := s} : Output μ lim).Alike r {state := t} :=
  ⟨same,.nil,rfl,rfl,rfl,rfl,rfl⟩

/-- As many messages wait in both. -/
theorem State.Alike.waits (same : s.Alike r t) : s.queue.items.size = t.queue.items.size := by
  rw [← Array.length_toList,← Array.length_toList]; exact same.queue.1

theorem State.Alike.idle (same : s.Alike r t) : s.queue.items.isEmpty = t.queue.items.isEmpty := by
  simp only [Array.isEmpty,same.waits]

/-! ## The queue -/

/-- **`Host.offer`**: the same number of messages finds room, and the same number goes back. -/
theorem offer_alike (same : s.Alike r t) {xs ys : List (Pending μ)} (new : Pairs (Pending.Alike r) xs ys) :
    (offer s xs).Alike r (offer t ys) := by
  refine ⟨⟨same.route,?_,same.rest⟩,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp only [offer,Array.toList_append,same.waits]
    exact same.queue.append (new.take _)
  · simp only [offer,same.waits]
    exact new.drop _

/-- **`Host.enqueue`** -/
theorem enqueue_alike (same : s.Alike r t) {xs ys : List μ} (new : Pairs r xs ys) :
    (enqueue s xs).Alike r (enqueue t ys) := offer_alike same (new.map fun _ _ h => ⟨h,rfl,rfl⟩)

/-- **`Host.enqueueTransactions`** -/
theorem enqueueTransactions_alike (same : s.Alike r t) {xs ys : List (μ × Option Animation)}
    (new : Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) xs ys) :
    (enqueueTransactions s xs).Alike r (enqueueTransactions t ys) := offer_alike same (new.map fun _ _ h => ⟨h.1,rfl,h.2⟩)

/-- **`Host.drain`**: a portion of the same size, and alike hosts after it. -/
theorem drain_alike (same : s.Alike r t) :
    (drain s).state.Alike r (drain t).state ∧
      Pairs (Pending.Alike r) (drain s).items.toList (drain t).items.toList := by
  have size := same.waits
  unfold drain BoundedQueue.drainFrame BoundedQueue.drain
  dsimp only
  refine ⟨⟨same.route,?_,same.rest⟩,?_⟩
  · simp only [Array.toList_extract,List.extract_eq_take_drop,size]
    exact (same.queue.drop _).take _
  · simp only [Array.toList_extract,List.extract_eq_take_drop]
    exact (same.queue.drop _).take _

/-- A message is delivered in both or in neither: its owner is public. -/
theorem live_same {a b : Lifecycle.Session μ} (same : a.Same b) (o : Option Lifecycle.Owner) :
    Commands.live a o = Commands.live b o := by
  unfold Commands.live
  cases o with
  | none => rfl
  | some o => dsimp only; rw [same.owner]

/-- **The messages of a portion**, each with its animation. Equally many reach the program. -/
theorem transactions_alike (same : s.Alike r t) :
    Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) (drain s).transactions (drain t).transactions := by
  obtain ⟨after,items⟩ := drain_alike same
  refine items.filterMap fun x y h => ?_
  unfold Pending.deliver
  rw [live_same after.route.session,h.owner,h.animation]
  split
  · exact .some ⟨h.message,rfl⟩
  · exact .none

theorem messages_alike (same : s.Alike r t) : Pairs r (drain s).messages (drain t).messages := by
  rw [← Portion.transaction_messages,← Portion.transaction_messages]
  exact (transactions_alike same).map fun _ _ h => h.1

/-! ## Timers and frames

They hold messages of the program's own subscriptions and commands, which are equal in both. -/

-- A copy of the private `register` of `App/Host.lean`, equal to it by definition.
private def registered (s : State μ lim) (subs : List (Sub μ)) : State μ lim × List Nat :=
  let (timers,blocked) := reconcile s.commands.timers s.clock.now subs
  let next : State μ lim := {s with commands.timers := timers}
  (if animation subs then {next with frameAnchor := next.frameAnchor <|> some next.clock.now}
    else {next with frameAnchor := none,clock.lastFrame := none},blocked)

private theorem registered_alike (same : s.Alike r t) (subs : List (Sub μ)) :
    (registered s subs).1.Alike r (registered t subs).1 ∧ (registered s subs).2 = (registered t subs).2 := by
  unfold registered
  dsimp only
  rw [same.commands,same.clock,same.anchor]
  refine ⟨?_,rfl⟩
  split
  · exact same.with_ _ _ _
  · exact same.with_ _ _ _

private theorem report_alike {x y : Output μ lim} (same : x.Alike r y) (blocked : List Nat) :
    (if blocked.isEmpty then x else
      {x with blockedSlots := blocked,errors := x.errors ++ [.limitExceeded .eventQueue (lim.eventQueue + blocked.length)
        lim.eventQueue]}).Alike r
    (if blocked.isEmpty then y else
      {y with blockedSlots := blocked,errors := y.errors ++ [.limitExceeded .eventQueue (lim.eventQueue + blocked.length)
        lim.eventQueue]}) := by
  split
  · exact same
  · exact {same with errors := by simp only [same.errors],blockedSlots := rfl}

private def sampled (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (drive : Scheduler.Drive) :
    State μ lim × List μ :=
  match s.frameAnchor,drive.pace s.paced cfg.interval with
  | some anchor,some pace =>
    if s.clock.now < anchor + pace then (s,[]) else
      let (clock,info) := drive.publish s.clock cfg.interval cfg.frameCap
      ({s with clock,frameAnchor := some clock.now},Route.frames subs info)
  | _,_ => (s,[])

private theorem sampled_alike (cfg : Config μ lim) (subs : List (Sub μ)) (same : s.Alike r t) (drive : Scheduler.Drive) :
    (sampled cfg subs s drive).1.Alike r (sampled cfg subs t drive).1 ∧
      (sampled cfg subs s drive).2 = (sampled cfg subs t drive).2 := by
  have paced : s.paced = t.paced := same.part (·.paced)
  unfold sampled
  rw [same.anchor,same.clock,paced]
  split
  · split
    · exact ⟨same,rfl⟩
    · refine ⟨?_,rfl⟩
      have := same.with_ s.commands (drive.publish t.clock cfg.interval cfg.frameCap).1
        (some (drive.publish t.clock cfg.interval cfg.frameCap).1.now)
      exact ⟨this.route,this.queue,by have c := same.commands; dsimp only; rw [c]⟩
  · exact ⟨same,rfl⟩

/-- **`Host.clock`** from alike results of the router. -/
theorem clock_alike (refl : ∀ m, r m m) (cfg : Config μ lim) (subs : List (Sub μ)) (same : s.Alike r t) (time : Instant)
    (drive : Scheduler.Drive)
    (route : (Route.clock (routing cfg subs) s.route (s.clock.tick time).now).Alike r
      (Route.clock (routing cfg subs) t.route (t.clock.tick time).now)) :
    (clock cfg subs s time drive).Alike r (clock cfg subs t time drive) := by
  let half (u : State μ lim) : State μ lim := {u with
    route := (Route.clock (routing cfg subs) u.route (u.clock.tick time).now).state, clock := u.clock.tick time
    commands.timers := (due (reconcile u.commands.timers (u.clock.tick time).now subs).1 (u.clock.tick time).now).1}
  have whole (u : State μ lim) : clock cfg subs u time drive =
      let a := registered (half u) subs
      let b := sampled cfg subs a.1 drive
      let out : Output μ lim := {enqueueTransactions b.1
        ((Route.clock (routing cfg subs) u.route (u.clock.tick time).now).emissions ++
          ((due (reconcile u.commands.timers (u.clock.tick time).now subs).1 (u.clock.tick time).now).2 ++ b.2).map (·,none))
        with errors := (Route.clock (routing cfg subs) u.route (u.clock.tick time).now).errors}
      if a.2.isEmpty then out else
        {out with blockedSlots := a.2,errors := out.errors ++ [.limitExceeded .eventQueue (lim.eventQueue + a.2.length)
          lim.eventQueue]} := rfl
  have start : (half s).Alike r (half t) := by
    dsimp only [half]
    rw [same.commands]
    refine ⟨route.state,same.queue,?_⟩
    dsimp only
    rw [same.clock,same.anchor]
  obtain ⟨one,blocked⟩ := registered_alike start subs
  obtain ⟨two,frames⟩ := sampled_alike cfg subs one drive
  rw [whole,whole]
  dsimp only
  rw [blocked]
  refine report_alike ?_ _
  have sent := enqueueTransactions_alike two (route.emissions.append
    (Pairs.refl (r := fun a b : μ × Option Animation => r a.1 b.1 ∧ a.2 = b.2) (fun x => ⟨refl x.1,rfl⟩)
      (((due (reconcile s.commands.timers (s.clock.tick time).now subs).1 (s.clock.tick time).now).2 ++
        (sampled cfg subs (registered (half s) subs).1 drive).2).map (·,none))))
  rw [show ((due (reconcile t.commands.timers (t.clock.tick time).now subs).1 (t.clock.tick time).now).2) =
    (due (reconcile s.commands.timers (s.clock.tick time).now subs).1 (s.clock.tick time).now).2 by
      rw [same.commands,same.clock],← frames]
  exact {sent with errors := route.errors}

/-- The rest of `Host.present`, after the router: from alike results of the router the tasks of views that have gone are
cancelled, and the timers and frames are those of the new subscriptions. -/
theorem installed_alike (subs : List (Sub μ)) (same : s.Alike r t)
    {x y : Route.Output μ lim SecureAction.State} (route : x.Alike r y) :
    let next (u : State μ lim) (o : Route.Output μ lim SecureAction.State) : Output μ lim :=
      let (commands,dead) := Commands.cancelDead o.state.session u.commands
      let (armed,blocked) := registered {u with commands} subs
      let out : Output μ lim := {enqueueTransactions {armed with route := o.state} o.emissions with
        errors := o.errors,events := o.events,clips := o.clips,refused := o.errors.filter (· == .secretRefused)
        cancelTasks := dead}
      if blocked.isEmpty then out else
        {out with blockedSlots := blocked,errors := out.errors ++ [.limitExceeded .eventQueue (lim.eventQueue + blocked.length)
          lim.eventQueue]}
    (next s x).Alike r (next t y) := by
  have dead : Commands.cancelDead x.state.session s.commands = Commands.cancelDead y.state.session t.commands := by
    rw [same.commands]
    unfold Commands.cancelDead
    have live := funext (live_same route.state.session)
    rw [live]
  intro next
  dsimp only [next]
  rw [dead]
  obtain ⟨one,blocked⟩ := registered_alike (same.command (Commands.cancelDead y.state.session t.commands).1) subs
  rw [blocked]
  refine report_alike ?_ _
  have sent := enqueueTransactions_alike (one.reroute route.state) route.emissions
  exact {sent with errors := route.errors,cancelTasks := rfl,clips := route.clips
                   refused := by rw [route.errors]}

/-- **`Host.present`** from alike results of the router. That the results of the router are alike asks for
`Route.State.keepsText`, which the caller has to give. -/
theorem present_alike (cfg : Config μ lim) (subs : List (Sub μ)) (same : s.Alike r t) {x y : LaidOut μ lim}
    (fresh : Bool) (route : (Route.present (routing cfg subs) s.route s.clock.now x fresh).Alike r
      (Route.present (routing cfg subs) t.route t.clock.now y fresh)) :
    (present cfg subs s x fresh).Alike r (present cfg subs t y fresh) := installed_alike subs same route

/-! ## The next wake-up -/

/-- **`Host.plan`**: both hosts want to be woken at the same time. -/
theorem plan_alike (cfg : Config μ lim) (subs : List (Sub μ)) (same : s.Alike r t)
    (deadline : Route.deadline s.route = Route.deadline t.route) (dirty pending : Bool) :
    plan cfg subs s dirty pending = plan cfg subs t dirty pending := by
  have paced : s.paced = t.paced := same.part (·.paced)
  unfold plan
  rw [same.idle,paced,same.commands,deadline,same.clock]

end Host
end LeanGtk

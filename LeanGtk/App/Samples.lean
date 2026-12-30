import LeanGtk.App.Publication

/-! # What the monitor of protected actions must have seen (Plan.md §4.6 H-1, H-8, H-9, review/PLAN.md §6)

A protected button takes a press only after the pointer has rested on it for some time, while it was
visible. The router keeps a small state for this, the gate. This file says what that state has to be,
from the outside: from the accepted input, the published views and the ends of a window.

* `Notice` is one such event. The notices of an entry are computed from the call and the state before
  it. No notice reads the gate or the pointer that the router stores.
* `Watch` replays them. It has the screen of `Presented.Screen`, the pointer, and the list of samples
  and resets that a monitor must get.
* `Runtime.History.Run.watched` and `Windows.History.Run.watched` prove that the stored gate is exactly
  the replay of this list in every reachable state.

A reset is a gap in the samples or a change of the geometry. There are two sources: a view with a new
scale, and `Runtime.Latency.interrupt`, which a host calls when it skips waiting samples.
-/

namespace LeanGtk.Presented

variable {σ μ : Type} {lim : Limits}

/-- One event that the monitor of protected actions has to know. -/
inductive Notice (μ : Type) (lim : Limits) where
  /-- An accepted event of the pointer, or a loss of the input. `none` is outside the window. `press` is the
  button and the stamp of the device, if the event is a press that was really made. -/
  | moved (time : Instant) (at' : Option Point) (press : Option (UInt8 × Option UInt32))
  /-- A published view, with the change of the scale that it brought. -/
  | drawn (picture : Picture μ lim) (time : Instant) (ratio : Option Rat)
  /-- The view was withdrawn. -/
  | withdrawn (time : Instant)
  /-- The end of the window. -/
  | ended (time : Instant)
  /-- The host skipped samples. -/
  | restart

/-- What is known about one window lifetime from its notices. -/
structure Watch (μ : Type) (lim : Limits) where
  /-- The last published view. -/
  screen : Screen μ lim := .blank
  /-- The last place of the pointer in the geometry of that view. -/
  pointer : Option Point := none
  /-- Everything that the monitor must have been told, from the oldest on. -/
  seen : List (SecureAction.Observation μ lim) := []
  /-- The presses that were made on a published view, from the oldest on: the button, how many of
  `seen` came before the sample of the press, and the stamp that the device put on this press. -/
  presses : List (UInt8 × Nat × Option UInt32) := []
  /-- In this history a driver may mark a press as too long (`Grab.Press.spent`). Only `Runtime.Native.Watched` begins so. -/
  marked : Bool := false

/-- The button and the stamp of an event that is a press and was not made up by the validator. -/
def pressOf : Event → Option (UInt8 × Option UInt32)
  | ⟨.pointer p,false⟩ => match p.action with
    | .down b => some (b,p.gestureTimeMs)
    | _ => none
  | _ => none

/-- The notice of one accepted event, at this time. -/
def Notice.ofEvent (time : Instant) (e : Event) : Option (Notice μ lim) :=
  (Route.placed e).map (.moved time · (pressOf e))

/-- What a view shows to the monitor. -/
def View.context (v : View μ lim) (accept : Retained μ → Bool) : Grab.Context μ lim :=
  {root := v.root, session := v.session, accept}

/-- One sample of the last published view. Without one there is nothing to see. -/
def Watch.sample (accept : Retained μ → Bool) (time : Instant) (at' : Option Point)
    (a : Watch μ lim) : Watch μ lim :=
  {a with
    pointer := at'
    seen := a.seen ++ (a.screen.last?.map fun v => .sample ⟨v.context accept,time,at'⟩).toList}

/-- A press on the last published view, whose sample is the next one. -/
def Watch.press (b : Option (UInt8 × Option UInt32)) (a : Watch μ lim) : Watch μ lim :=
  {a with presses := a.presses ++ (a.screen.last?.bind fun _ => b.map fun x => (x.1,a.seen.length,x.2)).toList}

/-- The effect of one notice. -/
def Notice.next (accept : Retained μ → Bool) (a : Watch μ lim) : Notice μ lim → Watch μ lim
  | .moved time at' b => (a.press b).sample accept time at'
  | .drawn x time ratio =>
    let at' := ratio.elim a.pointer fun k => a.pointer.map (Route.rescaledPoint lim k)
    Watch.sample accept time at'
      {a with
        screen := Outcome.next (.drawn x) a.screen
        seen := a.seen ++ if ratio.isSome then [.reset] else []}
  | .withdrawn time => {a.sample accept time none with screen := Outcome.next .withdrawn a.screen}
  | .ended time => {a.sample accept time none with screen := Outcome.next .ended a.screen}
  | .restart => {a with seen := a.seen ++ [.reset]}

/-- The effect of the notices of one entry, in order. -/
def Watch.next (accept : Retained μ → Bool) (ns : List (Notice μ lim)) (a : Watch μ lim) :
    Watch μ lim := ns.foldl (Notice.next accept) a

/-- The notice of what one turn did to a presentation. -/
def Outcome.notices (time : Instant) (ratio : Option Rat) : Outcome μ lim → List (Notice μ lim)
  | .kept => []
  | .drawn x => [.drawn x time ratio]
  | .withdrawn => [.withdrawn time]
  | .ended => [.ended time]

/-- The notices of one input: the events that the validator accepts, with its repairs, at the clock of
the window. Keys, text, time and answers are none. -/
def inputNotices (lim : Limits) {ρ : Type} (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    List (Notice μ lim) :=
  (Runtime.History.inputEvents s i).filterMap (Notice.ofEvent s.host.clock.now)

/-- Notices without a view and an end leave the screen. -/
theorem Watch.next_moved (accept : Retained μ → Bool) (ns : List (Notice μ lim)) (a : Watch μ lim)
    (only : ∀ n ∈ ns, n = .restart ∨ ∃ t at' b, n = .moved t at' b) :
    (a.next accept ns).screen = a.screen := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih =>
    refine (ih _ fun x mem => only x (List.mem_cons_of_mem _ mem)).trans ?_
    rcases only n (List.mem_cons_self ..) with rfl | ⟨t,at',b,rfl⟩ <;> rfl

/-- The notices of an input are events of the pointer. -/
theorem inputNotices_moved {ρ : Type} (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    ∀ n ∈ inputNotices lim s i, n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
  intro n mem
  obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨at',_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact .inr ⟨_,at',_,rfl⟩

/-- The screen of a watch follows the outcome. -/
theorem Watch.next_outcome (accept : Retained μ → Bool) (time : Instant) (ratio : Option Rat)
    (c : Outcome μ lim) (a : Watch μ lim) :
    (a.next accept (c.notices time ratio)).screen = c.next a.screen := by
  cases c <;> rfl

/-- Appended notices. -/
theorem Watch.next_append (accept : Retained μ → Bool) (xs ys : List (Notice μ lim))
    (a : Watch μ lim) : a.next accept (xs ++ ys) = (a.next accept xs).next accept ys :=
  List.foldl_append ..

/-- The button `k` was pressed on `k.owner.id` at this time, and since then no published view had another
layer over any part of it or other texts in it. The press is one of `Watch.presses`, and `p` is what the target showed and
said in its view. Its own sample and all the later ones show the target uncovered. Every published view is one of these
samples. -/
def Watch.Pressed (a : Watch μ lim) (k : Grab.Token) (time : Instant) (p : Grab.Press μ) : Prop :=
  ∃ before press rest, a.seen = before ++ .sample press :: rest ∧ (k.button,before.length,p.stamp) ∈ a.presses ∧
    press.time = time ∧ SecureAction.Uncovered press.ctx.root k.owner.id ∧
    (∃ t ∈ HitTarget.frontToBack press.ctx.root, t.id = k.owner.id ∧ p = {Grab.Press.of t p.stamp with spent := p.spent}) ∧
    (p.spent = true → a.marked = true) ∧
    ∀ x, SecureAction.Observation.sample x ∈ rest → SecureAction.Stands x.ctx.root k.owner.id p

/-- What the router knows of a hold is what the notices say. Only a protected holder has an approved press.
It was pressed at the stored time, it is not covered on the screen and shows the texts of its press, and it has not been
held too long. -/
def Watch.Guards (host : Host.Config μ lim) (a : Watch μ lim)
    (r : Route.State μ lim SecureAction.State) : Prop :=
  ∀ k, Grab.token r.grab = some k →
    ((k.owner.id.secureDefault || host.routing.secure k.owner.id) = false → r.approved = none ∧ r.pressed = none) ∧
    ((k.owner.id.secureDefault || host.routing.secure k.owner.id) = true →
      r.approved = some k.owner ∧
      (0 < lim.secureHold → r.activation.now < r.approvedAt + lim.secureHold) ∧
      ∃ p, r.pressed = some p ∧ (∃ v, a.screen = .shown v ∧ SecureAction.Stands v.root k.owner.id p) ∧
        a.Pressed k r.approvedAt p)

/-- The router is where the notices say: the last view, the pointer, the gate that a replay of the
samples gives, the clock of its window, and the approved press of a protected holder. -/
def Watch.Holds (host : Host.Config μ lim) (a : Watch μ lim) (s : Runtime.State σ μ lim) : Prop :=
  a.screen.Holds s.host.route ∧ s.host.route.watch = (SecureAction.replay a.seen,a.pointer) ∧
    s.host.route.activation.now = s.host.clock.now ∧ s.cfg.host = host ∧ a.Guards host s.host.route

/-- The claim reads only which views the host protects. -/
theorem Watch.Guards.hosted {host other : Host.Config μ lim} {a : Watch μ lim}
    {r : Route.State μ lim SecureAction.State} (h : a.Guards host r)
    (same : other.routing.secure = host.routing.secure) : a.Guards other r := by
  unfold Watch.Guards at *
  rw [same]
  exact h

/-- One more sample of the view on the screen. -/
theorem Watch.Pressed.sample {a : Watch μ lim} {k : Grab.Token} {time : Instant} {p : Grab.Press μ}
    (h : a.Pressed k time p) {v : View μ lim} (shown : a.screen = .shown v) (over : SecureAction.Stands v.root k.owner.id p)
    (accept : Retained μ → Bool) (now : Instant) (at' : Option Point) :
    (a.sample accept now at').Pressed k time p := by
  obtain ⟨before,press,rest,seen,mem,made,first,said,may,all⟩ := h
  refine ⟨before,press,rest ++ [.sample ⟨v.context accept,now,at'⟩],?_,mem,made,first,said,may,fun x here => ?_⟩
  · simp [Watch.sample,shown,Screen.last?,seen]
  · rcases List.mem_append.mp here with old | new
    · exact all x old
    · cases List.mem_singleton.mp new
      exact over

/-- A reset is no sample. -/
theorem Watch.Pressed.reset {a : Watch μ lim} {k : Grab.Token} {time : Instant} {p : Grab.Press μ}
    (h : a.Pressed k time p) : ({a with seen := a.seen ++ [.reset]} : Watch μ lim).Pressed k time p := by
  obtain ⟨before,press,rest,seen,mem,made,first,said,may,all⟩ := h
  refine ⟨before,press,rest ++ [.reset],by simp [seen],mem,made,first,said,may,fun x here => ?_⟩
  rcases List.mem_append.mp here with old | new
  · exact all x old
  · cases List.mem_singleton.mp new

/-- A later press leaves it. -/
theorem Watch.Pressed.press {a : Watch μ lim} {k : Grab.Token} {time : Instant} {p : Grab.Press μ}
    (h : a.Pressed k time p) (b : Option (UInt8 × Option UInt32)) : (a.press b).Pressed k time p := by
  obtain ⟨before,press,rest,seen,mem,made,first,all⟩ := h
  exact ⟨before,press,rest,seen,List.mem_append_left _ mem,made,first,all⟩

/-- The notices leave what a driver may do. -/
theorem Watch.next_marked (accept : Retained μ → Bool) (ns : List (Notice μ lim)) (a : Watch μ lim) :
    (a.next accept ns).marked = a.marked := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih => exact (ih _).trans (by cases n <;> rfl)

/-- So a whole history keeps it. -/
theorem Watch.replay_marked {ε : Type} {Did : ε → List (Notice μ lim) → Prop} {accept : Retained μ → Bool} {start a : Watch μ lim}
    {entries : List ε} (h : Replay Did (Watch.next accept) start entries a) : a.marked = start.marked := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => exact (Watch.next_marked ..).trans ih

/-- Without a hold there is nothing to say. -/
theorem Watch.Guards.gone {host : Host.Config μ lim} {a : Watch μ lim}
    {r : Route.State μ lim SecureAction.State} (none : r.grab = none) : a.Guards host r := by
  intro k token
  rw [none] at token
  cases token

/-- The claim reads the hold, the approved press and the clock. -/
theorem Watch.Guards.same {host : Host.Config μ lim} {a : Watch μ lim}
    {r q : Route.State μ lim SecureAction.State} (h : a.Guards host r) (hold : q.hold = r.hold)
    (now : q.activation.now = r.activation.now) : a.Guards host q := by
  intro k token
  have grab : Grab.token q.grab = Grab.token r.grab := congrArg (·.1.1) hold
  have kept : q.pressed = r.pressed := congrArg (·.1.2) hold
  have approved : q.approved = r.approved := congrArg (·.2.1) hold
  have since : q.approvedAt = r.approvedAt := congrArg (·.2.2.1) hold
  rw [approved,since,now,kept]
  exact h k (grab.symm.trans token)

/-- A mark of a driver leaves the claim, if the history allows one. -/
theorem Watch.Guards.spend {host : Host.Config μ lim} {a : Watch μ lim} {r q : Route.State μ lim SecureAction.State}
    (h : a.Guards host r) (may : a.marked = true) {late : Bool} (grab : q.grab = Grab.spend late r.grab) (oath : q.oath = r.oath)
    (now : q.activation.now = r.activation.now) : a.Guards host q := by
  cases late with
  | false => exact h.same (Route.hold_same grab oath) now
  | true =>
  intro k token
  obtain ⟨approved,rest⟩ := Prod.mk.inj oath
  have since := (Prod.mk.inj rest).1
  have pressed : q.pressed = r.pressed.map ({· with spent := true}) := by
    unfold Route.State.pressed; rw [grab]; cases r.grab <;> rfl
  rw [approved,since,now,pressed]
  obtain ⟨free,guarded⟩ := h k (by rw [← token,grab]; cases r.grab <;> rfl)
  refine ⟨fun no => ⟨(free no).1,by rw [(free no).2]; rfl⟩,fun yes => ?_⟩
  obtain ⟨owner,soon,p,has,shown,before,press,rest,seen,mem,made,first,⟨t,there,own,said⟩,_,all⟩ := guarded yes
  exact ⟨owner,soon,{p with spent := true},by rw [has]; rfl,shown,before,press,rest,seen,mem,made,first,⟨t,there,own,by rw [said]; rfl⟩,fun _ => may,all⟩

/-- The claim reads only these parts of a state. -/
theorem Watch.Holds.same {τ : Type} {host : Host.Config μ lim} {a : Watch μ lim}
    {s : Runtime.State σ μ lim} {t : Runtime.State τ μ lim} (h : a.Holds host s)
    (shows : Route.Shows t.host.route s.host.route) (watch : t.host.route.watch = s.host.route.watch)
    (time : t.host.route.activation.now = t.host.clock.now) (cfg : t.cfg.host = s.cfg.host)
    (hold : t.host.route.hold = s.host.route.hold) (clock : t.host.clock.now = s.host.clock.now) :
    a.Holds host t :=
  ⟨h.1.keep shows,watch.trans h.2.1,time,cfg.trans h.2.2.2.1,
    h.2.2.2.2.same hold (time.trans (clock.trans h.2.2.1.symm))⟩

private theorem replay_snoc (xs ys : List (SecureAction.Observation μ lim)) :
    SecureAction.replay (xs ++ ys) = ys.foldl SecureAction.Observation.next (SecureAction.replay xs) :=
  List.foldl_append ..

/-- One call of the monitor is one sample. -/
private theorem seen_sample (host : Host.Config μ lim) (subs : List (Sub μ)) (a : Watch μ lim)
    (ctx : Option (Grab.Context μ lim)) (time : Instant) (old at' : Option Point)
    (same : ctx = a.screen.last?.map (·.context host.routing.accept)) :
    Route.seen (Host.routing host subs) ctx time (SecureAction.replay a.seen,old) at' =
      (SecureAction.replay (a.sample host.routing.accept time at').seen,at') := by
  subst same
  cases h : a.screen.last? with
  | none => simp [Route.seen,Watch.sample,h]
  | some v => simp [Route.seen,Watch.sample,h,replay_snoc,SecureAction.Observation.next,Host.routing]

private theorem holds_context (host : Host.Config μ lim) (subs : List (Sub μ)) {a : Screen μ lim}
    {r : Route.State μ lim SecureAction.State} (h : a.Holds r) :
    Route.context (Host.routing host subs) r = a.last?.map (·.context host.routing.accept) := by
  simp only [Route.context,h.1,h.2,Option.map_map]
  cases a <;> rfl

/-- One accepted event of the pointer, or any other one, from a hold that the notices describe. -/
private theorem Watch.Guards.event {host : Host.Config μ lim} (subs : List (Sub μ)) {a : Watch μ lim}
    {r : Route.State μ lim SecureAction.State} (h : a.Guards host r) (screen : a.screen.Holds r) (e : Event) :
    (a.next host.routing.accept ([e].filterMap (Notice.ofEvent r.activation.now))).Guards host
      (Route.after (Host.routing host subs) r [e]) := by
  intro k token
  obtain ⟨g,held,rfl⟩ := Option.map_eq_some_iff.mp token
  have now := (Route.after_watch (Host.routing host subs) r [e]).2.2.1
  rcases Route.deliver_hold (Host.routing host subs) r e g held with
    ⟨same,oath,kept⟩ | ⟨p,ctx,q,rfl,down,shown,hit,own,ok,oath,kept⟩
  · obtain ⟨free,guarded⟩ := h _ (same.trans token)
    have approved : (Route.after (Host.routing host subs) r [e]).approved = r.approved := congrArg Prod.fst oath
    have since : (Route.after (Host.routing host subs) r [e]).approvedAt = r.approvedAt := congrArg (·.2.1) oath
    rw [approved,since,now,kept]
    refine ⟨free,fun secure => ?_⟩
    obtain ⟨owner,soon,p,has,⟨v,shown,over⟩,pressed⟩ := guarded secure
    refine ⟨owner,soon,p,has,?_⟩
    cases eq : Notice.ofEvent (μ := μ) (lim := lim) r.activation.now e with
    | none => simp only [List.filterMap_cons,eq,List.filterMap_nil]; exact ⟨⟨v,shown,over⟩,pressed⟩
    | some n =>
      simp only [List.filterMap_cons,eq,List.filterMap_nil]
      obtain ⟨at',_,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨⟨v,shown,over⟩,(pressed.press _).sample (a := a.press (pressOf e)) shown over _ _ _⟩
  · have secure : (Host.routing host subs).secure q.target.id =
        (g.recipient.owner.id.secureDefault || host.routing.secure g.recipient.owner.id) := by
      rw [← own]; rfl
    have approved := congrArg Prod.fst oath
    have since : (Route.after (Host.routing host subs) r [⟨.pointer p,false⟩]).approvedAt = r.activation.now :=
      congrArg (·.2.1) oath
    change _ = (if (Host.routing host subs).secure q.target.id then _ else _) at approved kept
    rw [secure] at approved kept
    refine ⟨fun no => ⟨approved.trans (by simp [no]),kept.trans (by simp [no])⟩,fun yes => ?_⟩
    have owner := approved.trans (ite_eq_left yes)
    rw [own] at owner
    have view : ∃ v, a.screen = .shown v ∧ ctx = v.context host.routing.accept := by
      change Route.context (Host.routing host subs) r = some ctx at shown
      rw [holds_context host subs screen] at shown
      cases look : a.screen <;> rw [look] at shown <;> cases shown
      exact ⟨_,rfl,rfl⟩
    obtain ⟨v,look,rfl⟩ := view
    have over : SecureAction.Uncovered v.root g.recipient.owner.id := by
      rw [← own]
      exact SecureAction.permit_clear ((Route.allowed_press _ _ _ _ _ ok).2 (secure.trans yes))
    have there : ∃ t ∈ HitTarget.frontToBack v.root, t.id = g.recipient.owner.id ∧ Grab.Press.of q.target p.gestureTimeMs = .of t p.gestureTimeMs :=
      ⟨_,Grab.pick_mem _ _ _ hit,congrArg (·.id) own,rfl⟩
    have says : SecureAction.Says v.root g.recipient.owner.id (Grab.Press.of q.target p.gestureTimeMs).words :=
      ⟨_,Grab.pick_mem _ _ _ hit,congrArg (·.id) own,rfl⟩
    have notice : Notice.ofEvent (μ := μ) (lim := lim) r.activation.now ⟨.pointer p,false⟩ =
        some (.moved r.activation.now (some p.position) (some (g.button,p.gestureTimeMs))) := by
      simp [Notice.ofEvent,Route.placed,pressOf,RawEvent.resets,down]
    simp only [List.filterMap_cons,notice,List.filterMap_nil]
    refine ⟨owner,fun positive => by rw [now,since]; exact Nat.lt_add_of_pos_right positive,
      _,kept.trans (ite_eq_left yes),⟨v,look,over,says⟩,a.seen,⟨v.context host.routing.accept,r.activation.now,some p.position⟩,[],?_,?_,?_,over,there,
      nofun,nofun⟩
    · simp [Watch.next,Notice.next,Watch.press,Watch.sample,look,Screen.last?]
    · simp [Watch.next,Notice.next,Watch.press,Watch.sample,look,Screen.last?,Grab.Press.of]
    · exact since.symm

/-- Several accepted events that are routed at one time. -/
private theorem Watch.Guards.events {host : Host.Config μ lim} (subs : List (Sub μ)) {a : Watch μ lim}
    {r : Route.State μ lim SecureAction.State} (h : a.Guards host r) (screen : a.screen.Holds r)
    (es : List Event) :
    (a.next host.routing.accept (es.filterMap (Notice.ofEvent r.activation.now))).Guards host
      (Route.after (Host.routing host subs) r es) := by
  induction es generalizing a r with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨root,session,now,_⟩ := Route.after_watch (Host.routing host subs) r [e]
    have one := h.event subs screen e
    have still : (a.next host.routing.accept ([e].filterMap (Notice.ofEvent r.activation.now))).screen =
        a.screen := by
      cases eq : Notice.ofEvent (μ := μ) (lim := lim) r.activation.now e with
      | none => simp only [List.filterMap_cons,eq,List.filterMap_nil]; rfl
      | some n =>
        simp only [List.filterMap_cons,eq,List.filterMap_nil]
        obtain ⟨at',_,rfl⟩ := Option.map_eq_some_iff.mp eq
        rfl
    have rest := ih one (by rw [still]; exact screen.keep ⟨root,session⟩)
    rw [now,← Watch.next_append,← List.filterMap_append,← Route.after_cons] at rest
    exact rest

/-- A published view ends the hold, or the holder keeps it, is not covered there and shows the texts of its press. -/
private theorem Watch.Guards.drawn {host : Host.Config μ lim} {a : Watch μ lim}
    {r q : Route.State μ lim SecureAction.State} (h : a.Guards host r) (x : Picture μ lim)
    (time : Instant) (ratio : Option Rat) (now : q.activation.now = r.activation.now)
    (kept : q.grab = none ∨ q.hold = r.hold ∧ ∀ k, Grab.token r.grab = some k →
      (k.owner.id.secureDefault || host.routing.secure k.owner.id) = true →
        ∀ p, r.pressed = some p → SecureAction.Stands x.root k.owner.id p) :
    (Notice.next host.routing.accept a (.drawn x time ratio)).Guards host q := by
  rcases kept with gone | ⟨same,over⟩
  · exact .gone gone
  intro k token
  have token : Grab.token r.grab = some k := (congrArg (·.1.1) same).symm.trans token
  obtain ⟨free,guarded⟩ := h k token
  rw [show q.approved = r.approved from congrArg (·.2.1) same,
    show q.approvedAt = r.approvedAt from congrArg (·.2.2.1) same,now,
    show q.pressed = r.pressed from congrArg (·.1.2) same]
  refine ⟨free,fun secure => ?_⟩
  obtain ⟨owner,soon,p,has,_,pressed⟩ := guarded secure
  refine ⟨owner,soon,p,has,⟨_,rfl,over k token secure p has⟩,?_⟩
  refine Watch.Pressed.sample ?_ (v := _) rfl (over k token secure p has) _ _ _
  cases ratio with
  | none =>
    obtain ⟨before,press,rest,seen,more⟩ := pressed
    exact ⟨before,press,rest,(List.append_nil _).trans seen,more⟩
  | some _ => exact pressed.reset

private theorem heard_moves (host : Host.Config μ lim) (subs : List (Sub μ)) (time : Instant)
    (ctx : Option (Grab.Context μ lim)) (es : List Event) (a : Watch μ lim)
    (same : ctx = a.screen.last?.map (·.context host.routing.accept)) :
    let b := a.next host.routing.accept
      (es.filterMap (Notice.ofEvent time))
    es.foldl (Route.heard (Host.routing host subs) ctx time) (SecureAction.replay a.seen,a.pointer) =
      (SecureAction.replay b.seen,b.pointer) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons]
    cases eq : Route.placed e with
    | none =>
      simp only [Route.heard,eq,Option.elim_none,List.filterMap_cons,Notice.ofEvent,Option.map_none]
      exact ih a same
    | some at' =>
      simp only [Route.heard,eq,Option.elim_some,List.filterMap_cons,Notice.ofEvent,Option.map_some]
      rw [seen_sample host subs a ctx time _ at' same]
      exact ih ((a.press (pressOf e)).sample host.routing.accept time at') same

/-- A clock that is already there does not move. -/
theorem tick_now (r : Activation.State) (t : Instant) (h : r.now = t) :
    (r.tick lim t).now = t := by
  show max r.now t = t
  rw [h]; exact Nat.max_self t

/-- The publisher, from a state that the notices describe. -/
theorem Watch.Holds.published {host : Host.Config μ lim} {a : Watch μ lim}
    {s post : Runtime.State σ μ lim} (h : a.Holds host s) {pub ended withdrawn : Bool}
    (did : Runtime.Watched pub (ended || withdrawn) s post) (c : Outcome μ lim)
    (shows : (c.next a.screen).Holds post.host.route)
    (time : post.host.route.activation.now = post.host.clock.now)
    (still : post.host.clock.now = s.host.clock.now)
    (drawn : pub = true → ∃ x, c = .drawn x)
    (over : pub = false → c = .quiet ended withdrawn) :
    (a.next host.routing.accept (c.notices s.host.clock.now s.rescaling)).Holds host post := by
  obtain ⟨screen,watch,clock,cfg,guards⟩ := h
  obtain ⟨same,did⟩ := did
  have now := time.trans (still.trans clock.symm)
  refine ⟨by rw [Watch.next_outcome]; exact shows,?_,time,same.trans cfg,?_⟩
  rotate_left
  · subst cfg
    dsimp only at did
    cases pub with
    | true =>
      obtain ⟨x,rfl⟩ := drawn rfl
      simp only [↓reduceIte] at did
      obtain ⟨root,installed,_,kept⟩ := did
      have here := shows.1
      rw [installed] at here
      cases Option.some.inj here
      exact guards.drawn x _ _ now kept
    | false =>
      rw [over rfl]
      cases ended <;> cases withdrawn <;>
        simp only [Bool.or_true,Bool.or_false,Bool.false_eq_true,↓reduceIte] at did
      · exact guards.same did.2 now
      all_goals exact .gone did.2
  subst cfg
  have gate : s.host.route.gate = SecureAction.replay a.seen := congrArg Prod.fst watch
  have pointer : s.host.route.pointer = a.pointer := congrArg Prod.snd watch
  dsimp only at did
  cases pub with
  | true =>
    obtain ⟨x,rfl⟩ := drawn rfl
    simp only [↓reduceIte] at did
    obtain ⟨root,installed,did,_⟩ := did
    rw [did,tick_now _ _ clock,pointer]
    have here := shows.1
    rw [installed] at here
    cases Option.some.inj here
    have lifetimes : post.host.route.session = _ := shows.2
    have gate : (if s.rescaling.isSome then ({} : SecureAction.State) else s.host.route.gate) =
        SecureAction.replay (a.seen ++ if s.rescaling.isSome then [.reset] else []) := by
      rw [replay_snoc,gate]
      cases s.rescaling <;> rfl
    rw [gate]
    exact seen_sample s.cfg.host []
      {a with
        screen := Outcome.next (.drawn x) a.screen
        seen := a.seen ++ if s.rescaling.isSome then [.reset] else []} _ _ _ _
      (by rw [lifetimes]; rfl)
  | false =>
    rw [over rfl]
    cases ended <;> cases withdrawn <;>
      simp only [Bool.or_true,Bool.or_false,Bool.false_eq_true,↓reduceIte] at did
    · rw [did.1,watch]
      rfl
    all_goals
      rw [did.1,clock,watch]
      exact seen_sample s.cfg.host [] a _ _ _ none (holds_context _ _ screen)

/-- What a state holds before its events are routed, at the clock of the window. -/
private theorem Watch.Guards.routed {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (h : a.Guards s.cfg.host s.host.route) (screen : a.screen.Holds s.host.route)
    (clock : s.host.route.activation.now = s.host.clock.now) (es : List Event)
    {q : Route.State μ lim SecureAction.State}
    (hold : q.hold = (Route.after (Host.routing s.cfg.host s.subscriptions) {s.dispatchHost.route with
      activation := s.dispatchHost.route.activation.tick lim s.host.clock.now} es).hold)
    (now : q.activation.now = s.host.clock.now) :
    (a.next s.cfg.host.routing.accept (es.filterMap (Notice.ofEvent s.host.clock.now))).Guards s.cfg.host q := by
  have ticked : (s.dispatchHost.route.activation.tick lim s.host.clock.now).now = s.host.clock.now :=
    tick_now _ _ clock
  have start : a.Guards s.cfg.host {s.dispatchHost.route with
      activation := s.dispatchHost.route.activation.tick lim s.host.clock.now} :=
    h.same rfl (ticked.trans clock.symm)
  have all := start.events s.subscriptions (screen.keep ⟨rfl,rfl⟩) es
  dsimp only at all
  rw [ticked] at all
  exact all.same hold (now.trans
    ((Route.after_watch _ _ es).2.2.1.trans ticked).symm)

/-- Time ends a hold of a protected view that is too long. -/
private theorem Watch.Guards.time {ε ρ : Type} {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (h : a.Guards s.cfg.host s.host.route) (p : Program σ μ ε ρ) (t : Instant) :
    a.Guards s.cfg.host (Runtime.receiveInput p s (.clock t)).state.route := by
  rw [show (Runtime.receiveInput p s (.clock t)).state.route = _ from Host.clock_route _ _ _ _ t]
  have now : (Route.clock (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      (s.host.clock.tick t).now).state.activation.now = max s.host.route.activation.now
        (s.host.clock.tick t).now := congrArg (·.now) (Route.clock_activation ..)
  rcases Route.clock_kept (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
    (s.host.clock.tick t).now with gone | ⟨same,soon⟩
  · exact .gone gone
  · intro k token
    have token : Grab.token s.host.route.grab = some k := (congrArg (·.1.1) same).symm.trans token
    obtain ⟨free,guarded⟩ := h k token
    have approved := congrArg (·.2.1) same
    have since := congrArg (·.2.2.1) same
    simp only [Route.State.hold,Route.State.oath] at approved since
    have here : (Route.clock (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
        (s.host.clock.tick t).now).state.approved = s.host.route.approved := approved
    have there : (Route.clock (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
        (s.host.clock.tick t).now).state.approvedAt = s.host.route.approvedAt := since
    have kept : (Route.clock (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
        (s.host.clock.tick t).now).state.pressed = s.host.route.pressed := congrArg (·.1.2) same
    refine ⟨fun no => ⟨here.trans (free no).1,kept.trans (free no).2⟩,fun yes => ?_⟩
    obtain ⟨owner,_,p,has,shown,pressed⟩ := guarded yes
    refine ⟨here.trans owner,fun _ => ?_,p,kept.trans has,shown,there ▸ pressed⟩
    have limit := soon (by rw [show s.dispatchHost.route.approved = _ from owner]; rfl)
      (by
        obtain ⟨g,held,_⟩ := Option.map_eq_some_iff.mp token
        rw [show s.dispatchHost.route.grab = _ from held]; rfl)
    change (Route.clock (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      (s.host.clock.tick t).now).state.activation.now < (Route.clock (Host.routing s.cfg.host s.subscriptions)
      s.dispatchHost.route (s.host.clock.tick t).now).state.approvedAt + lim.secureHold
    rw [now,there]
    exact limit

/-- One input, from a state that the notices describe. -/
theorem Watch.Holds.input {ε ρ : Type} {host : Host.Config μ lim} {a : Watch μ lim}
    {s : Runtime.State σ μ lim} (h : a.Holds host s) (p : Program σ μ ε ρ) (i : HostInput μ ρ)
    {τ : Type} {t : Runtime.State τ μ lim} (route : t.host.route = (Runtime.receiveInput p s i).state.route)
    (time : t.host.clock = (Runtime.receiveInput p s i).state.clock)
    (cfg : t.cfg.host = s.cfg.host) :
    (a.next host.routing.accept (inputNotices lim s i)).Holds host t := by
  obtain ⟨screen,watch,clock,same,guards⟩ := h
  have shows := Runtime.receiveInput_shows p s i
  refine ⟨?_,?_,?_,cfg.trans same,?_⟩
  · rw [Watch.next_moved _ _ _ (inputNotices_moved s i),route]
    exact screen.keep shows.1
  · rw [route]
    by_cases native : ∃ raw, i = .native raw
    · obtain ⟨raw,rfl⟩ := native
      subst same
      have now : (s.dispatchHost.route.activation.tick lim s.dispatchHost.clock.now).now =
          s.host.clock.now := tick_now _ _ clock
      have it := Host.native_watch s.cfg.host s.subscriptions s.dispatchHost raw
      rw [now,show s.dispatchHost.route.watch = s.host.route.watch from rfl,watch] at it
      refine it.trans ?_
      exact heard_moves s.cfg.host s.subscriptions s.host.clock.now _ _ a
        (holds_context _ _ (screen.keep (Route.State.arm_shows _ _).1))
    · have other : ∀ raw, i ≠ .native raw := fun raw eq => native ⟨raw,eq⟩
      have none : inputNotices lim s i = [] := by
        cases i with
        | native raw => exact (other raw rfl).elim
        | _ => rfl
      rw [none]
      refine Eq.trans (Prod.ext (x := (Runtime.receiveInput p s i).state.route.watch)
        (y := s.host.route.watch) (shows.2 other) ?_) watch
      refine Host.input_pointer _ s.model s.cfg.host s.dispatchHost (s.heed i) ?_
      intro raw eq
      cases i with
      | native raw => exact other raw rfl
      | scale value =>
        unfold Runtime.State.heed at eq
        dsimp only at eq
        repeat' split at eq
        all_goals contradiction
      | _ => cases eq
  · rw [route,time]
    have now := Runtime.receiveInput_now p s i
    rw [Runtime.History.receive_actions p s i,now]
    cases i with
    | native raw =>
      have fixed (es : List Event) (r : Activation.State) :
          ((es.map Activation.Trace.Action.input).foldl (Activation.Trace.advance lim) r).now = r.now := by
        induction es generalizing r with
        | nil => rfl
        | cons e es ih =>
          rw [List.map_cons,List.foldl_cons,ih,Activation.Trace.advance,Activation.State.observe]
          split <;> rfl
      simp only [Runtime.History.inputActions,List.foldl_cons,fixed]
      exact tick_now _ _ clock
    | clock t =>
      show max s.host.route.activation.now (max s.host.clock.now t) = max s.host.clock.now t
      rw [clock]
      exact Nat.max_eq_right (Nat.le_max_left ..)
    | _ => exact clock
  · rw [route]
    subst same
    by_cases native : ∃ raw, i = .native raw
    · obtain ⟨raw,rfl⟩ := native
      exact guards.routed screen clock _ (Route.batch_hold _ s.dispatchHost.route _ [raw])
        ((Route.batch_now _ s.dispatchHost.route _ [raw]).trans (tick_now _ _ clock))
    by_cases ticks : ∃ t, i = .clock t
    · obtain ⟨t,rfl⟩ := ticks
      exact guards.time p t
    have quiet : (∀ raw, s.heed i ≠ .native raw) ∧ ∀ t, s.heed i ≠ .clock t := by
      constructor <;>
      · intro x eq
        cases i with
        | native raw => exact native ⟨raw,rfl⟩
        | clock t => exact ticks ⟨t,rfl⟩
        | scale value =>
          simp only [Runtime.State.heed] at eq
          repeat' split at eq
          all_goals cases eq
        | _ => cases eq
    have none : inputNotices lim s i = [] := by
      cases i with
      | native raw => exact (native ⟨raw,rfl⟩).elim
      | _ => rfl
    rw [none]
    refine guards.same (Host.input_hold _ s.model s.cfg.host s.dispatchHost (s.heed i) quiet.1 quiet.2) ?_
    have now := Runtime.receiveInput_now p s i
    rw [Runtime.History.receive_actions p s i]
    cases i with
    | native raw => exact (native ⟨raw,rfl⟩).elim
    | clock t => exact (ticks ⟨t,rfl⟩).elim
    | _ => rfl

/-- The notices of several native events in one batch. -/
def batchNotices (s : Runtime.State σ μ lim) (raw : List RawEvent) : List (Notice μ lim) :=
  (Validator.run lim s.host.route.stream raw).events.filterMap (Notice.ofEvent s.host.clock.now)

/-- What the monitor has seen after some of the accepted events that are routed at one time. -/
theorem Watch.Holds.heard {host : Host.Config μ lim} {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (h : a.Holds host s) (es : List Event) :
    let cfg := Host.routing s.cfg.host s.subscriptions
    let b := a.next s.cfg.host.routing.accept
      (es.filterMap (Notice.ofEvent s.host.clock.now))
    es.foldl (Route.heard cfg (Route.context cfg s.dispatchHost.route)
      (s.dispatchHost.route.activation.tick lim s.host.clock.now).now) s.dispatchHost.route.watch =
        (SecureAction.replay b.seen,b.pointer) := by
  obtain ⟨screen,known,clock,rfl,_⟩ := h
  rw [show (s.dispatchHost.route.activation.tick lim s.host.clock.now).now = s.host.clock.now from
    tick_now _ _ clock,show s.dispatchHost.route.watch = s.host.route.watch from rfl,known]
  exact heard_moves s.cfg.host s.subscriptions s.host.clock.now _ _ a
    (holds_context _ _ (screen.keep (Route.State.arm_shows _ _).1))

/-- Several accepted events that are routed at one time, however they came about: a batch, or the repairs
after the loss of a pointing device. The router has to say that its monitor heard exactly these. -/
theorem Watch.Holds.moves {host : Host.Config μ lim} {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (h : a.Holds host s) (es : List Event) {τ : Type} {t : Runtime.State τ μ lim}
    (shows : Route.Shows t.host.route s.host.route)
    (watch : let cfg := Host.routing s.cfg.host s.subscriptions
      t.host.route.watch = es.foldl (Route.heard cfg (Route.context cfg s.dispatchHost.route)
        (s.dispatchHost.route.activation.tick lim s.host.clock.now).now) s.dispatchHost.route.watch)
    (time : t.host.route.activation.now = t.host.clock.now) (cfg : t.cfg.host = s.cfg.host)
    (hold : t.host.route.hold = (Route.after (Host.routing s.cfg.host s.subscriptions)
      {s.dispatchHost.route with
        activation := s.dispatchHost.route.activation.tick lim s.host.clock.now} es).hold)
    (still : t.host.clock.now = s.host.clock.now) :
    (a.next host.routing.accept (es.filterMap
      (Notice.ofEvent s.host.clock.now))).Holds host t := by
  obtain ⟨screen,known,clock,same,guards⟩ := h
  subst same
  have only : ∀ n ∈ es.filterMap
      (Notice.ofEvent (μ := μ) (lim := lim) s.host.clock.now),
      n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
    intro n mem
    obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨at',_,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .inr ⟨_,at',_,rfl⟩
  refine ⟨by rw [Watch.next_moved _ _ _ only]; exact screen.keep shows,?_,time,cfg,
    guards.routed screen clock es hold (time.trans still)⟩
  rw [watch,show (s.dispatchHost.route.activation.tick lim s.host.clock.now).now = s.host.clock.now from
    tick_now _ _ clock,show s.dispatchHost.route.watch = s.host.route.watch from rfl,known]
  exact heard_moves s.cfg.host s.subscriptions s.host.clock.now _ _ a
    (holds_context _ _ (screen.keep (Route.State.arm_shows _ _).1))

/-- Where a list of notices leaves the pointer is where the host tracks it. -/
private theorem next_pointer (accept : Retained μ → Bool) (time : Instant) (es : List Event)
    (a : Watch μ lim) :
    (a.next accept (es.filterMap (Notice.ofEvent time))).pointer =
      es.foldl Coalesce.track a.pointer := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    have same : Coalesce.track a.pointer e = (Route.placed e).getD a.pointer := by
      obtain ⟨e,_⟩ := e
      unfold Coalesce.track Route.placed
      split
      · rfl
      · cases e <;> rfl
    rw [List.foldl_cons,same]
    cases eq : Route.placed e with
    | none => simp only [List.filterMap_cons,Notice.ofEvent,eq,Option.map_none]; exact ih a
    | some at' =>
      simp only [List.filterMap_cons,Notice.ofEvent,eq,Option.map_some]
      exact ih ((a.press (pressOf e)).sample accept time at')

private theorem next_restart (accept : Retained μ → Bool) (ns : List (Notice μ lim)) (a : Watch μ lim) :
    SecureAction.replay (a.next accept (ns ++ [.restart])).seen = {} ∧
      (a.next accept (ns ++ [.restart])).pointer = (a.next accept ns).pointer ∧
      (a.next accept (ns ++ [.restart])).screen = (a.next accept ns).screen := by
  rw [Watch.next_append]
  exact ⟨replay_snoc _ [.reset],rfl,rfl⟩

/-- A batch either tells the monitor every sample, exactly as one input after the other, or it starts
the monitor again after them. The second needs a tree without a protected target. -/
theorem Watch.Holds.dispatch {host : Host.Config μ lim} {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (h : a.Holds host s) (delivery : Coalesce.Mode) (raw : List RawEvent)
    {τ : Type} {t : Runtime.State τ μ lim}
    (route : t.host.route = (Runtime.Input.dispatch delivery s raw).state.route)
    (time : t.host.clock = s.host.clock) (cfg : t.cfg.host = s.cfg.host) :
    ∃ skipped : Bool, (skipped = true → Runtime.Input.eligible delivery s = true) ∧
      (a.next host.routing.accept (batchNotices s raw ++ if skipped then [.restart] else [])).Holds
        host t := by
  obtain ⟨screen,watch,clock,same,guards⟩ := h
  subst same
  have only : ∀ n ∈ batchNotices s raw, n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
    intro n mem
    obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨at',_,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .inr ⟨_,at',_,rfl⟩
  have shows : a.screen.Holds t.host.route := by
    rw [route]; exact screen.keep (Runtime.Input.dispatch_shows delivery s raw)
  have now : t.host.route.activation.now = t.host.clock.now := by
    rw [route,time,Runtime.Input.dispatch_now]
    exact tick_now _ _ clock
  have full : (Runtime.Input.reference s raw).state.route.watch =
      (SecureAction.replay (a.next s.cfg.host.routing.accept (batchNotices s raw)).seen,
        (a.next s.cfg.host.routing.accept (batchNotices s raw)).pointer) := by
    refine (Route.batch_watch (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      s.host.clock.now raw).trans ?_
    rw [show (s.dispatchHost.route.activation.tick lim s.host.clock.now).now = s.host.clock.now from
      tick_now _ _ clock,show s.dispatchHost.route.watch = s.host.route.watch from rfl,watch]
    exact heard_moves s.cfg.host s.subscriptions s.host.clock.now _ _ a
      (holds_context _ _ (screen.keep (Route.State.arm_shows _ _).1))
  rcases Runtime.Input.dispatch_reduced delivery s raw with exact' | ⟨allowed,gate,pointer,free⟩
  · refine ⟨false,fun h => Bool.noConfusion h,?_⟩
    simp only [Bool.false_eq_true,↓reduceIte,List.append_nil]
    exact ⟨by rw [Watch.next_moved _ _ _ only]; exact shows,by rw [route,exact',full],now,cfg,
      guards.routed screen clock _ (by rw [route,exact']; exact Route.batch_hold _ s.dispatchHost.route _ raw)
        (now.trans (congrArg (·.now) time))⟩
  · refine ⟨true,fun _ => allowed,?_⟩
    obtain ⟨gone,place,still⟩ := next_restart s.cfg.host.routing.accept (batchNotices s raw) a
    simp only [↓reduceIte]
    refine ⟨by rw [still,Watch.next_moved _ _ _ only]; exact shows,?_,now,cfg,fun k token => ?_⟩
    rotate_left
    · rw [route] at token ⊢
      obtain ⟨open',none⟩ := free k token
      exact ⟨fun _ => none,fun secure => Bool.noConfusion (open'.symm.trans secure)⟩
    rw [gone,place,batchNotices,next_pointer,route]
    exact Prod.ext gate (pointer.trans (by rw [show s.host.route.pointer = a.pointer from
      congrArg Prod.snd watch]))

/-- A new start of the monitor leaves what is known of the hold. -/
theorem Watch.Guards.restart {host : Host.Config μ lim} {a : Watch μ lim}
    {r : Route.State μ lim SecureAction.State} (h : a.Guards host r) (accept : Retained μ → Bool) :
    (a.next accept [.restart]).Guards host r := fun k token =>
  have ⟨free,guarded⟩ := h k token
  ⟨free,fun secure => have ⟨owner,soon,p,has,shown,pressed⟩ := guarded secure
    ⟨owner,soon,p,has,shown,pressed.reset⟩⟩

/-- A release of a protected view among several events that are routed at one time. After the notices of the
events before it, the view is not covered on the screen, and its press was made less than
`Limits.secureHold` ago, without a cover and without another text since. The release has what the press kept. -/
theorem Watch.Holds.release {host : Host.Config μ lim} {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (h : a.Holds host s) (es : List Event) {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent}
    {tap : Bool} (mem : d ∈ Route.dealt (Host.routing s.cfg.host s.subscriptions) {s.dispatchHost.route with
      activation := s.dispatchHost.route.activation.tick lim s.host.clock.now} es)
    (up : d.signal = .up b q tap)
    (secure : (d.recipient.owner.id.secureDefault || host.routing.secure d.recipient.owner.id) = true) :
    ∃ pre post, es = pre ++ ⟨.pointer q,false⟩ :: post ∧ q.action = .up b ∧
      let told := a.next host.routing.accept (pre.filterMap (Notice.ofEvent s.host.clock.now))
      ∃ g, d.recipient.press = some g ∧ Grab.tooLong lim g.stamp q.gestureTimeMs = false ∧
      (∃ v, told.screen = .shown v ∧ SecureAction.Stands v.root d.recipient.owner.id g) ∧
      ∃ time, told.Pressed ⟨d.recipient.owner,b⟩ time g ∧
        (0 < lim.secureHold → s.host.clock.now < time + lim.secureHold) := by
  obtain ⟨screen,_,clock,rfl,guards⟩ := h
  obtain ⟨pre,post,split,action,held,same,near⟩ := Route.dealt_up _ _ es d b q tap mem up
  have now : (Route.after (Host.routing s.cfg.host s.subscriptions) {s.dispatchHost.route with
      activation := s.dispatchHost.route.activation.tick lim s.host.clock.now} pre).activation.now =
        s.host.clock.now := (Route.after_watch _ _ pre).2.2.1.trans (tick_now _ _ clock)
  obtain ⟨_,soon,g,has,shown,pressed⟩ := (guards.routed screen clock pre rfl now _ held).2 secure
  rw [now] at soon
  exact ⟨pre,post,split,action,g,same.trans has,(by simpa [Grab.Recipient.overheld,same.trans has] using near : _ ∧ _).2,shown,_,pressed,soon⟩

/-- The same for one input. -/
theorem Watch.Holds.released {ρ : Type} {host : Host.Config μ lim} {a : Watch μ lim}
    {s : Runtime.State σ μ lim} (h : a.Holds host s) {i : HostInput μ ρ} {d : Grab.Delivery μ lim}
    {b : UInt8} {q : PointerEvent} {tap : Bool} (mem : d ∈ Runtime.inputSent s i)
    (up : d.signal = .up b q tap)
    (secure : (d.recipient.owner.id.secureDefault || host.routing.secure d.recipient.owner.id) = true) :
    ∃ release, i = .native (.pointer release) ∧ release.action = .up b ∧
      RawEvent.clamp lim (.pointer release) = .pointer q ∧
      ∃ g, d.recipient.press = some g ∧ Grab.tooLong lim g.stamp q.gestureTimeMs = false ∧
      (∃ v, a.screen = .shown v ∧ SecureAction.Stands v.root d.recipient.owner.id g) ∧
      ∃ time, a.Pressed ⟨d.recipient.owner,b⟩ time g ∧
        (0 < lim.secureHold → s.host.clock.now < time + lim.secureHold) := by
  cases i with
  | native raw =>
    obtain ⟨pre,post,events,action,rest⟩ := h.release _ mem up secure
    obtain ⟨rfl,p,rfl,same,clamped⟩ := Route.native_alone _ raw pre post q events
    exact ⟨p,rfl,same.trans action,clamped,rest⟩
  | clock t =>
    obtain ⟨_,_,rfl⟩ := Route.clockSent_cancel _ _ _ d mem
    cases up
  | _ => cases mem

/-- What a host does when it skips waiting samples is a reset, and nothing else. -/
theorem Watch.Holds.interrupt {host : Host.Config μ lim} {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (h : a.Holds host s) :
    (a.next host.routing.accept [.restart]).Holds host (Runtime.Latency.interrupt s) := by
  obtain ⟨screen,watch,clock,cfg,guards⟩ := h
  have pointer := congrArg Prod.snd watch
  exact ⟨screen,Prod.ext (replay_snoc _ [.reset]).symm pointer,clock,cfg,
    (guards.same (q := (Runtime.Latency.interrupt s).host.route) rfl rfl).restart _⟩

/-- A state without a tree, a pointer, a hold and a sample. -/
theorem Watch.Holds.blank {host : Host.Config μ lim} {a : Watch μ lim} {s : Runtime.State σ μ lim}
    (screen : a.screen = .blank) (pointer : a.pointer = none) (seen : SecureAction.replay a.seen = {})
    (root : s.host.route.root = none) (session : s.host.route.session = Lifecycle.empty)
    (gate : s.host.route.gate = {}) (at' : s.host.route.pointer = none) (grab : s.host.route.grab = none)
    (time : s.host.route.activation.now = s.host.clock.now) (cfg : s.cfg.host = host) :
    a.Holds host s :=
  ⟨by rw [screen]; exact ⟨root,session⟩,
    by rw [seen,pointer]; exact Prod.ext gate at',time,cfg,.gone grab⟩

/-- Every sample of a list shows a view that some prefix of the entries had published last. -/
def Watch.Traced {ε : Type} (Last : List ε → Screen μ lim → Prop) (accept : Retained μ → Bool)
    (entries : List ε) (a : Watch μ lim) : Prop :=
  ∀ x, SecureAction.Observation.sample x ∈ a.seen →
    ∃ before v, before <+: entries ∧ Last before (.shown v) ∧ x.ctx = v.context accept

private theorem traced_sample {ε : Type} {Last : List ε → Screen μ lim → Prop}
    {accept : Retained μ → Bool} {entries before : List ε} {a : Watch μ lim}
    (h : a.Traced Last accept entries) (part : before <+: entries) (last : Last before a.screen)
    (time : Instant) (at' : Option Point) :
    (a.sample accept time at').Traced Last accept entries := by
  intro x mem
  rcases List.mem_append.mp mem with old | new
  · exact h x old
  · cases shown : a.screen with
    | blank | withdrawn _ | ended _ => rw [shown] at new; simp [Screen.last?] at new
    | shown v =>
      rw [shown] at new last
      simp only [Screen.last?,Option.map_some,Option.toList_some,List.mem_singleton] at new
      cases new
      exact ⟨before,v,part,last,rfl⟩

/-- Accepted events and new starts show the view that was there before them. -/
theorem Watch.Traced.moves {ε : Type} {Last : List ε → Screen μ lim → Prop}
    {accept : Retained μ → Bool} {entries before : List ε} (ns : List (Notice μ lim))
    (only : ∀ n ∈ ns, n = .restart ∨ ∃ t at' b, n = .moved t at' b) {a : Watch μ lim}
    (h : a.Traced Last accept entries) (part : before <+: entries) (last : Last before a.screen) :
    (a.next accept ns).Traced Last accept entries := by
  induction ns generalizing a with
  | nil => exact h
  | cons n ns ih =>
    have rest := fun x mem => only x (List.mem_cons_of_mem _ mem)
    rcases only n (List.mem_cons_self ..) with rfl | ⟨t,at',b,rfl⟩
    · refine ih rest (a := Notice.next accept a .restart) ?_ last
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact h x old
      · simp at new
    · exact ih rest (traced_sample (a := a.press b) h part last t at') last

private theorem traced_outcome {ε : Type} {Last : List ε → Screen μ lim → Prop}
    {accept : Retained μ → Bool} {entries before : List ε} {a : Watch μ lim}
    (h : a.Traced Last accept entries) (part : before <+: entries) (last : Last before a.screen)
    (c : Outcome μ lim) (next : Last entries (c.next a.screen)) (time : Instant) (ratio : Option Rat) :
    (a.next accept (c.notices time ratio)).Traced Last accept entries := by
  cases c with
  | kept => exact h
  | drawn x =>
    refine traced_sample (before := entries) ?_ (List.prefix_refl _) next _ _
    intro y mem
    rcases List.mem_append.mp mem with old | new
    · exact h y old
    · split at new <;> simp at new
  | withdrawn | ended => exact traced_sample h part last time none

/-- One more entry: first its input against the old view, then what the turn did. -/
theorem Watch.Traced.snoc {ε : Type} {Last : List ε → Screen μ lim → Prop}
    {accept : Retained μ → Bool} {entries : List ε} {e : ε} {a : Watch μ lim}
    (h : a.Traced Last accept entries) (last : Last entries a.screen) (ns : List (Notice μ lim))
    (only : ∀ n ∈ ns, n = .restart ∨ ∃ t at' b, n = .moved t at' b) (c : Outcome μ lim)
    (next : Last (entries ++ [e]) (c.next a.screen)) (time : Instant) (ratio : Option Rat) :
    (a.next accept (ns ++ c.notices time ratio)).Traced Last accept (entries ++ [e]) := by
  have still := Watch.next_moved accept ns a only
  have part : entries <+: entries ++ [e] := List.prefix_append ..
  rw [Watch.next_append]
  refine traced_outcome (Watch.Traced.moves ns only (fun x mem => ?_) part last) part
    (by rw [still]; exact last) c (by rw [still]; exact next) time ratio
  obtain ⟨before,v,pre,shown⟩ := h x mem
  exact ⟨before,v,pre.trans part,shown⟩

end LeanGtk.Presented

namespace LeanGtk.Runtime.History
open Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The notices of one entry of a single window: those of its input, then what the turn did to the
view. The time and the scale are those of the state that the publisher got. -/
def Noted (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim) (ns : List (Notice μ lim)) :
    Prop :=
  ∃ c, Did mode p e c ∧ ns = inputNotices lim e.prior e.input ++
    c.notices (published mode p e).host.clock.now (published mode p e).rescaling

/-- What the monitor of one window must have been told after these entries. -/
abbrev Watched (mode : Mode μ) (p : Program σ μ ε ρ) (accept : Retained μ → Bool) :
    List (Entry σ μ ε ρ lim) → Watch μ lim → Prop :=
  Replay (Noted mode p) (Watch.next accept) {}

/-- An entry has one list of notices. -/
theorem Noted.unique {mode : Mode μ} {p : Program σ μ ε ρ} {e : Entry σ μ ε ρ lim}
    {xs ys : List (Notice μ lim)} (h : Noted mode p e xs) (k : Noted mode p e ys) : xs = ys := by
  obtain ⟨c,did,rfl⟩ := h
  obtain ⟨d,did',rfl⟩ := k
  rw [Delivered.unique did did']

/-- The replay has one result. -/
theorem Watched.unique {mode : Mode μ} {p : Program σ μ ε ρ} {accept : Retained μ → Bool}
    {entries : List (Entry σ μ ε ρ lim)} {a b : Watch μ lim} (x : Watched mode p accept entries a)
    (y : Watched mode p accept entries b) : a = b :=
  Replay.unique (Did := Noted mode p) (fun _ _ _ => Noted.unique) x y

/-- Its screen is the last published view, and each sample shows a view that was the last one once. -/
theorem Watched.last {mode : Mode μ} {p : Program σ μ ε ρ} {accept : Retained μ → Bool}
    {entries : List (Entry σ μ ε ρ lim)} {a : Watch μ lim} (h : Watched mode p accept entries a) :
    Last mode p entries a.screen ∧ a.Traced (Last mode p) accept entries := by
  induction h with
  | nil => exact ⟨.nil,fun _ mem => (List.not_mem_nil mem).elim⟩
  | @snoc es e a ns _ noted ih =>
    obtain ⟨c,did,rfl⟩ := noted
    have next : Last mode p (es ++ [e]) (c.next a.screen) := ih.1.snoc did
    refine ⟨?_,ih.2.snoc ih.1 _ (inputNotices_moved _ _) c next _ _⟩
    rw [Watch.next_append,Watch.next_outcome,Watch.next_moved _ _ _ (inputNotices_moved _ _)]
    exact next

/-- One real budget from any state that the notices describe. -/
theorem step_watched (mode : Mode μ) (p : Program σ μ ε ρ) (host : Host.Config μ lim)
    (s : State σ μ lim) (i : HostInput μ ρ) (cs : List (Cmd μ ε)) {a : Watch μ lim}
    (prior : a.Holds host s) :
    let r := stepWith mode p s i cs
    ∃ ns, Noted mode p ⟨s,i,cs,r.1,r.2⟩ ns ∧ (a.next host.routing.accept ns).Holds host r.1 := by
  intro r
  let incoming := receiveInput p s i
  let w := update mode p s incoming cs i
  have fed := prior.input p i (t := w.state) rfl rfl (update_host mode p s incoming cs i .grid)
  obtain ⟨c,did,holds⟩ := step_presented mode p s i cs prior.1
  refine ⟨_,⟨c,did,rfl⟩,?_⟩
  rw [Watch.next_append]
  have still := Watch.next_moved host.routing.accept _ a (inputNotices_moved (lim := lim) s i)
  have ledger := publish_activation mode p incoming w
  refine fed.published (publish_watch mode p incoming w) c (by rw [still]; exact holds) ?_ ledger.1 did.cases.1 did.cases.2
  · rw [ledger.1,ledger.2]
    split
    · exact tick_now _ _ fed.2.2.1
    · exact fed.2.2.1

/-- A frame from the newest of the waiting samples. If samples were skipped, no target of the tree is
protected, and the monitor starts again before the sample that is delivered. -/
theorem latency_watched (delivery : Coalesce.Mode) (mode : Mode μ) (p : Program σ μ ε ρ)
    (host : Host.Config μ lim) (s : State σ μ lim) (queue : List (HostInput μ ρ))
    (cs : List (Cmd μ ε)) {r : Latency.Result σ μ ε ρ lim}
    (ok : Latency.step delivery mode p s queue cs = some r) {a : Watch μ lim} (prior : a.Holds host s) :
    ∃ ns, (if r.held.skipped = 0 then Noted mode p ⟨s,r.held.event,cs,r.state,r.output⟩ ns else
        Input.eligible delivery s = true ∧ ∃ rest, ns = .restart :: rest ∧
          Noted mode p ⟨Latency.interrupt s,r.held.event,cs,r.state,r.output⟩ rest) ∧
      (a.next host.routing.accept ns).Holds host r.state := by
  have plain (b : HostInput μ ρ) (rest : List (HostInput μ ρ))
      (eq : Latency.ordinary mode p s b rest cs = r) :
      ∃ ns, (if r.held.skipped = 0 then Noted mode p ⟨s,r.held.event,cs,r.state,r.output⟩ ns else
          Input.eligible delivery s = true ∧ ∃ rest, ns = .restart :: rest ∧
            Noted mode p ⟨Latency.interrupt s,r.held.event,cs,r.state,r.output⟩ rest) ∧
        (a.next host.routing.accept ns).Holds host r.state := by
    subst eq
    obtain ⟨ns,noted,holds⟩ := step_watched mode p host s b cs prior
    exact ⟨ns,by simpa only [Latency.ordinary,↓reduceIte] using noted,holds⟩
  unfold Latency.step at ok
  split at ok
  · contradiction
  · exact plain _ _ (Option.some.inj ok)
  · split at ok
    · rename_i go
      dsimp only at ok
      split at ok
      · exact plain _ _ (Option.some.inj ok)
      · rename_i some
        cases Option.some.inj ok
        obtain ⟨ns,noted,holds⟩ := step_watched mode p host (Latency.interrupt s) _ cs prior.interrupt
        refine ⟨.restart :: ns,?_,holds⟩
        rw [ite_eq_right some]
        simp only [Bool.and_eq_true,Latency.allowed] at go
        exact ⟨go.2.2,ns,rfl,noted⟩
    · exact plain _ _ (Option.some.inj ok)

/-- In every reachable state the gate and the pointer of the router are the replayed ones. -/
theorem Run.watched {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim} {model : σ}
    {initial : List (Cmd μ ε)} {s : State σ μ lim} {out : HostOutput μ ε}
    {entries : List (Entry σ μ ε ρ lim)} (run : Run p cfg mode model initial s out entries) :
    ∃ a, Watched mode p cfg.host.routing.accept entries a ∧ a.Holds cfg.host s := by
  induction run with
  | start ok =>
    obtain ⟨ns,noted,holds⟩ := step_watched (ρ := ρ) mode p cfg.host (seed cfg model) .pump initial
      (a := {}) (.blank rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    rw [show stepWith mode p (seed cfg model) .pump initial = _ from ok] at noted holds
    exact ⟨_,.snoc .nil noted,holds⟩
  | step _ _ ok ih =>
    obtain ⟨a,last,prior⟩ := ih
    obtain ⟨ns,noted,holds⟩ := step_watched mode p cfg.host _ _ _ prior
    rw [ok] at noted holds
    exact ⟨_,.snoc last noted,holds⟩

end LeanGtk.Runtime.History

namespace LeanGtk.Windows.History
open WindowRoster Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The notices of the input part of a budget. Only the window at the head of the queue gets input. -/
def stageNotices (m : Machine σ μ ε ρ lim) (o : Owner) : List (Notice μ lim) :=
  match m.turn? with
  | some (q,i,w) => if q = o then inputNotices lim w i else []
  | none => []

/-- The state that the publisher gets for an address: its slot, or else the stored window. -/
def handed? (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (o : Owner) : Option (WindowState μ lim) :=
  (slot? p t o).map (·.2) <|> t.state.windows[o]?

/-- The notice of a publication for one address, at the clock of its window. -/
def turnNotices (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (o : Owner) (c : Outcome μ lim) :
    List (Notice μ lim) :=
  (handed? p t o).elim [] fun w => c.notices w.host.clock.now w.rescaling

/-- The notice of a change that a host makes between two budgets. -/
def changeNotices (o : Owner) (e : Entry σ μ ε ρ lim) : List (Notice μ lim) :=
  match e.stage with
  | .host (.interrupt q) => if q = o then [.restart] else []
  | _ => []

/-- The notices of one entry for one window lifetime. They are computed from the call and the machine
before it. The state after it is not read. -/
def Noted (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (o : Owner) (e : Entry σ μ ε ρ lim)
    (ns : List (Notice μ lim)) : Prop :=
  ∃ c, Did profile mode p cfg serialize o e c ∧
    let source := e.source? p cfg serialize
    ns = (changeNotices o e ++ source.elim [] (stageNotices · o)) ++
      (source.bind (offered? profile mode p)).elim [] (turnNotices p · o c)

/-- What the monitor of one window lifetime must have been told after these entries. -/
abbrev Watched (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (o : Owner) :
    List (Entry σ μ ε ρ lim) → Watch μ lim → Prop :=
  Replay (Noted profile mode p cfg serialize o) (Watch.next cfg.host.routing.accept) {}

section
variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {o : Owner}

/-- An entry has one list of notices. -/
theorem Noted.unique {e : Entry σ μ ε ρ lim} {xs ys : List (Notice μ lim)}
    (h : Noted profile mode p cfg serialize o e xs)
    (k : Noted profile mode p cfg serialize o e ys) : xs = ys := by
  obtain ⟨c,did,rfl⟩ := h
  obtain ⟨d,did',rfl⟩ := k
  rw [Offered.unique did did']

/-- The replay has one result. -/
theorem Watched.unique {entries : List (Entry σ μ ε ρ lim)} {a b : Watch μ lim}
    (x : Watched profile mode p cfg serialize o entries a)
    (y : Watched profile mode p cfg serialize o entries b) : a = b :=
  Replay.unique (Did := Noted profile mode p cfg serialize o) (fun _ _ _ => Noted.unique) x y

private theorem stage_moved (m : Machine σ μ ε ρ lim) (o : Owner) :
    ∀ n ∈ stageNotices m o, n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
  unfold stageNotices
  split
  · split
    · exact inputNotices_moved _ _
    · simp
  · simp

private theorem before_moved (o : Owner) (e : Entry σ μ ε ρ lim)
    (source : Option (Machine σ μ ε ρ lim)) :
    ∀ n ∈ changeNotices o e ++ source.elim [] (stageNotices · o),
      n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
  intro n mem
  rcases List.mem_append.mp mem with change | stage
  · unfold changeNotices at change
    repeat' split at change
    all_goals simp at change
    exact .inl change
  · cases source with
    | none => simp at stage
    | some m => exact stage_moved m o n stage

/-- An address that the publisher gets no state for was neither drawn nor ended. -/
private theorem Turned.handed {t : Machine σ μ ε ρ lim} {c : Outcome μ lim}
    (h : Turned mode p t o c) (none : handed? p t o = none) : c = .kept := by
  unfold handed? at none
  cases h with
  | drawn slot | undrawn slot => simp [slot] at none
  | removed slot there =>
    rw [slot] at none
    rw [show t.state.windows[o]? = Option.none from none] at there
    contradiction
  | absent => rfl

/-- What a publication did is one notice at most, or none. -/
private theorem turn_notices (source : Option (Machine σ μ ε ρ lim)) {c : Outcome μ lim}
    (did : Offered mode p o source c) :
    ∃ time ratio, source.elim [] (turnNotices p · o c) = c.notices time ratio := by
  cases did with
  | idle => exact ⟨0,none,rfl⟩
  | @turned t c did =>
    simp only [Option.elim_some,turnNotices]
    cases h : handed? p t o with
    | none => rw [did.handed h]; exact ⟨0,none,rfl⟩
    | some w => exact ⟨_,_,rfl⟩

/-- Its screen is the last published view, and each sample shows a view that was the last one once. -/
theorem Watched.last {entries : List (Entry σ μ ε ρ lim)} {a : Watch μ lim}
    (h : Watched profile mode p cfg serialize o entries a) :
    Last profile mode p cfg serialize o entries a.screen ∧
      a.Traced (Last profile mode p cfg serialize o) cfg.host.routing.accept entries := by
  induction h with
  | nil => exact ⟨.nil,fun _ mem => (List.not_mem_nil mem).elim⟩
  | @snoc es e a ns _ noted ih =>
    obtain ⟨c,did,eq⟩ := noted
    have next : Last profile mode p cfg serialize o (es ++ [e]) (c.next a.screen) := ih.1.snoc did
    obtain ⟨time,ratio,turn⟩ := turn_notices _ did
    dsimp only at eq
    rw [turn] at eq
    subst eq
    refine ⟨?_,ih.2.snoc ih.1 _ (before_moved o e _) c next time ratio⟩
    rw [Watch.next_append,Watch.next_outcome,Watch.next_moved _ _ _ (before_moved o e _)]
    exact next
end

/-- The claim about one address. An address without a window has had nothing to see, or it is retired. -/
def Monitored (host : Host.Config μ lim) (m : Machine σ μ ε ρ lim) (o : Owner) (a : Watch μ lim) :
    Prop :=
  m.state.cfg.host = host ∧
  match m.state.windows[o]? with
  | some w => a.Holds host w
  | none => (a.screen = .blank ∧ a.pointer = none ∧ SecureAction.replay a.seen = {}) ∨
      (m.state.roster.live o = false ∧ o.birth ≤ m.state.roster.generation)

private theorem Monitored.screen {host : Host.Config μ lim} {m : Machine σ μ ε ρ lim} {o : Owner}
    {a : Watch μ lim} (h : Monitored host m o a) : Holds m o a.screen := by
  have h := h.2
  unfold Holds
  split <;> rename_i eq <;> rw [eq] at h
  · exact h.1
  · exact h.imp And.left id

/-- Admission and the commands leave the monitor of every window alone. -/
private theorem Monitored.keep {host : Host.Config μ lim} {m n : Machine σ μ ε ρ lim} {o : Owner}
    {a : Watch μ lim} (h : Monitored host m o a) (roster : n.state.roster = m.state.roster)
    (cfg : n.state.cfg.host = m.state.cfg.host)
    (routes : (n.state.windows[o]?).map (·.host.route) = (m.state.windows[o]?).map (·.host.route))
    (clocks : (n.state.windows[o]?).map (·.host.clock) = (m.state.windows[o]?).map (·.host.clock))
    (hosts : (n.state.windows[o]?).map (·.cfg.host) = (m.state.windows[o]?).map (·.cfg.host)) :
    Monitored host n o a := by
  refine ⟨cfg.trans h.1,?_⟩
  have h := h.2
  rw [roster]
  cases old : m.state.windows[o]? <;> cases new : n.state.windows[o]? <;>
    rw [old] at h routes clocks hosts <;> rw [new] at routes clocks hosts
  · exact h
  · contradiction
  · contradiction
  · have route := Option.some.inj routes
    have clock := Option.some.inj clocks
    dsimp only at route clock h ⊢
    exact h.same (by rw [route]; exact .refl _) (by rw [route]) (by rw [route,clock]; exact h.2.2.1)
      (Option.some.inj hosts) (by rw [route]) (by rw [clock])

private theorem cut_input (cfg : Restricted.Profile) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (i : HostInput μ ρ) :
    let a := Restricted.cutInput cfg p s i
    let b := Runtime.receiveInput p s i
    ((a.state.route.watch = b.state.route.watch ∧ a.state.route.hold = b.state.route.hold) ∨
      (a.state.route.watch = s.host.route.watch ∧ a.state.route.hold = s.host.route.hold ∧
        inputNotices lim s i = [] ∧ a.state.clock = s.host.clock)) ∧
    Route.Shows a.state.route b.state.route ∧
    a.state.clock = b.state.clock ∧ a.state.route.activation = b.state.route.activation := by
  have same := (Restricted.cutInput_spec cfg p s i).2.1
  have shows := (Runtime.receiveInput_shows p s i).1
  refine ⟨?_,?_,?_,same⟩ <;> simp only [Restricted.cutInput,Restricted.deniedCut?]
  · split
    · exact .inl ⟨rfl,rfl⟩
    rename_i r eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    rename_i k
    split at eq <;> try contradiction
    cases eq
    exact .inr ⟨rfl,rfl,rfl,rfl⟩
  · split
    · exact .refl _
    rename_i r eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    exact ⟨shows.1.symm,shows.2.symm⟩
  · split
    · rfl
    rename_i r eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    rfl

-- The window that got the input, and every other one.
private theorem served_monitored {m n : Machine σ μ ε ρ lim} {o q : Owner} {i : HostInput μ ρ}
    {w v : WindowState μ lim} {host : Host.Config μ lim} {a : Watch μ lim}
    (prior : Monitored host m o a) (stored : m.state.windows[q]? = some w)
    (turn : m.turn? = some (q,i,w)) (roster : n.state.roster = m.state.roster)
    (cfg : n.state.cfg.host = m.state.cfg.host) (eq : n.state.windows = m.state.windows.insert q v)
    (fed : ∀ b : Watch μ lim, b.Holds host w →
      (b.next host.routing.accept (inputNotices lim w i)).Holds host v) :
    Monitored host n o (a.next host.routing.accept (stageNotices m o)) := by
  refine ⟨cfg.trans prior.1,?_⟩
  have prior := prior.2
  simp only [eq,Std.HashMap.getElem?_insert,stageNotices,turn]
  by_cases same : q = o
  · subst same
    rw [stored] at prior
    simp only [beq_self_eq_true,↓reduceIte]
    exact fed a prior
  · simp only [beq_iff_eq,same,↓reduceIte,roster]
    exact prior

/-- What the budget of the ordinary profile does to the window at the head of the queue. The program that
runs there also collects its commands. Input does not depend on that. -/
theorem serve_fed (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    {q : Owner} {i : HostInput μ ρ} {tail : List (Owner × HostInput μ ρ)} {w : WindowState μ lim}
    (head : m.todo = (q,i) :: tail) (found : m.state.windows[q]? = some w) :
    ∃ (v : WindowState μ lim) (τ : Type) (p' : Program τ μ ε ρ) (s' : Runtime.State τ μ lim),
      (serve mode p m).1.state.windows = m.state.windows.insert q v ∧
      (serve mode p m).1.state.cfg.host = m.state.cfg.host ∧
      v.host.route = (Runtime.receiveInput p' s' i).state.route ∧
      v.host.clock = (Runtime.receiveInput p' s' i).state.clock ∧
      Route.Shows s'.host.route w.host.route ∧ s'.host.route.watch = w.host.route.watch ∧
      s'.host.route.activation.now = w.host.route.activation.now ∧ s'.host.clock = w.host.clock ∧
      s'.cfg.host = w.cfg.host ∧ s'.host.route.grab = w.host.route.grab ∧
      s'.host.route.hold = w.host.route.hold ∧
      inputNotices lim s' i = inputNotices lim w i ∧
      Runtime.inputSent s' i = Runtime.inputSent (m.single w) i ∧ s'.subscriptions = w.subscriptions := by
  simp only [serve,head,found]
  refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩ <;> cases i <;> rfl

/-- The same for a restricted profile, which checks a cut first. -/
theorem cut_fed (cfg : Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) {q : Owner} {i : HostInput μ ρ} {tail : List (Owner × HostInput μ ρ)}
    {w : WindowState μ lim} (head : m.todo = (q,i) :: tail) (found : m.state.windows[q]? = some w) :
    ∃ v : WindowState μ lim,
      (Restricted.stage cfg mode p m).1.state.windows = m.state.windows.insert q v ∧
      (Restricted.stage cfg mode p m).1.state.cfg.host = m.state.cfg.host ∧
      v.host.route = (Restricted.cutInput cfg p (m.single w) i).state.route ∧
      v.host.clock = (Restricted.cutInput cfg p (m.single w) i).state.clock := by
  simp only [Restricted.stage,head,found]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

/-- The input part of a budget, in both profiles. -/
theorem stage_monitored (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) {host : Host.Config μ lim}
    {a : Watch μ lim} (prior : Monitored host m o a) :
    Monitored host (staged profile mode p m).1 o (a.next host.routing.accept (stageNotices m o)) := by
  have roster := (stage_actions profile mode p m).1
  have still (none : m.turn? = none) (same : (staged profile mode p m).1.state = m.state) :
      Monitored host (staged profile mode p m).1 o
        (a.next host.routing.accept (stageNotices m o)) := by
    unfold Monitored at *
    simp only [same,stageNotices,none]
    exact prior
  cases head : m.todo with
  | nil =>
    exact still (by simp [Machine.turn?,head])
      (by cases profile <;> simp only [staged,serve,Restricted.stage,head])
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    cases found : m.state.windows[q]? with
    | none =>
      exact still (by simp [Machine.turn?,head,found])
        (by cases profile <;> simp only [staged,serve,Restricted.stage,head,found])
    | some w =>
      have turn : m.turn? = some (q,i,w) := by simp [Machine.turn?,head,found]
      have hosts (n : Machine σ μ ε ρ lim) (v : WindowState μ lim)
          (eq : n.state.windows = m.state.windows.insert q v)
          (kept : (n.state.windows[q]?).map (·.cfg.host) = (m.state.windows[q]?).map (·.cfg.host)) :
          v.cfg.host = w.cfg.host := by
        rw [eq,Std.HashMap.getElem?_insert_self,found] at kept
        exact Option.some.inj kept
      cases profile with
      | none =>
        obtain ⟨v,τ,p',s',eq,cfg,route,clock,shows,watch,now,time,hosted,_,hold,notices,_⟩ :=
          serve_fed mode p m head found
        refine served_monitored prior found turn roster cfg eq fun b h => ?_
        exact notices ▸ (h.same shows watch (by rw [now,time]; exact h.2.2.1) hosted hold
          (by rw [time])).input p' i
          route clock ((hosts _ v eq (stage_hosts mode p m q).1).trans hosted.symm)
      | some cfg =>
        obtain ⟨v,eq,hosting,route,clock⟩ := cut_fed cfg mode p m head found
        refine served_monitored prior found turn roster hosting eq fun b h => ?_
        have single : b.Holds host (m.single w) := h.same (.refl _) rfl h.2.2.1 rfl rfl rfl
        obtain ⟨watch,shows,time,activation⟩ := cut_input cfg p (m.single w) i
        have full := single.input p i
          (t := {m.single w with host := (Runtime.receiveInput p (m.single w) i).state}) rfl rfl rfl
        have hosted := hosts _ v eq ((stage_hosts mode p m q).2 cfg)
        have now : v.host.route.activation.now = v.host.clock.now := by
          rw [route,clock,activation,time]
          exact full.2.2.1
        rcases watch with ⟨watch,hold⟩ | ⟨watch,hold,quiet,still⟩
        · exact full.same (by rw [route]; exact shows) (by rw [route]; exact watch) now hosted
            (by rw [route]; exact hold) (by rw [clock,time])
        · change (b.next host.routing.accept (inputNotices lim (m.single w) i)).Holds host v
          rw [quiet]
          have screen : b.screen.Holds v.host.route := by
            have := full.1
            rw [quiet] at this
            rw [route]
            exact this.keep shows
          exact ⟨screen,by rw [route,watch]; exact single.2.1,now,hosted.trans h.2.2.2.1,
            h.2.2.2.2.same (by rw [route]; exact hold)
              (now.trans ((by rw [clock,still]; rfl : v.host.clock.now = w.host.clock.now).trans
                h.2.2.1.symm))⟩

/-- The window at the head of the queue takes a pointer event through the router of its runtime, in both
profiles. The runtime there has another program and model, because it collects the commands. -/
theorem stage_pointer (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) {o : Owner} {q : PointerEvent}
    {w v : WindowState μ lim} (turn : m.turn? = some (o,.native (.pointer q),w))
    (after : (staged profile mode p m).1.state.windows[o]? = some v) :
    ∃ (τ : Type) (p' : Program τ μ ε ρ) (s' : Runtime.State τ μ lim),
      v.host.route = (Runtime.receiveInput p' s' (.native (.pointer q))).state.route ∧
      s'.host.route.grab = w.host.route.grab ∧ s'.host.clock = w.host.clock ∧
      ∀ (host : Host.Config μ lim) (a : Watch μ lim), a.Holds host w → a.Holds host s' := by
  obtain ⟨tail,head,found⟩ : ∃ tail, m.todo = (o,.native (.pointer q)) :: tail ∧
      m.state.windows[o]? = some w := by
    obtain ⟨⟨owner,input⟩,first,eq⟩ := Option.bind_eq_some_iff.mp turn
    obtain ⟨value,stored,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    obtain ⟨tail,head⟩ := List.head?_eq_some_iff.mp first
    exact ⟨tail,head,stored⟩
  cases profile with
  | none =>
    obtain ⟨u,τ,p',s',eq,_,route,_,shows,watch,now,time,hosted,grab,hold,_,_⟩ :=
      serve_fed mode p m head found
    change (serve mode p m).1.state.windows[o]? = _ at after
    rw [eq,Std.HashMap.getElem?_insert_self] at after
    cases after
    exact ⟨τ,p',s',route,grab,time,fun host a h =>
      h.same shows watch (by rw [now,time]; exact h.2.2.1) hosted hold (by rw [time])⟩
  | some cfg =>
    obtain ⟨u,eq,_,route,_⟩ := cut_fed cfg mode p m head found
    change (Restricted.stage cfg mode p m).1.state.windows[o]? = _ at after
    rw [eq,Std.HashMap.getElem?_insert_self] at after
    cases after
    refine ⟨σ,p,m.single w,route.trans ?_,rfl,rfl,fun host a h =>
      h.same (.refl _) rfl h.2.2.1 rfl rfl rfl⟩
    simp only [Restricted.cutInput,Restricted.deniedCut?]
    split
    · rfl
    · rename_i eq
      split at eq <;> contradiction

/-- The publication, for one address. -/
theorem publication_monitored (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (out : Output μ ε) (born : Born t.state)
    (o : Owner) {host : Host.Config μ lim} {a : Watch μ lim} (prior : Monitored host t o a)
    (busy : publicationIdle t = false) :
    ∃ c, Turned mode p t o c ∧ Monitored host (publication profile mode p t out).1 o
      (a.next host.routing.accept (turnNotices p t o c)) := by
  obtain ⟨c,did,holds⟩ := publication_presented profile mode p t out born o prior.screen busy
  refine ⟨c,did,(publication_cfg profile mode p t out).symm ▸ prior.1,?_⟩
  have same := prior.1
  have prior := prior.2
  have result := (publication_map profile mode p t out).2
  rw [busy] at result
  simp only [Bool.false_eq_true,↓reduceIte] at result
  obtain ⟨roster,b,windows⟩ := result
  have lookup := congrArg (fun ws : Std.HashMap Owner (WindowState μ lim) => ws[o]?) windows
  rw [posted_lookup] at lookup
  change _ = match slot? p t o with | some x => some (post mode p t x).state | none => _ at lookup
  unfold Holds at holds
  cases found : slot? p t o with
  | some x =>
    rw [found] at lookup
    obtain ⟨mem,rfl⟩ := paintedSlot_mem found
    rw [lookup] at holds ⊢
    dsimp only at holds ⊢
    have before : a.Holds host x.2 := by
      have live : (publication profile mode p t out).1.state.roster.live x.1.owner = true := by
        rw [show (publication profile mode p t out).1.state.roster = _ from roster]
        exact (decide_owners p t).live x mem
      rcases selection_blank p t x mem with stored | ⟨none,blank,cfg⟩
      · rw [stored] at prior
        exact prior
      · rw [none] at prior
        rcases prior with ⟨screen,pointer,seen⟩ | ⟨dead,old⟩
        · exact .blank screen pointer seen blank.1 blank.2.1 blank.2.2.1 blank.2.2.2.1 blank.2.2.2.2.1
            blank.2.2.2.2.2
            (cfg.trans same)
        · have := (publication_retired profile mode p t out x.1.owner dead old).2.1
          rw [live] at this
          contradiction
    have notices : turnNotices p t x.1.owner c = c.notices x.2.host.clock.now x.2.rescaling := by
      simp [turnNotices,handed?,found]
    rw [notices]
    have ledger := paint_ledger mode (refused p t) (remodelled p t) (heard p t) x
    refine before.published (paint_watch mode (refused p t) (remodelled p t) (heard p t) x) c holds
      ?_ ledger.2.1 ?_ ?_
    · rw [ledger.2.2,ledger.2.1]
      split
      · exact tick_now _ _ before.2.2.1
      · exact before.2.2.1
    · intro pub
      cases did with
      | drawn => exact ⟨_,rfl⟩
      | undrawn slot no =>
        cases Option.some.inj (found.symm.trans slot)
        exact absurd (pub.symm.trans no) Bool.noConfusion
      | removed none _ | absent none _ => rw [found] at none; contradiction
    · intro no
      cases did with
      | drawn slot pub =>
        cases Option.some.inj (found.symm.trans slot)
        exact absurd (pub.symm.trans no) Bool.noConfusion
      | undrawn slot _ =>
        cases Option.some.inj (found.symm.trans slot)
        rfl
      | removed none _ | absent none _ => rw [found] at none; contradiction
  | none =>
    rw [found] at lookup
    replace lookup : (publication profile mode p t out).1.state.windows[o]? =
      if o ∈ (selection p t).2.1.removed then departure? t.state.windows o else none := lookup
    rw [lookup] at holds ⊢
    have handed : handed? p t o = t.state.windows[o]? := by simp [handed?,found]
    cases stored : t.state.windows[o]? with
    | none =>
      rw [stored] at prior handed
      have gone : departure? t.state.windows o = none := by simp [departure?,stored]
      simp only [turnNotices,handed,gone,ite_self,Option.elim_none]
      exact prior.imp id fun ⟨dead,old⟩ => (publication_retired profile mode p t out o dead old).2
    | some w =>
      rw [stored] at prior handed
      simp only [turnNotices,handed,Option.elim_some]
      split
      · rename_i v hit
        rw [hit] at holds
        have hit : departure? t.state.windows o = some v := by
          split at hit
          · exact hit
          · contradiction
        have ledger := departure_ledger _ _ _ hit
        obtain ⟨_,stored₁,_,_,clock,activation⟩ := ledger
        cases Option.some.inj (stored.symm.trans stored₁)
        obtain ⟨_,stored₂,gone⟩ := departure_watch _ _ _ hit
        cases Option.some.inj (stored.symm.trans stored₂)
        refine prior.published (pub := false) (ended := true) (withdrawn := false) gone c holds ?_ clock
          (fun h => Bool.noConfusion h) ?_
        · rw [clock,activation]
          exact prior.2.2.1
        · intro _
          cases did with
          | drawn slot | undrawn slot => rw [found] at slot; contradiction
          | removed => rfl
          | absent _ no => rw [stored] at no; contradiction
      · rename_i none
        rw [none] at holds
        dsimp only at holds
        cases did with
        | drawn slot | undrawn slot => rw [found] at slot; contradiction
        | removed => exact .inr (holds.resolve_left (by simp [Outcome.next]))
        | absent _ no => rw [stored] at no; contradiction

/-- One real budget from any machine that the notices describe. -/
theorem proceed_monitored (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (born : Born m.state) (o : Owner)
    {host : Host.Config μ lim} {a : Watch μ lim} (prior : Monitored host m o a) :
    ∃ c, Offered mode p o (offered? profile mode p m) c ∧
      Monitored host (proceed profile p m mode).1 o (a.next host.routing.accept
        (stageNotices m o ++ (offered? profile mode p m).elim [] (turnNotices p · o c))) := by
  let part := staged profile mode p m
  let b := flushCommands profile part.1 part.2
  have roster : part.1.state.roster = m.state.roster := (stage_actions profile mode p m).1
  have ran := issue_history profile part.1 part.2
  have input := stage_monitored profile mode p m o prior
  have command : Monitored host b.1 o _ := input.keep ran.roster
    (congrArg Runtime.Config.host ran.cfg) (ran.routes o) (ran.clocks o) (ran.hosts o)
  have state := (proceed_state profile p m mode).state
  change (proceed profile p m mode).1.state = (beforeOutput profile mode p part).1.state at state
  simp only [beforeOutput] at state
  have transfer {n : Machine σ μ ε ρ lim} {c : Watch μ lim}
      (eq : (proceed profile p m mode).1.state = n.state) (h : Monitored host n o c) :
      Monitored host (proceed profile p m mode).1 o c := by
    unfold Monitored at *
    rw [eq]
    exact h
  have none {n : Machine σ μ ε ρ lim} (off : offered? profile mode p m = none)
      (eq : (proceed profile p m mode).1.state = n.state)
      (h : Monitored host n o (a.next host.routing.accept (stageNotices m o))) :
      ∃ c, Offered mode p o (offered? profile mode p m) c ∧
        Monitored host (proceed profile p m mode).1 o (a.next host.routing.accept
          (stageNotices m o ++ (offered? profile mode p m).elim [] (turnNotices p · o c))) := by
    rw [off]
    exact ⟨_,.idle,by rw [Option.elim_none,List.append_nil]; exact transfer eq h⟩
  have off : offered? profile mode p m = if part.1.busy then Option.none else
    if publicationIdle b.1 then Option.none else some b.1 := rfl
  by_cases busy : part.1.busy = true
  · rw [ite_eq_left busy] at state off
    exact none off state input
  rw [ite_eq_right busy] at state off
  by_cases quiet : publicationIdle b.1 = true
  · rw [ite_eq_left quiet] at off
    have same := (publication_map profile mode p b.1 b.2).2
    rw [ite_eq_left quiet] at same
    exact none off (state.trans (by rw [same])) command
  · rw [ite_eq_right quiet] at off
    have still : Born b.1.state := born.transfer (ran.roster.trans roster) fun q miss => by
      rw [show ledger? b.1 q = _ from ran.ledgers q,
        show ledger? part.1 q = _ from (stage_ledgers profile mode p m).2 q,miss]
      rfl
    obtain ⟨c,did,holds⟩ := publication_monitored profile mode p b.1 b.2 still o command
      (by simpa using quiet)
    rw [off]
    exact ⟨c,.turned did,by rw [Option.elim_some,Watch.next_append]; exact transfer state holds⟩

/-- Admission is no notice. -/
theorem accept_monitored {m t : Machine σ μ ε ρ lim} {i : Input μ ρ} {errors : List Error}
    (ok : accept m i = .ok (t,errors)) {o : Owner} {host : Host.Config μ lim} {a : Watch μ lim}
    (prior : Monitored host m o a) : Monitored host t o a := by
  have same := accept_admitted ok
  have part {β : Type} (f : Host.State μ lim → β) :
      (t.state.windows[o]?).map (fun w => f w.host) = (m.state.windows[o]?).map (fun w => f w.host) := by
    have h := congrArg (Option.map f) (same.host o)
    simpa only [Option.map_map,Function.comp_def] using h
  exact prior.keep same.roster same.hosting (part (·.route)) (part (·.clock)) (same.hosts o)

/-- Of the changes between two budgets only the restart is one. -/
theorem Between.monitored {m n : Machine σ μ ε ρ lim} {change : Change μ lim} (h : Between m change n)
    {o : Owner} {host : Host.Config μ lim} {a : Watch μ lim} (prior : Monitored host m o a) :
    Monitored host n o (a.next host.routing.accept
      (changeNotices o (⟨some m,.host change,n⟩ : Entry σ μ ε ρ lim))) := by
  have unchanged (eq : n.state = m.state) : Monitored host n o a := by
    unfold Monitored at *
    rw [eq]
    exact prior
  cases h with
  | clipboard ok => exact unchanged (completeClipboard_ok ok).2.1
  | paste ok => exact unchanged (completePaste_ok ok).2.1
  | drop ok => exact unchanged (Machine.fileDrop_queued _ _ _ _ ok).1
  | drive | discard => exact unchanged rfl
  | interrupt q =>
    refine ⟨prior.1,?_⟩
    have prior := prior.2
    simp only [changeNotices,Std.HashMap.getElem?_modify]
    by_cases same : q = o
    · subst same
      simp only [beq_self_eq_true,↓reduceIte]
      cases stored : m.state.windows[q]? with
      | none =>
        rw [stored] at prior
        exact prior.imp (fun ⟨screen,pointer,_⟩ => ⟨screen,pointer,by
          show SecureAction.replay (a.seen ++ [.reset]) = {}
          simp [SecureAction.replay,SecureAction.Observation.next]⟩) id
      | some w =>
        rw [stored] at prior
        exact prior.interrupt
    · simp only [beq_iff_eq,same,↓reduceIte]
      exact prior

variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)}

/-- In every reachable machine the gate and the pointer of each address are the replayed ones. -/
theorem Run.monitored (run : Run profile p cfg mode serialize m entries) (o : Owner) :
    ∃ a, Watched profile mode p cfg serialize o entries a ∧ Monitored cfg.host m o a := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first mode = (n,out) := Except.ok.inj ok
      obtain ⟨same,blank⟩ := seed_blank found
      have fresh : Monitored cfg.host first o {} := by
        refine ⟨congrArg Runtime.Config.host same,?_⟩
        split
        · rename_i w stored
          obtain ⟨⟨root,session,gate,pointer,grab,time⟩,host⟩ := blank o w stored
          exact .blank rfl rfl rfl root session gate pointer grab time host
        · exact .inl ⟨rfl,rfl,rfl⟩
      obtain ⟨c,did,holds⟩ := proceed_monitored profile mode p first (seed_opened found).born o fresh
      rw [turn] at holds
      refine ⟨_,.snoc (entries := []) .nil ⟨c,?_,rfl⟩,?_⟩
      · simp only [Did,Entry.source?,found]
        exact did
      · simp only [Entry.source?,found]
        exact holds
  | @step _ _ i next out before ok ih =>
    obtain ⟨a,last,prior⟩ := ih
    obtain ⟨_,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have mid : Born t.state := before.fresh.born.transfer (accept_steady accepted o).1 fun q miss =>
      ((admit_history accepted).2.2.1 q).trans miss
    obtain ⟨c,did,holds⟩ := proceed_monitored profile mode p t mid o (accept_monitored accepted prior)
    rw [turn] at holds
    refine ⟨_,last.snoc ⟨c,?_,rfl⟩,?_⟩
    · simp only [Did,Entry.source?,accepted]
      exact did
    · simp only [Entry.source?,accepted]
      exact holds
  | @resume _ _ next out before ok ih =>
    obtain ⟨a,last,prior⟩ := ih
    obtain ⟨c,did,holds⟩ := proceed_monitored profile mode p _ before.fresh.born o prior
    rw [ok] at holds
    exact ⟨_,last.snoc ⟨c,did,rfl⟩,holds⟩
  | host before between ih =>
    obtain ⟨a,last,prior⟩ := ih
    refine ⟨_,last.snoc ⟨.kept,Offered.idle,rfl⟩,?_⟩
    have h := between.monitored prior
    simpa only [Entry.source?,Option.elim_none,Option.bind_none,List.append_nil] using h
  | rejected _ _ ih =>
    obtain ⟨a,last,prior⟩ := ih
    exact ⟨_,last.snoc ⟨.kept,Offered.idle,rfl⟩,prior⟩

/-- The same for one stored window. -/
theorem Run.window_watched (run : Run profile p cfg mode serialize m entries) {o : Owner}
    {w : WindowState μ lim} (stored : m.state.windows[o]? = some w) :
    ∃ a, Watched profile mode p cfg serialize o entries a ∧ a.Holds cfg.host w := by
  obtain ⟨a,replay,_,holds⟩ := run.monitored o
  rw [stored] at holds
  exact ⟨a,replay,holds⟩

/-! ## The command of a press -/

/-- While something is held, the command that its press kept is one that this host gives to a `CommandRef`. This is for a
window that hears no subscription, because `Sub.commands` would replace the commands of the host. -/
def Chosen (host : Host.Config μ lim) (r : Route.State μ lim SecureAction.State) : Prop :=
  r.grab.isSome = true → ∀ f, r.approvedCommand = some f →
    ∃ token ref, ((Host.routing host []).during token).table ref = some f

private theorem Chosen.gone {host : Host.Config μ lim} {r : Route.State μ lim SecureAction.State} (none_ : r.grab = none) :
    Chosen host r := fun held => by rw [none_] at held; cases held

private theorem Chosen.same {host : Host.Config μ lim} {r q : Route.State μ lim SecureAction.State} (h : Chosen host r)
    (hold : q.hold = r.hold) : Chosen host q := by
  intro held f kept
  have grab : (Grab.token r.grab).isSome = true := by
    rw [← show Grab.token q.grab = Grab.token r.grab from congrArg (·.1.1) hold]
    simpa [Grab.token] using held
  exact h (by simpa [Grab.token] using grab) f ((congrArg (·.2.2.2) hold).symm.trans kept)

private theorem Chosen.events {host : Host.Config μ lim} {r : Route.State μ lim SecureAction.State}
    (h : Chosen host r) (es : List Event) : Chosen host (Route.after (Host.routing host []) r es) := by
  induction es generalizing r with
  | nil => exact h
  | cons e es ih =>
    rw [Route.after_cons]
    refine ih fun held f kept => ?_
    obtain ⟨g,has⟩ := Option.isSome_iff_exists.mp held
    rcases Route.deliver_hold _ r e g has with ⟨same,oath,pressed⟩ | ⟨_,_,q,_,_,_,_,_,_,oath,_⟩
    · exact h.same (Prod.ext (Prod.ext same.symm pressed) oath) held f kept
    · have vow := (congrArg (·.2.2) oath).symm.trans kept
      dsimp only [Route.Config.vow] at vow
      split at vow
      · obtain ⟨ref,_,found⟩ := Option.bind_eq_some_iff.mp vow
        exact ⟨_,ref,found⟩
      · cases vow

private theorem Chosen.input {ε ρ : Type} {s : Runtime.State σ μ lim} (h : Chosen s.cfg.host s.host.route)
    (deaf : s.subscriptions = []) (p : Program σ μ ε ρ) (i : HostInput μ ρ) : Chosen s.cfg.host (Runtime.receiveInput p s i).state.route := by
  by_cases native : ∃ raw, i = .native raw
  · obtain ⟨raw,rfl⟩ := native
    have start : Chosen s.cfg.host {s.dispatchHost.route with
        activation := s.dispatchHost.route.activation.tick lim s.host.clock.now} := h
    have all := start.events (Validator.run lim s.dispatchHost.route.stream [raw]).events
    rw [← deaf] at all
    exact all.same (Route.batch_hold _ s.dispatchHost.route _ [raw])
  by_cases ticks : ∃ t, i = .clock t
  · obtain ⟨t,rfl⟩ := ticks
    rw [show (Runtime.receiveInput p s (.clock t)).state.route = _ from Host.clock_route _ _ _ _ t]
    rcases Route.clock_kept (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      (s.host.clock.tick t).now with gone | ⟨same,_⟩
    · exact .gone gone
    · exact Chosen.same (r := s.dispatchHost.route) h same
  refine h.same (Host.input_hold _ s.model s.cfg.host s.dispatchHost (s.heed i) ?_ ?_)
  all_goals
    intro x eq
    cases i with
    | native raw => exact native ⟨raw,rfl⟩
    | clock t => exact ticks ⟨t,rfl⟩
    | scale value =>
      simp only [Runtime.State.heed] at eq
      repeat' split at eq
      all_goals cases eq
    | _ => cases eq

/-- Each window of the machine has only such a command. -/
def Chose (m : Machine σ μ ε ρ lim) : Prop :=
  ∀ (o : Owner) w, m.state.windows[o]? = some w → Chosen w.cfg.host w.host.route

private theorem Chose.keep {m n : Machine σ μ ε ρ lim} (h : Chose m)
    (routes : ∀ o : Owner, (n.state.windows[o]?).map (fun w : WindowState μ lim => w.host.route) = (m.state.windows[o]?).map (fun w : WindowState μ lim => w.host.route))
    (hosts : ∀ o : Owner, (n.state.windows[o]?).map (fun w : WindowState μ lim => w.cfg.host) = (m.state.windows[o]?).map (fun w : WindowState μ lim => w.cfg.host)) : Chose n := by
  intro o w here
  have route := routes o
  have host := hosts o
  rw [here] at route host
  obtain ⟨v,there,same⟩ := Option.map_eq_some_iff.mp route.symm
  rw [there] at host
  rw [show w.host.route = v.host.route from same.symm,show w.cfg.host = v.cfg.host from Option.some.inj host]
  exact h o v there

/-- The input part of a budget. -/
theorem Chose.stage {m : Machine σ μ ε ρ lim} (h : Chose m)
    (deaf : m.todo ≠ [] → ∀ (o : Owner) w, m.state.windows[o]? = some w → w.subscriptions = []) (profile : Option Restricted.Profile)
    (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) : Chose (staged profile mode p m).1 := by
  have still (same : (staged profile mode p m).1.state = m.state) : Chose (staged profile mode p m).1 := by
    unfold Chose; rw [same]; exact h
  cases head : m.todo with
  | nil => exact still (by cases profile <;> simp only [staged,serve,Restricted.stage,head])
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    cases found : m.state.windows[q]? with
    | none => exact still (by cases profile <;> simp only [staged,serve,Restricted.stage,head,found])
    | some w =>
      have put {n : Machine σ μ ε ρ lim} {v : WindowState μ lim} (eq : n.state.windows = m.state.windows.insert q v)
          (kept : (n.state.windows[q]?).map (·.cfg.host) = (m.state.windows[q]?).map (·.cfg.host))
          (new : Chosen w.cfg.host v.host.route) : Chose n := by
        intro o u here
        rw [eq,Std.HashMap.getElem?_insert] at here
        split at here
        · cases here
          rw [eq,Std.HashMap.getElem?_insert_self,found] at kept
          rw [show v.cfg.host = w.cfg.host from Option.some.inj kept]
          exact new
        · exact h o u here
      have old := h q w found
      have deaf := deaf (by simp [head]) q w found
      cases profile with
      | none =>
        obtain ⟨v,τ,p',s',eq,_,route,_,_,_,_,_,host,_,hold,_,_,subs⟩ := serve_fed mode p m head found
        refine put eq ((stage_hosts mode p m q).1) ?_
        rw [route,← host]
        exact Chosen.input (s := s') (by rw [host]; exact old.same hold) (subs.trans deaf) p' i
      | some cfg =>
        obtain ⟨v,eq,_,route,_⟩ := cut_fed cfg mode p m head found
        refine put eq ((stage_hosts mode p m q).2 cfg) ?_
        rw [route]
        rcases (cut_input cfg p (m.single w) i).1 with ⟨_,hold⟩ | ⟨_,hold,_⟩
        · exact (Chosen.input (s := m.single w) old deaf p i).same hold
        · exact old.same hold

private theorem watched_chosen {s t : Runtime.State σ μ lim} {pub ended : Bool} (h : Chosen s.cfg.host s.host.route)
    (did : Runtime.Watched pub ended s t) : Chosen t.cfg.host t.host.route := by
  obtain ⟨host,did⟩ := did
  rw [host]
  dsimp only at did
  split at did
  · obtain ⟨_,_,_,gone | ⟨same,_⟩⟩ := did
    · exact .gone gone
    · exact h.same same
  · split at did
    · exact .gone did.2
    · exact h.same did.2

private theorem Chose.publish {t : Machine σ μ ε ρ lim} (h : Chose t) (profile : Option Restricted.Profile)
    (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (out : Output μ ε) : Chose (publication profile mode p t out).1 := by
  have result := (publication_map profile mode p t out).2
  split at result
  · unfold Chose; rw [result]; exact h
  obtain ⟨_,_,windows⟩ := result
  intro o w here
  have lookup := congrArg (fun ws : Std.HashMap Owner (WindowState μ lim) => ws[o]?) windows
  rw [posted_lookup] at lookup
  replace lookup := here.symm.trans lookup
  split at lookup
  · rename_i x found
    obtain ⟨mem,rfl⟩ := paintedSlot_mem found
    cases Option.some.inj lookup
    refine watched_chosen ?_ (paint_watch mode (refused p t) (remodelled p t) (heard p t) x)
    rcases selection_blank p t x mem with stored | ⟨_,blank,_⟩
    · exact h _ _ stored
    · exact .gone blank.2.2.2.2.1
  · split at lookup
    · obtain ⟨v,stored,gone⟩ := departure_watch _ _ _ lookup.symm
      exact watched_chosen (h _ _ stored) gone
    · cases lookup

/-- A budget. -/
theorem Chose.proceed {m : Machine σ μ ε ρ lim} (h : Chose m)
    (deaf : m.todo ≠ [] → ∀ (o : Owner) w, m.state.windows[o]? = some w → w.subscriptions = []) (profile : Option Restricted.Profile)
    (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) : Chose (proceed profile p m mode).1 := by
  have state := (proceed_state profile p m mode).state
  unfold Chose
  rw [state]
  unfold beforeOutput
  have part := h.stage deaf profile mode p
  split
  · exact part
  · have ran := issue_history profile (staged profile mode p m).1 (staged profile mode p m).2
    exact (Chose.keep part ran.routes ran.hosts).publish profile mode p _

/-- An accepted input. -/
theorem Chose.accept {m t : Machine σ μ ε ρ lim} (h : Chose m) {i : Input μ ρ} {errors : List Error}
    (ok : accept m i = .ok (t,errors)) : Chose t := by
  have same := accept_admitted ok
  refine Chose.keep h (fun o => ?_) same.hosts
  simpa only [Option.map_map,Function.comp_def] using congrArg (Option.map (·.route)) (same.host o)

/-- A new machine. -/
theorem Chose.seed {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
    (ok : seed p cfg serialize = .ok m) : Chose m :=
  fun o w stored => .gone ((seed_blank ok).2 o w stored).1.2.2.2.2.1

/-- What the host does between two budgets. -/
theorem Chose.between {m n : Machine σ μ ε ρ lim} (h : Chose m) {change : Change μ lim} (step : Between m change n) : Chose n := by
  cases step with
  | clipboard ok => unfold Chose; rw [(completeClipboard_ok ok).2.1]; exact h
  | paste ok => unfold Chose; rw [(completePaste_ok ok).2.1]; exact h
  | drop ok => unfold Chose; rw [(Machine.fileDrop_queued _ _ _ _ ok).1]; exact h
  | drive | discard => exact h
  | interrupt q =>
    intro o w here
    rw [Std.HashMap.getElem?_modify] at here
    split at here
    · rename_i eq
      cases eq_of_beq eq
      obtain ⟨v,stored,rfl⟩ := Option.map_eq_some_iff.mp here
      exact (h _ v stored).same rfl
    · exact h o w here

end LeanGtk.Windows.History

import LeanGtk.App.Host

/-! # Native host transactions (Plan.md §3.3, §4.1 S-7, §4.7 V-2/V-5/V-9, §4.11 C-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
A retry divides the original FIFO stream into one update budget, the remaining
queue and the next retry. It leaves routing, commands and time alone (S-7, V-5). -/
def host_retry : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (model : σ)
      (cfg : Host.Config μ lim) (s : Host.State μ lim) (xs : List (Host.Pending μ)),
    let o := Host.input p model cfg s (.retry xs)
    let part := Host.drain o.state
    part.items.toList ++ part.state.queue.items.toList ++ o.retry = s.queue.items.toList ++ xs ∧
    (o.retry ≠ [] → o.state.queue.items.size = lim.eventQueue) ∧
    part.messages.length ≤ lim.msgsPerFrame ∧ part.state.queue.items.size ≤ lim.eventQueue ∧
    o.state.route = s.route ∧ o.state.clock = s.clock ∧ o.state.commands = s.commands

/-- PRIMARY SPEC
Every native event passes through validation and the secure monitor, including
alert defaults under any additional application classifier. Even at
capacity the full dispatch order and each transaction request are recoverable
(H-8, V-2, S-7, A-6). -/
def host_native : Prop :=
  ∀ (μ : Type) (lim : Limits) (cfg : Host.Config μ lim) (subs : List (Sub μ))
      (s : Host.State μ lim) (e : RawEvent),
    let out := Host.native cfg subs s e
    let r := Route.native { cfg.routing with
      secure := fun id => id.secureDefault || cfg.routing.secure id,
      subscriptions := subs,
      observe := SecureAction.observe, permit := SecureAction.permit
      clear := SecureAction.clear } s.route s.clock.now e
    out.state.route = r.state ∧ out.events = r.events ∧
    out.state.queue.items.toList ++ out.retry =
      s.queue.items.toList ++ (r.emissions.map fun x => Host.Pending.mk x.1 none x.2) ∧
    Validator.Valid lim s.route.stream out.events out.state.route.stream ∧
    out.state.route.activation = out.events.foldl (fun a ev => (a.observe ev).1)
      (s.route.activation.tick lim s.clock.now)

/-- PRIMARY SPEC
Every accepted target tap uses the animation declared by that handler, for
pointer release, Enter and Space. A live portion keeps every request paired
with its original message, skipping stale callbacks, in order (A-6, X-8). -/
def host_transactions : Prop :=
  ∀ (μ : Type) (lim : Limits),
    (∀ (t : HitTarget μ lim) m button sample code,
      EventDispatch.soundPath t → t.node.source.handlers.onTap = some m →
      let a := t.node.source.props.tapAnimation
      EventDispatch.emissions (EventDispatch.run t (.up button sample true)) = [(m,a)] ∧
      EventDispatch.widgetReply t (EventDispatch.press code .enter) = some ⟨some m,true,a⟩ ∧
      EventDispatch.widgetReply t (EventDispatch.press code .space) = some ⟨some m,true,a⟩) ∧
    ∀ (p : Host.Portion μ lim), p.transactions.map Prod.fst = p.messages ∧
      p.transactions = (p.items.toList.filter
        (fun x => Commands.live p.state.route.session x.owner)).map (fun x => (x.message,x.animation))

/-- PRIMARY SPEC
Host inputs extend activation replay by their clock and validated events.
A presentation can only age the ledger (C-1). -/
def host_activation : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (model : σ)
      (cfg : Host.Config μ lim) (s : Host.State μ lim) (e : HostInput μ ρ)
      (history : List (Activation.Action μ ε)),
    s.route.activation = Activation.replay lim history →
    (Host.input p model cfg s e).state.route.activation =
      Activation.replay lim (history ++ Host.actions s e) ∧
    ∀ root fresh, (Host.present cfg (p.subscriptions model) s root fresh).state.route.activation =
      s.route.activation.tick lim s.clock.now

/-- PRIMARY SPEC
A presentation cancels exactly the jobs whose ownership expired. Deferred
callbacks still require live ownership at delivery (V-2, V-9). -/
def host_tasks : Prop :=
  ∀ (μ : Type) (lim : Limits) (cfg : Host.Config μ lim) (subs : List (Sub μ))
      (s : Host.State μ lim) (root : LaidOut μ lim) (fresh : Bool),
    let out := Host.present cfg subs s root fresh
    let session := (Lifecycle.step s.route.session (some root.source)).1
    out.state.route.session = session ∧
    (∀ j, j ∈ out.state.commands.jobs ↔ j ∈ s.commands.jobs ∧ Commands.live session j.owner) ∧
    (∀ id, id ∈ out.cancelTasks ↔
      ∃ j ∈ s.commands.jobs, ¬Commands.live session j.owner ∧ j.id = id) ∧
    ∀ m ∈ (Host.drain out.state).messages, ∃ x ∈ (Host.drain out.state).items.toList,
      x.message = m ∧ Commands.live session x.owner

/-- PRIMARY SPEC
A clock sample has bounded timer output. Refreshing a subscription payload
preserves the deadline. A quiescent window requests no wake (S-7, V-9). -/
def host_idle : Prop :=
  ∀ (μ : Type) (lim : Limits) (cfg : Host.Config μ lim) (subs : List (Sub μ))
      (s : Host.State μ lim),
    (∀ now, (Host.due s.commands.timers now).2.length ≤ lim.eventQueue) ∧
    (∀ (t : Scheduler.Timer μ) (i : Nat) (d : Duration) (m : μ),
      t.recurring = some (i,max 1 d) → subs[i]? = some (.every d m) →
      Host.retain subs t = some {t with message := m}) ∧
    (Host.animation subs = false → s.queue.items.isEmpty →
      s.commands.timers.deadline = none → Route.deadline s.route = none →
      Host.plan cfg subs s false false = ⟨false,none⟩)

end LeanGtk.Spec

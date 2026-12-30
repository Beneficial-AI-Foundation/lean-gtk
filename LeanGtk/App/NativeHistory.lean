import LeanGtk.App.Deliveries

/-! # What a native driver does with the runtime of its window (Plan.md §4.6 H-1, H-4, H-8, H-9, review/PLAN.md §6)

`Runtime.History.Run` describes a host that calls `Runtime.stepWith` and changes nothing between two calls.
The drivers of Wayland, Win32 and macOS do a little more. This file describes them once, so that the claims
about the presented view, the monitor of protected actions and the holder of the pointer are proved once.

* `Feed` is what one budget gets: an ordinary input, a whole group of native events, or the loss of the
  pointing device. The last two exist on Wayland only.
* `Between` is what a driver may change between two budgets: geometry, focus, the message queue, the menu
  and the activation ledger. A field paste that waits stays. The router keeps its tree, lifetimes, pointer and holder. The gate stays, or it
  starts anew if the driver skipped samples.
* `Run` joins real budgets by such changes, from the real initial state.
* `Run.watched` and `Run.traced` are the replays of `App/Publication`, `App/Samples` and `App/Deliveries`
  for these runs. As there, nothing is read from the state after a budget. `Run.scaled` and
  `Run.rescaled` say the same of the scale, which these drivers stage and take back themselves.

The histories of the drivers give such a run: `Backend/Wayland/Presented`, `Backend/Win/Presented` and
`Backend/Mac/Presented`. -/

namespace LeanGtk.Runtime.Native
open Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What one budget of a driver gets. -/
inductive Feed (μ ρ : Type) where
  /-- An ordinary input of the runtime. -/
  | input (i : HostInput μ ρ)
  /-- Native events that belong together. They are routed at one time. -/
  | group (raw : List RawEvent)
  /-- The pointing device is gone. The validator makes up what is missing. -/
  | lost

/-- The input that the update sees. A group and a loss are routed before it. -/
def Feed.host : Feed μ ρ → HostInput μ ρ
  | .input i => i
  | _ => .pump

/-- A result of the router, handed to the runtime. -/
def handed (s : State σ μ lim) (r : Route.Output μ lim SecureAction.State) : Host.Output μ lim :=
  {Host.enqueueTransactions {s.dispatchHost with route := r.state} r.emissions with
    events := r.events,errors := r.errors
    refused := r.errors.filter (· == .secretRefused)}

/-- What the router makes of a feed. -/
def Feed.incoming (p : Program σ μ ε ρ) (s : State σ μ lim) : Feed μ ρ → Host.Output μ lim
  | .input i => receiveInput p s i
  | .group raw => handed s (Route.batch (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      s.dispatchHost.clock.now raw)
  | .lost => handed s (Route.cancelPointer (Host.routing s.cfg.host s.subscriptions)
      s.dispatchHost.route s.dispatchHost.clock.now)

/-- One real budget. For an ordinary input this is `Runtime.stepWith`. -/
def Feed.run (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (f : Feed μ ρ) : State σ μ lim × HostOutput μ ε :=
  let incoming := f.incoming p s
  let w := update mode p s incoming cs f.host
  finish incoming w (publish mode p incoming w)

/-- An ordinary input is an ordinary step. -/
theorem Feed.run_input (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (i : HostInput μ ρ) : (Feed.input i).run mode p s cs = stepWith mode p s i cs := rfl

/-- A budget keeps the policy of its window. -/
theorem Feed.run_host (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (f : Feed μ ρ) : (f.run mode p s cs).1.cfg.host = s.cfg.host :=
  (publish_watch mode p (f.incoming p s) (update mode p s (f.incoming p s) cs f.host)).1.trans
    (update_host mode p s _ cs f.host .grid)

/-- The host of a window just before a budget tries its commands: after the input and the messages. -/
def Feed.ready (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ) : Host.State μ lim :=
  (Host.drain (f.incoming p s).state).state

/-- The tables of tasks, effects and timers just after a budget has tried its commands. -/
def Feed.tables (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (f : Feed μ ρ) : Commands.State μ lim := (update mode p s (f.incoming p s) cs f.host).issued.state

/-- Every budget of a driver is balanced (`Runtime.Balanced`). -/
theorem Feed.run_balanced (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (f : Feed μ ρ) : Balanced cs (f.run mode p s cs).2 := finish_balanced mode p s (f.incoming p s) cs f.host

/-- The commands that a budget adds behind those that wait: the texts of fields and what `update` returns. -/
def Feed.fresh (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ) : List (Cmd μ ε) :=
  (update mode p s (f.incoming p s) [] f.host).issued.commands

/-- What a budget does with the queue, if `old` waited before it and `new` waits after it. What waited is
tried again in order, and then the new commands. `new` is the end of that. Its first command found its table
full. If the first command of `old` had a place, at least one command was decided. -/
def Feed.Moves (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (old new : List (Cmd μ ε)) : Prop :=
  let host := f.ready p s
  let now := host.route.activation.now
  new <:+ old ++ f.fresh mode p s ∧
  (∀ c, new.head? = some c → Commands.Full now (f.tables mode p s old) c) ∧
  ∀ c, old.head? = some c → ¬ Commands.Full now host.commands c →
    new.length < old.length + (f.fresh mode p s).length

/-- Every budget of a driver moves the queue in this way. -/
theorem Feed.run_progress (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (f : Feed μ ρ) : f.Moves mode p s cs (f.run mode p s cs).2.retryCommands := by
  obtain ⟨fresh,run⟩ : ∃ fresh, ∀ cs : List (Cmd μ ε), (update mode p s (f.incoming p s) cs f.host).issued =
      Commands.run (f.ready p s).route.activation (f.ready p s).route.session (f.ready p s).commands
        (cs ++ fresh) := ⟨_,fun _ => rfl⟩
  have made : f.fresh mode p s = fresh := by
    unfold Feed.fresh
    rw [run]
    exact (Commands.transcript ..).1
  have issued := made.symm ▸ run cs
  have h := Commands.run_progress (f.ready p s).route.activation (f.ready p s).route.session none
    (f.ready p s).commands (cs ++ f.fresh mode p s)
  refine ⟨?_,?_,fun c head room => ?_⟩
  · show (update mode p s (f.incoming p s) cs f.host).issued.retry <:+ _
    rw [issued]; exact h.1
  · show ∀ c, (update mode p s (f.incoming p s) cs f.host).issued.retry.head? = some c → _
    unfold Feed.tables
    rw [issued]; exact h.2.1
  · show (update mode p s (f.incoming p s) cs f.host).issued.retry.length < _
    rw [issued,← List.length_append]
    exact h.2.2 c (by rw [List.head?_append,head]; rfl) room

/-- A budget with room is allowed. The commands that waited and the new ones are together below `commands`,
which leaves a place for the paste of a text field, and their text, the user activations, the messages that find
no room in the queue and the subscriptions are within their limits. -/
theorem Feed.run_room (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (f : Feed μ ρ) (count : cs.length + (f.fresh mode p s).length < lim.commands)
    (bytes : ((cs ++ f.fresh mode p s).map Commands.bytes).sum ≤ lim.commandBytes)
    (activations : (f.run mode p s cs).1.host.route.activation.size ≤ lim.activations)
    (messages : (f.run mode p s cs).2.retry.length ≤ lim.nodes)
    (subscriptions : Sub.total (f.run mode p s cs).1.subscriptions ≤ lim.nodes)
    (w : Weight (f.run mode p s cs).2.retryCommands := .count _) :
    allow (f.run mode p s cs).1 (f.run mode p s cs).2 w = .ok () := by
  let issued := (update mode p s (f.incoming p s) cs f.host).issued
  have all : issued.records.map Commands.Receipt.command ++ issued.retry = cs ++ f.fresh mode p s := by
    refine (Commands.transcript ..).1.trans (congrArg (cs ++ ·) ?_)
    exact (Commands.transcript ..).1.symm
  obtain ⟨retry,records,_⟩ := finish_receipts mode p s (f.incoming p s) cs f.host
  change (f.run mode p s cs).2.retryCommands = issued.retry at retry
  have total := congrArg List.length all
  have text := congrArg (fun cs => (cs.map Commands.bytes).sum) all
  simp only [List.length_append,List.length_map,List.map_append,List.sum_append,List.map_map] at total text bytes
  have one (o : Option Nat) (b : Bool) : ((if b then o.toList else []).map (Commands.Receipt.paste (μ := μ)
      (ε := ε))).length ≤ 1 := by cases o <;> cases b <;> simp
  have none (o : Option Nat) (b : Bool) : (((if b then o.toList else []).map (Commands.Receipt.paste (μ := μ)
      (ε := ε))).map fun r => Commands.bytes r.command).sum = 0 := by
    cases o <;> cases b <;> simp [Commands.Receipt.paste,Commands.bytes]
  obtain ⟨extra,records,few,silent⟩ : ∃ extra, (f.run mode p s cs).2.records = issued.records ++ extra ∧
      extra.length ≤ 1 ∧ (extra.map fun r => Commands.bytes r.command).sum = 0 :=
    ⟨_,records,one _ _,none _ _⟩
  refine (allow_iff ..).mpr ⟨?_,?_,activations,messages,subscriptions⟩
  · rw [retry,records,List.length_append]
    omega
  · rw [retry,records,List.map_append,List.sum_append,silent]
    simp only [Function.comp_def] at text
    omega

/-- The events that the validator accepts or makes up for a feed. -/
def Feed.events (s : State σ μ lim) : Feed μ ρ → List Event
  | .input i => History.inputEvents s i
  | .group raw => (Validator.run lim s.host.route.stream raw).events
  | .lost => Validator.repairs lim s.host.route.stream

/-- What the monitor of protected actions must hear of a feed: each accepted event of the pointer, in
order, at the clock of the window. -/
def Feed.notices (s : State σ μ lim) (f : Feed μ ρ) : List (Notice μ lim) :=
  (f.events s).filterMap (Notice.ofEvent s.host.clock.now)

/-- What a feed gives to the targets of the pointer. -/
def Feed.sent (s : State σ μ lim) : Feed μ ρ → List (Grab.Delivery μ lim)
  | .input i => inputSent s i
  | .group raw => Route.batchSent (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      s.host.clock.now raw
  | .lost => Route.lostSent (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      s.host.clock.now

/-- Both sides of one budget of a driver. `restarted` says that the driver started the monitor of protected
actions anew just before it, because it had skipped samples or a press was made too early. -/
structure Entry (σ μ ε ρ : Type) (lim : Limits) where
  /-- The driver started the monitor anew before this budget. -/
  restarted : Bool := false
  /-- The stamp of the display that the driver had beside the events, if the events themselves have none. -/
  stamp : Option UInt32 := none
  /-- The state that the budget got, after every change of the driver. -/
  prior : State σ μ lim
  /-- What the budget got. -/
  feed : Feed μ ρ
  /-- The commands that were waiting. -/
  commands : List (Cmd μ ε)
  /-- The state that the budget returned. -/
  result : State σ μ lim
  /-- The report of the budget. -/
  output : HostOutput μ ε

/-- The entry is a real budget of this program. -/
def Entry.Actual (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim) : Prop :=
  e.feed.run mode p e.prior e.commands = (e.result,e.output)

/-- What a driver may do to the runtime between two budgets. Geometry, focus, waiting messages, the menu and
the activation ledger are free. -/
structure Between (restarted : Bool) (s t : State σ μ lim) : Prop where
  /-- The same tree with the same lifetimes is presented. -/
  shows : Route.Shows t.host.route s.host.route
  /-- The monitor keeps its state, or it starts anew. -/
  gate : t.host.route.gate = if restarted then {} else s.host.route.gate
  /-- The pointer stays where it was. -/
  pointer : t.host.route.pointer = s.host.route.pointer
  /-- The same view holds the pointer. A driver may mark a press as too long, by the stamps that it has beside the events. -/
  grab : ∃ late, t.host.route.grab = Grab.spend late s.host.route.grab
  /-- The approved press of a protected holder is the same. -/
  oath : t.host.route.oath = s.host.route.oath
  /-- The same buttons are held. -/
  held : t.host.route.stream.held = s.host.route.stream.held
  /-- No time passes. -/
  clock : t.host.clock = s.host.clock
  /-- The ledger stays at the time of the window. -/
  sync : s.host.route.activation.now = s.host.clock.now → t.host.route.activation.now = t.host.clock.now
  /-- The same views take input. -/
  accept : t.cfg.host.routing.accept = s.cfg.host.routing.accept
  /-- The same views are protected. -/
  secure : t.cfg.host.routing.secure = s.cfg.host.routing.secure
  /-- Only a budget ends the window. -/
  closed : t.closed = s.closed
  /-- The same field paste waits. -/
  paste : t.paste = s.paste
  /-- What the window keeps for its next frame stays within the limits. -/
  stored : s.Stored → t.Stored

/-- A driver may do nothing. -/
theorem Between.refl (s : State σ μ lim) : Between false s s :=
  ⟨.refl _,rfl,rfl,⟨false,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,id⟩

/-- The router holds the pointer for the same view and button as before, at the same place in the tree. -/
theorem Between.kept {restarted : Bool} {s t : State σ μ lim} (h : Between restarted s t) {g : Grab.Held μ lim}
    (held : t.host.route.grab = some g) :
    ∃ k, s.host.route.grab = some k ∧ g.button = k.button ∧ g.recipient.target = k.recipient.target :=
  have ⟨_,same⟩ := h.grab
  (Grab.spend_held (same.symm.trans held)).1

/-- What is known of the hold is the same. -/
theorem Between.hold {restarted : Bool} {s t : State σ μ lim} (h : Between restarted s t) :
    t.host.route.hold = s.host.route.hold := by
  obtain ⟨late,same⟩ := h.grab
  unfold Route.State.hold Route.State.pressed
  rw [h.oath,same,Grab.token_spend]
  cases late <;> cases s.host.route.grab <;> rfl

/-- Two changes without a new start are one, also before a third one with it. -/
theorem Between.trans {restarted : Bool} {s t u : State σ μ lim} (h : Between false s t)
    (k : Between restarted t u) : Between restarted s u :=
  ⟨⟨k.shows.1.trans h.shows.1,k.shows.2.trans h.shows.2⟩,
    k.gate.trans (by cases restarted; exact h.gate; rfl),k.pointer.trans h.pointer,
    (by
      obtain ⟨a,x⟩ := h.grab
      obtain ⟨b,y⟩ := k.grab
      refine ⟨a || b,y.trans ?_⟩
      rw [x]
      cases a <;> cases b <;> cases s.host.route.grab <;> rfl),k.oath.trans h.oath,k.held.trans h.held,k.clock.trans h.clock,
    fun now => k.sync (h.sync now),k.accept.trans h.accept,
    k.secure.trans h.secure,k.closed.trans h.closed,k.paste.trans h.paste,k.stored ∘ h.stored⟩

/-- The same scale, and the same one is staged. -/
def Unscaled (s t : State σ μ lim) : Prop :=
  t.cfg.context.scale = s.cfg.context.scale ∧ t.beforeScale = s.beforeScale

/-- What a driver does to the scale before a budget. `Option Scale` is the scale that it saved for the case
that the view with the new one cannot be shown. A resize brings a new scale on both sides, because native
positions are logical points: the publisher then sees a change with the ratio one. -/
inductive Stages (s t : State σ μ lim) : Option Scale → Option Scale → Prop where
  /-- Nothing. -/
  | same {saved} : Unscaled s t → Stages s t saved saved
  /-- A resize. The scale may be the old one. -/
  | resize : t.beforeScale =
      (if s.cfg.context.scale == t.cfg.context.scale then none else some t.cfg.context) →
      Stages s t none (some s.cfg.context.scale)

/-- What a driver does to the scale after a budget. A published view keeps the new scale. If there was none
and the input has no more budgets, the driver takes the saved scale back. -/
inductive Stores (r : State σ μ lim) (out : HostOutput μ ε) (t : State σ μ lim) :
    Option Scale → Option Scale → Prop where
  /-- The view was published, or the window has ended. -/
  | settled {saved} : (out.published || r.closed) = true → Unscaled r t → Stores r out t saved none
  /-- Nothing was staged. -/
  | plain : Unscaled r t → Stores r out t none none
  /-- The view could not be shown, and nothing else waits. -/
  | back {old} : (out.published || r.closed) = false → continuation (ρ := Unit) r out = none →
      t.cfg.context.scale = old → t.beforeScale = none → Stores r out t (some old) none
  /-- The same input has another budget. -/
  | waits {old} : (out.published || r.closed) = false → continuation (ρ := Unit) r out ≠ none →
      Unscaled r t → Stores r out t (some old) (some old)

/-- Whether an input has more budgets does not depend on the type of the results of tasks. -/
theorem continuation_any (rt : State σ μ lim) (last : HostOutput μ ε) :
    (continuation (ρ := ρ) rt last).isNone = (continuation (ρ := Unit) rt last).isNone := by
  unfold continuation
  repeat' split
  all_goals rfl

/-- What all three drivers do after a budget with the geometry that they saved. -/
def restore (saved : Option (Snapshot.Context lim × Presentation.Target)) (rt : State σ μ lim)
    (out : HostOutput μ ε) : State σ μ lim × Option (Snapshot.Context lim × Presentation.Target) :=
  match (if out.published || rt.closed then none else saved) with
  | some (ctx,target) =>
    if (continuation (ρ := Unit) rt out).isNone then
      ({rt with cfg.context := ctx,cfg.target := target,beforeScale := none},none)
    else (rt,some (ctx,target))
  | none => (rt,none)

/-- Without saved geometry nothing changes. -/
theorem restore_none (rt : State σ μ lim) (out : HostOutput μ ε) : restore none rt out = (rt,none) := by
  unfold restore; rw [ite_self]

/-- That is one of the ways of `Stores`, and something stays saved only while the input has more budgets. -/
theorem restore_stores (saved : Option (Snapshot.Context lim × Presentation.Target)) (rt : State σ μ lim)
    (out : HostOutput μ ε) :
    let r := restore saved rt out
    Between false rt r.1 ∧ Stores rt out r.1 (saved.map (·.1.scale)) (r.2.map (·.1.scale)) ∧
      (r.2.isSome = true → continuation (ρ := Unit) r.1 out ≠ none) := by
  have same : Unscaled rt rt := ⟨rfl,rfl⟩
  dsimp only
  unfold restore
  cases done : out.published || rt.closed with
  | true => exact ⟨.refl _,.settled done same,nofun⟩
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    cases saved with
    | none => exact ⟨.refl _,.plain same,nofun⟩
    | some x =>
      dsimp only
      split
      · rename_i idle
        exact ⟨⟨.refl _,rfl,rfl,⟨false,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,fun h => {h with}⟩,
          .back done (Option.isNone_iff_eq_none.mp idle) rfl rfl,nofun⟩
      · rename_i more
        have more : continuation (ρ := Unit) rt out ≠ none := fun no => more (by rw [no]; rfl)
        exact ⟨.refl _,.waits done more same,fun _ => more⟩

/-- What the driver told the monitor before the budget, and then the events of the feed. -/
def Entry.notices (e : Entry σ μ ε ρ lim) : List (Notice μ lim) :=
  (if e.restarted then [.restart] else []) ++ e.feed.notices e.prior

/-- The state that a budget hands to the publisher, after its messages and commands. -/
def published (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim) : State σ μ lim :=
  (update mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host).state

/-- What one budget did to the presentation, computed from the call and the state before it, and from the
report whether a view was published. -/
def Did (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim) : Outcome μ lim → Prop :=
  Delivered mode p (e.feed.incoming p e.prior).retry.isEmpty (published mode p e) e.output.published e.output.withdrawn

/-- The presentation after these budgets. It starts blank. -/
abbrev Last (mode : Mode μ) (p : Program σ μ ε ρ) :
    List (Entry σ μ ε ρ lim) → Screen μ lim → Prop :=
  Replay (Did mode p) Outcome.next .blank

/-- The replay has one result. -/
theorem Last.unique {mode : Mode μ} {p : Program σ μ ε ρ} {entries : List (Entry σ μ ε ρ lim)}
    {a b : Screen μ lim} (x : Last mode p entries a) (y : Last mode p entries b) : a = b :=
  Replay.unique (Did := Did mode p) (fun _ _ _ => Delivered.unique) x y

/-- The notices of one budget: a new start, the events, then what the turn did to the view. -/
def Noted (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim) (ns : List (Notice μ lim)) :
    Prop :=
  ∃ c, Did mode p e c ∧ ns = e.notices ++
    c.notices (published mode p e).host.clock.now (published mode p e).rescaling

/-- What the monitor of the window must have been told after these budgets. -/
abbrev Watched (mode : Mode μ) (p : Program σ μ ε ρ) (accept : Retained μ → Bool) :
    List (Entry σ μ ε ρ lim) → Watch μ lim → Prop :=
  Replay (Noted mode p) (Watch.next accept) {}

/-- The replay has one result. -/
theorem Watched.unique {mode : Mode μ} {p : Program σ μ ε ρ} {accept : Retained μ → Bool}
    {entries : List (Entry σ μ ε ρ lim)} {a b : Watch μ lim} (x : Watched mode p accept entries a)
    (y : Watched mode p accept entries b) : a = b := by
  refine Replay.unique (Did := Noted mode p) ?_ x y
  rintro _ _ _ ⟨c,did,rfl⟩ ⟨d,did',rfl⟩
  rw [Delivered.unique did did']

/-- What one budget gave to the targets of the pointer. -/
def Dealt (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim)
    (ds : List (Grab.Delivery μ lim)) : Prop :=
  ∃ c, Did mode p e c ∧ ds = e.feed.sent e.prior ++ c.sent (published mode p e)

/-- Everything that these budgets gave, in order. -/
abbrev Trace (mode : Mode μ) (p : Program σ μ ε ρ) :
    List (Entry σ μ ε ρ lim) → List (Grab.Delivery μ lim) → Prop :=
  Replay (Dealt mode p) (fun ds all => all ++ ds) []

/-- The budgets have one trace. -/
theorem Trace.unique {mode : Mode μ} {p : Program σ μ ε ρ} {entries : List (Entry σ μ ε ρ lim)}
    {xs ys : List (Grab.Delivery μ lim)} (x : Trace mode p entries xs) (y : Trace mode p entries ys) :
    xs = ys := by
  refine Replay.unique (Did := Dealt mode p) ?_ x y
  rintro _ _ _ ⟨c,did,rfl⟩ ⟨d,did',rfl⟩
  rw [Delivered.unique did did']

private theorem notices_moved (s : State σ μ lim) (f : Feed μ ρ) :
    ∀ n ∈ f.notices s, n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
  intro n mem
  obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨at',_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact .inr ⟨_,at',_,rfl⟩

private theorem entry_moved (e : Entry σ μ ε ρ lim) :
    ∀ n ∈ e.notices, n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
  intro n mem
  rcases List.mem_append.mp mem with start | moved
  · split at start
    · exact .inl (List.mem_singleton.mp start)
    · cases start
  · exact notices_moved _ _ n moved

/-- Its screen is the last published view, and each sample shows a view that was the last one once. -/
theorem Watched.last {mode : Mode μ} {p : Program σ μ ε ρ} {accept : Retained μ → Bool}
    {entries : List (Entry σ μ ε ρ lim)} {a : Watch μ lim} (h : Watched mode p accept entries a) :
    Last mode p entries a.screen ∧ a.Traced (Last mode p) accept entries := by
  induction h with
  | nil => exact ⟨.nil,fun _ mem => (List.not_mem_nil mem).elim⟩
  | @snoc es e a ns _ noted ih =>
    obtain ⟨c,did,rfl⟩ := noted
    have next : Last mode p (es ++ [e]) (c.next a.screen) := ih.1.snoc did
    refine ⟨?_,ih.2.snoc ih.1 _ (entry_moved e) c next _ _⟩
    rw [Watch.next_append,Watch.next_outcome,Watch.next_moved _ _ _ (entry_moved e)]
    exact next

/-! ## One budget from any state -/

private theorem incoming_shows (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ) :
    Route.Shows (f.incoming p s).state.route s.host.route := by
  cases f with
  | input i => exact (receiveInput_shows p s i).1
  | group raw => exact Route.batch_shows _ s.dispatchHost.route _ raw
  | lost => exact Route.cancelPointer_shows _ s.dispatchHost.route _

/-- One budget from any state with a known presentation. -/
theorem feed_presented (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (cs : List (Cmd μ ε)) (restarted : Bool) (stamp : Option UInt32) {a : Screen μ lim} (prior : a.Holds s.host.route) :
    let r := f.run mode p s cs
    ∃ c, Did mode p ⟨restarted,stamp,s,f,cs,r.1,r.2⟩ c ∧ (c.next a).Holds r.1.host.route :=
  turn_presented mode p s _ cs f.host prior (incoming_shows p s f)

private theorem cancel_now (s : State σ μ lim) (h : s.host.route.activation.now = s.host.clock.now) :
    (Route.cancelPointer (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      s.dispatchHost.clock.now).state.activation.now = s.host.clock.now := by
  rw [(Route.cancelPointer_state _ _ _).2.2]
  have all (es : List Event) (r : Activation.State) :
      (es.foldl (fun a e => (a.observe e).1) r).now = r.now := by
    induction es generalizing r with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons,ih,Activation.State.observe]
      split <;> rfl
  rw [all]
  exact tick_now _ _ h

private theorem feed_input (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (cs : List (Cmd μ ε)) {host : Host.Config μ lim} {a : Watch μ lim} (h : a.Holds host s) :
    (a.next host.routing.accept (f.notices s)).Holds host
      (update mode p s (f.incoming p s) cs f.host).state := by
  cases f with
  | input i => exact h.input p i rfl rfl (update_host mode p s _ cs i .grid)
  | group raw =>
    refine h.moves _ (Route.batch_shows _ s.dispatchHost.route _ raw)
      (Route.batch_watch _ s.dispatchHost.route _ raw) ?_ (update_host mode p s _ cs .pump .grid)
      (Route.batch_hold _ s.dispatchHost.route _ raw) rfl
    exact (Route.batch_now _ s.dispatchHost.route _ raw).trans (tick_now _ _ h.2.2.1)
  | lost =>
    exact h.moves _ (Route.cancelPointer_shows _ s.dispatchHost.route _)
      (Route.cancelPointer_watch _ s.dispatchHost.route _) (cancel_now s h.2.2.1)
      (update_host mode p s _ cs .pump .grid) (Route.cancelPointer_hold _ s.dispatchHost.route _) rfl

/-- One budget from any state that the notices describe. A new start before it is already done. -/
theorem feed_watched (mode : Mode μ) (p : Program σ μ ε ρ) (host : Host.Config μ lim)
    (s : State σ μ lim) (f : Feed μ ρ) (cs : List (Cmd μ ε)) {a : Watch μ lim} (prior : a.Holds host s) :
    let r := f.run mode p s cs
    ∀ restarted stamp c, Did mode p ⟨restarted,stamp,s,f,cs,r.1,r.2⟩ c →
      let mid := published mode p ⟨restarted,stamp,s,f,cs,r.1,r.2⟩
      (a.next host.routing.accept (f.notices s ++ c.notices mid.host.clock.now mid.rescaling)).Holds
        host r.1 := by
  intro r restarted stamp c did mid
  let incoming := f.incoming p s
  let w := update mode p s incoming cs f.host
  have fed := feed_input mode p s f cs prior
  obtain ⟨c',did',holds⟩ := feed_presented mode p s f cs restarted stamp prior.1
  cases did.unique did'
  rw [Watch.next_append]
  have still := Watch.next_moved host.routing.accept _ a (notices_moved (lim := lim) s f)
  have ledger := publish_activation mode p incoming w
  refine fed.published (publish_watch mode p incoming w) c (by rw [still]; exact holds) ?_ ledger.1
    did.cases.1 did.cases.2
  rw [ledger.1,ledger.2]
  split
  · exact tick_now _ _ fed.2.2.1
  · exact fed.2.2.1

private theorem incoming_anchored (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (h : s.host.route.Anchored) : (f.incoming p s).state.route.Anchored := by
  cases f with
  | input i => exact Host.input_anchored _ _ _ s.dispatchHost (s.heed i) h
  | group raw => exact Route.batch_anchored _ s.dispatchHost.route _ raw h
  | lost => exact Route.cancelPointer_anchored _ s.dispatchHost.route _ h

private theorem incoming_sent (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (h : s.host.route.Anchored) : Grab.Paired (Grab.token s.host.route.grab) (f.sent s)
      (Grab.token (f.incoming p s).state.route.grab) := by
  cases f with
  | input i => exact receiveInput_sent p s i h
  | group raw => exact Route.batch_sent _ s.dispatchHost.route _ raw h
  | lost => exact Route.cancelPointer_sent _ s.dispatchHost.route _ h

private theorem incoming_pressed (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (h : s.host.route.Anchored) (pressed : s.host.route.Pressed) :
    (f.incoming p s).state.route.Pressed := by
  cases f with
  | input i => exact receiveInput_pressed p s i h pressed
  | group raw => exact Route.batch_pressed _ s.dispatchHost.route _ raw h pressed
  | lost =>
    intro g held
    have none := Route.cancelPointer_none (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      s.dispatchHost.clock.now h pressed
    exact absurd (none.symm.trans held) (Option.some_ne_none _).symm

/-- One budget keeps the button of the holder among those that the validator counts as held. -/
theorem feed_pressed (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (cs : List (Cmd μ ε)) (h : s.host.route.Anchored) (pressed : s.host.route.Pressed) :
    (f.run mode p s cs).1.host.route.Pressed :=
  publish_pressed mode p (f.incoming p s) (update mode p s (f.incoming p s) cs f.host)
    (incoming_anchored p s f h) (incoming_pressed p s f h pressed)

/-- One budget from any state with a known screen and a known trace. -/
theorem feed_dealt (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ)
    (cs : List (Cmd μ ε)) (restarted : Bool) (stamp : Option UInt32) {a : Screen μ lim} (screen : a.Holds s.host.route)
    {all : List (Grab.Delivery μ lim)} (prior : Holding all s) :
    let r := f.run mode p s cs
    ∃ ds, Dealt mode p ⟨restarted,stamp,s,f,cs,r.1,r.2⟩ ds ∧ Holding (all ++ ds) r.1 := by
  intro r
  let incoming := f.incoming p s
  let w := update mode p s incoming cs f.host
  have fed : Holding (all ++ f.sent s) w.state :=
    ⟨incoming_anchored p s f prior.1,prior.2.append (incoming_sent p s f prior.1)⟩
  obtain ⟨c,did,holds⟩ := feed_presented mode p s f cs restarted stamp screen
  refine ⟨_,⟨c,did,rfl⟩,?_⟩
  rw [← List.append_assoc]
  exact fed.published (publish_settles mode p incoming w fed.1)
    (publish_anchored mode p incoming w (.inr fed.1)) c holds did.cases.1 did.cases.2

/-! ## Changes of the driver -/

/-- A change of the driver leaves the presentation. -/
theorem Between.presented {restarted : Bool} {s t : State σ μ lim} (h : Between restarted s t)
    {a : Screen μ lim} (prior : a.Holds s.host.route) : a.Holds t.host.route := prior.keep h.shows

/-- It tells the monitor nothing, or that it starts anew. -/
theorem Between.watched {restarted : Bool} {s t : State σ μ lim} (h : Between restarted s t)
    {a : Watch μ lim} (prior : a.Holds s.cfg.host s) :
    (a.next s.cfg.host.routing.accept (if restarted then [.restart] else [])).Holds t.cfg.host t := by
  have pointer := h.pointer.trans (congrArg Prod.snd prior.2.1)
  have gate := h.gate
  have now := h.sync prior.2.2.1
  have guards := (prior.2.2.2.2.same (q := t.host.route)
    h.hold
    (now.trans ((congrArg (·.now) h.clock).trans prior.2.2.1.symm))).hosted h.secure
  cases restarted with
  | false =>
    exact ⟨h.presented prior.1,Prod.ext (gate.trans (congrArg Prod.fst prior.2.1)) pointer,
      now,rfl,guards⟩
  | true =>
    refine ⟨h.presented prior.1,Prod.ext (gate.trans ?_) pointer,now,rfl,guards.restart _⟩
    exact (List.foldl_append (f := SecureAction.Observation.next) (b := {}) (l := a.seen)
      (l' := [.reset])).symm

/-- It gives nobody the pointer and takes it from nobody. -/
theorem Between.holding {restarted : Bool} {s t : State σ μ lim} (h : Between restarted s t)
    {all : List (Grab.Delivery μ lim)} (prior : Holding all s) : Holding all t := by
  refine ⟨fun x held => ?_,by rw [show Grab.token _ = _ from congrArg (·.1.1) h.hold]; exact prior.2⟩
  obtain ⟨k,here,_,same⟩ := h.kept held
  obtain ⟨root,shown,path⟩ := prior.1 k here
  rw [← same] at path
  exact ⟨root,h.shows.1.trans shown,path⟩

/-- It leaves the held buttons. -/
theorem Between.pressed {restarted : Bool} {s t : State σ μ lim} (h : Between restarted s t)
    (prior : s.host.route.Pressed) : t.host.route.Pressed := fun g held => by
  obtain ⟨k,here,same,_⟩ := h.kept held
  rw [h.held,same]; exact prior k here

/-! ## The scale -/

/-- The scale that is on the screen, against the stored one and the saved one. -/
structure Staged (s : State σ μ lim) (saved : Option Scale) (screen : Screen μ lim) : Prop where
  /-- A staged change has the new scale on both sides. -/
  own : ∀ c, s.beforeScale = some c → c.scale = s.cfg.context.scale
  /-- A window that has ended shows nothing. -/
  over : s.closed = true → screen.last? = none
  /-- With a view on the screen a change is staged exactly if the saved scale is another one. -/
  change : s.closed = false → screen.last?.isSome = true →
    (s.beforeScale.isSome = true ↔ ∃ old, saved = some old ∧ old ≠ s.cfg.context.scale)
  /-- The view on the screen was drawn at the saved scale, or at the stored one if none is saved. -/
  seen : ∀ v, screen.last? = some v → v.scale = saved.getD s.cfg.context.scale

-- `nofun` looks into the whole context here.
private theorem no_context {scale : Scale} :
    ∀ c : Snapshot.Context lim, none = some c → c.scale = scale := fun _ eq => absurd eq.symm (Option.some_ne_none _)

private theorem no_view {scale : Scale} : ∀ v : Presented.View μ lim,
    (Screen.blank : Screen μ lim).last? = some v → v.scale = scale := fun _ eq => absurd eq.symm (Option.some_ne_none _)

private theorem Staged.stages {s t : State σ μ lim} {saved mid : Option Scale} {screen : Screen μ lim}
    (h : Staged s saved screen) (closed : t.closed = s.closed) (change : Stages s t saved mid) :
    Staged t mid screen := by
  cases change with
  | same eq =>
    obtain ⟨scale,before⟩ := eq
    refine ⟨?_,?_,?_,?_⟩
    · rw [before,scale]; exact h.own
    · rw [closed]; exact h.over
    · rw [closed,before,scale]; exact h.change
    · rw [scale]; exact h.seen
  | resize before =>
    refine ⟨?_,by rw [closed]; exact h.over,?_,fun v shown => h.seen v shown⟩
    · intro c eq
      rw [before] at eq
      split at eq
      · cases eq
      · cases eq; rfl
    · intro _ _
      rw [before]
      by_cases same : s.cfg.context.scale = t.cfg.context.scale
      · simp [same]
      · simp [same]

/-- What one budget may do to the scale, without the budget. -/
private structure Moves (s r : State σ μ lim) (out : HostOutput μ ε) (c : Outcome μ lim) : Prop where
  scale : r.cfg.context.scale = s.cfg.context.scale
  shown : out.published = true → r.beforeScale = none ∧ r.closed = false ∧
    ∃ x, c = .drawn x ∧ x.scale = s.cfg.context.scale
  hidden : out.published = false → (∀ a v, (c.next a).last? = some v → a.last? = some v) ∧
    (r.closed = true → s.closed = true ∨ ∀ a, (c.next a).last? = none) ∧
    (r.closed = false → s.closed = false ∧ (r.beforeScale = s.beforeScale ∨
      r.beforeScale = none ∧ (continuation (ρ := Unit) r out = none ∨ ∀ a, (c.next a).last? = none))) ∧
    (r.beforeScale = s.beforeScale ∨ r.beforeScale = none)

private theorem budget_moves {mode : Mode μ} {p : Program σ μ ε ρ} {e : Entry σ μ ε ρ lim}
    (staged : ∀ c, e.prior.beforeScale = some c → c.scale = e.prior.cfg.context.scale)
    (actual : e.Actual mode p) (other : ∀ value, e.feed ≠ .input (.scale value)) {c : Outcome μ lim}
    (did : Did mode p e c) : Moves e.prior e.result e.output c := by
  have plain : ∀ value, e.feed.host ≠ .scale value := by
    intro value eq
    have other := other value
    cases f : e.feed with
    | input i => rw [f] at eq other; exact other (congrArg Feed.input eq)
    | _ => rw [f] at eq; cases eq
  obtain ⟨scale,before,open'⟩ := update_staged mode p e.prior (e.feed.incoming p e.prior) e.commands
    e.feed.host .grid plain
  have own : ∀ c, (published mode p e).beforeScale = some c →
      c.scale = (published mode p e).cfg.context.scale := by
    intro c eq
    rw [show (published mode p e).beforeScale = _ from before] at eq
    exact (staged c eq).trans scale.symm
  obtain ⟨kept,cases'⟩ := publish_staged mode p (e.feed.incoming p e.prior)
    (update mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host) own
  have first := congrArg Prod.fst actual
  have second := congrArg Prod.snd actual
  unfold Did at did
  -- From here on only a few facts of the budget count.
  have made : ∀ x, c = .drawn x → x.scale = e.prior.cfg.context.scale := by
    intro x eq
    subst eq
    cases did with
    | drawn _ made => obtain ⟨_,_,_,_,rfl⟩ := made; exact scale
  have parts := did.cases
  change (update mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host).state.beforeScale =
    e.prior.beforeScale at before
  rw [before] at cases'
  rw [open',show (update mode p e.prior (e.feed.incoming p e.prior) e.commands
    e.feed.host).state.ending = (published mode p e).ending from rfl] at cases'
  replace kept := kept.trans scale
  dsimp only at first second kept
  unfold Feed.run finish at first second
  dsimp only at first second
  revert kept cases' first second
  generalize publish mode p (e.feed.incoming p e.prior)
    (update mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host) = post
  intro cases' first second kept
  have rs : e.result.cfg = post.state.cfg := by rw [← first]
  have rb : e.result.beforeScale = post.state.beforeScale := by rw [← first]
  have rc : e.result.closed = post.state.closed := by rw [← first]
  have rq : e.result.host.queue = post.state.host.queue := by rw [← first]
  have op : e.output.published = post.published := by rw [← second]
  have ot : e.output.retry = post.retry := by rw [← second]
  have ow : e.output.withdrawn = post.withdrawn := by rw [← second]
  clear first second
  refine ⟨by rw [rs]; exact kept,?_,?_⟩
  · intro yes
    rw [← op,yes] at cases'
    obtain ⟨x,eq⟩ := parts.1 yes
    exact ⟨rb.trans cases'.1,rc.trans cases'.2,x,eq,made x eq⟩
  · intro no
    rw [← op,no] at cases'
    simp only [Bool.false_eq_true,↓reduceIte] at cases'
    have which := parts.2 no
    refine ⟨?_,?_,?_,?_⟩
    · intro a v look
      rw [which] at look
      unfold Outcome.quiet at look
      repeat' split at look
      · cases look
      · cases look
      · exact look
    · intro ends
      rcases cases' with ⟨_,same⟩ | ⟨_,⟨ending,_⟩ | ⟨_,same⟩⟩
      · exact .inl (same.symm.trans (rc.symm.trans ends))
      · exact .inr fun a => by rw [which,Outcome.quiet,ite_eq_left ending]; rfl
      · exact .inl (same.symm.trans (rc.symm.trans ends))
    · intro live
      rcases cases' with ⟨same,eq⟩ | ⟨none,⟨_,ends⟩ | ⟨rest,eq⟩⟩
      · exact ⟨eq.symm.trans (rc.symm.trans live),.inl (rb.trans same)⟩
      · exact absurd (ends.symm.trans (rc.symm.trans live)) Bool.noConfusion
      · refine ⟨eq.symm.trans (rc.symm.trans live),.inr ⟨rb.trans none,?_⟩⟩
        cases gone : post.withdrawn with
        | false =>
          obtain ⟨a,b⟩ := rest gone
          exact .inl (by simp [continuation,ot,rq,a,b,live])
        | true =>
          refine .inr fun a => ?_
          rw [which,ow,gone,Outcome.quiet]
          split <;> rfl
    · rcases cases' with ⟨same,_⟩ | ⟨none,_⟩
      · exact .inl (rb.trans same)
      · exact .inr (rb.trans none)

private theorem Staged.budget {s r t : State σ μ lim} {out : HostOutput μ ε}
    {saved next : Option Scale} {screen : Screen μ lim} {c : Outcome μ lim}
    (h : Staged s saved screen) (moves : Moves s r out c) (closed : t.closed = r.closed)
    (stores : Stores r out t saved next) : Staged t next (c.next screen) := by
  obtain ⟨rs,shown,hidden⟩ := moves
  cases pub : out.published with
  | true =>
    obtain ⟨none,live,x,rfl,drawn⟩ := shown pub
    have done (eq : Unscaled r t) : Staged t Option.none (Outcome.next (.drawn x) screen) := by
      refine ⟨by rw [eq.2,none]; exact no_context,
        by rw [closed,live]; exact fun h => absurd h Bool.noConfusion,fun _ _ => by rw [eq.2,none]; simp,?_⟩
      intro v look
      cases look
      exact drawn.trans (rs.symm.trans eq.1.symm)
    cases stores with
    | settled _ eq => exact done eq
    | plain eq => exact done eq
    | back no | waits no => simp [pub] at no
  | false =>
    obtain ⟨which,ends,lives,before⟩ := hidden pub
    have look : ∀ v, (c.next screen).last? = some v → screen.last? = some v := by
      exact which screen
    have over : r.closed = true → (c.next screen).last? = none := by
      intro done
      rcases ends done with was | gone
      · cases now : (c.next screen).last? with
        | none => rfl
        | some v => exact absurd ((look v now).symm.trans (h.over was)) nofun
      · exact gone _
    have still : (c.next screen).last?.isSome = true → screen.last?.isSome = true := by
      intro shown
      obtain ⟨v,now⟩ := Option.isSome_iff_exists.mp shown
      rw [look v now]; rfl
    have own : ∀ c, r.beforeScale = some c → c.scale = r.cfg.context.scale := by
      intro c eq
      rcases before with same | none
      · exact (h.own c (same.symm.trans eq)).trans rs.symm
      · rw [none] at eq; cases eq
    cases stores with
    | settled done eq =>
      have done : r.closed = true := by simpa [pub] using done
      refine ⟨by rw [eq.2,eq.1]; exact own,fun _ => over done,by rw [closed,done]; exact fun h => absurd h Bool.noConfusion,?_⟩
      intro v h; rw [over done] at h; cases h
    | plain eq =>
      refine ⟨by rw [eq.2,eq.1]; exact own,by rw [closed]; exact over,?_,?_⟩
      · intro live shown
        obtain ⟨was,same | ⟨none,_⟩⟩ := lives (closed.symm.trans live)
        · rw [eq.2,same,h.change was (still shown)]; simp
        · rw [eq.2,none]; simp
      · intro v h'
        rw [eq.1,rs]
        exact h.seen v (look v h')
    | back _ _ scale none =>
      refine ⟨by rw [none]; exact no_context,by rw [closed]; exact over,fun _ _ => by rw [none]; simp,?_⟩
      intro v h'
      rw [scale]
      exact h.seen v (look v h')
    | waits live more eq =>
      have live : r.closed = false := by simpa [pub] using live
      refine ⟨by rw [eq.2,eq.1]; exact own,by rw [closed]; exact over,?_,?_⟩
      · intro _ shown
        obtain ⟨was,same | ⟨_,stop | gone⟩⟩ := lives live
        · rw [eq.2,eq.1,rs,same]; exact h.change was (still shown)
        · exact absurd stop more
        · rw [gone] at shown; cases shown
      · intro v h'
        exact h.seen v (look v h')

/-! ## Whole runs -/

/-- Real budgets joined by changes of the driver, from the real initial state of the window. The state is the
one that the driver has stored after them, and `saved` is the scale that it keeps for a view that fails. -/
inductive Run (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim) :
    State σ μ lim → Option Scale → List (Entry σ μ ε ρ lim) → Prop where
  /-- The first budget of `Runtime.startWith`. -/
  | start {e : Entry σ μ ε ρ lim} {t saved} : e.restarted = false →
      e.prior = History.seed cfg p.init.1 → e.feed = .input .pump → e.commands = p.init.2 →
      e.Actual mode p → Between false e.result t → Stores e.result e.output t none saved →
      Run mode p cfg t saved [e]
  /-- One more budget. The driver may stage a resize before it, and has no input with a scale. -/
  | step {s saved entries mid t next} {e : Entry σ μ ε ρ lim} : Run mode p cfg s saved entries →
      Between e.restarted s e.prior → Stages s e.prior saved mid →
      (∀ value, e.feed ≠ .input (.scale value)) → e.Actual mode p →
      Between false e.result t → Stores e.result e.output t mid next →
      Run mode p cfg t next (entries ++ [e])

variable {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim} {s : State σ μ lim}
  {saved : Option Scale} {entries : List (Entry σ μ ε ρ lim)}

/-- One budget keeps what the window stores within the limits. -/
theorem Feed.run_stored (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (cs : List (Cmd μ ε))
    (f : Feed μ ρ) (h : s.Stored) : (f.run mode p s cs).1.Stored :=
  have := publish_stored mode p (f.incoming p s) _ (update_stored mode p s (f.incoming p s) cs f.host .grid h)
  {this with}

/-- So does a whole run of a driver. -/
theorem Run.stored (run : Run mode p cfg s saved entries) : s.Stored := by
  induction run with
  | @start e _ _ _ prior _ _ actual between _ =>
    have h := e.feed.run_stored mode p e.prior e.commands (prior ▸ .blank rfl rfl rfl (.empty lim) rfl)
    rw [actual] at h
    exact between.stored h
  | @step _ _ _ _ _ _ e _ before _ _ actual between _ ih =>
    have h := e.feed.run_stored mode p e.prior e.commands (before.stored ih)
    rw [actual] at h
    exact between.stored h

/-- Everything that is known of a state after these budgets. -/
private structure Known (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim) (s : State σ μ lim)
    (saved : Option Scale) (entries : List (Entry σ μ ε ρ lim)) (a : Watch μ lim)
    (all : List (Grab.Delivery μ lim)) : Prop where
  watched : Watched mode p cfg.host.routing.accept entries a
  holds : a.Holds s.cfg.host s
  accept : s.cfg.host.routing.accept = cfg.host.routing.accept
  secure : s.cfg.host.routing.secure = cfg.host.routing.secure
  trace : Trace mode p entries all
  holding : Holding all s
  pressed : s.host.route.Pressed
  staged : Staged s saved a.screen

/-- What is known just before a budget, after a new start if there was one. -/
private structure Before (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (pre : List (Entry σ μ ε ρ lim)) (e : Entry σ μ ε ρ lim) (mid : Option Scale) (a : Watch μ lim)
    (all : List (Grab.Delivery μ lim)) : Prop where
  watched : Watched mode p cfg.host.routing.accept pre a
  holds : (a.next cfg.host.routing.accept (if e.restarted then [.restart] else [])).Holds
    e.prior.cfg.host e.prior
  accept : e.prior.cfg.host.routing.accept = cfg.host.routing.accept
  secure : e.prior.cfg.host.routing.secure = cfg.host.routing.secure
  trace : Trace mode p pre all
  holding : Holding all e.prior
  pressed : e.prior.host.route.Pressed
  staged : Staged e.prior mid a.screen
  other : ∀ value, e.feed ≠ .input (.scale value)
  actual : e.Actual mode p

private theorem seed_holds (cfg : Config μ lim) (model : σ) :
    (({} : Watch μ lim)).Holds cfg.host (History.seed cfg model) :=
  .blank rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem Before.first {e : Entry σ μ ε ρ lim} (fresh : e.restarted = false)
    (prior : e.prior = History.seed cfg p.init.1) (pump : e.feed = .input .pump)
    (actual : e.Actual mode p) : Before mode p cfg [] e none {} [] := by
  refine ⟨.nil,?_,by rw [prior]; rfl,by rw [prior]; rfl,.nil,?_,?_,?_,?_,actual⟩
  · rw [fresh,prior]; exact seed_holds cfg p.init.1
  · rw [prior]; exact ⟨fun _ held => (by cases held),.nil _⟩
  · rw [prior]; exact fun _ held => by cases held
  · rw [prior]; exact ⟨no_context,fun _ => rfl,by simp [History.seed],no_view⟩
  · rw [pump]; exact nofun

private theorem Known.before {a : Watch μ lim} {all : List (Grab.Delivery μ lim)}
    (known : Known mode p cfg s saved entries a all) {e : Entry σ μ ε ρ lim} {mid : Option Scale}
    (change : Between e.restarted s e.prior) (stages : Stages s e.prior saved mid)
    (other : ∀ value, e.feed ≠ .input (.scale value)) (actual : e.Actual mode p) :
    Before mode p cfg entries e mid a all := by
  have moved := change.watched known.holds
  rw [known.accept] at moved
  exact ⟨known.watched,moved,change.accept.trans known.accept,change.secure.trans known.secure,
    known.trace,change.holding known.holding,change.pressed known.pressed,known.staged.stages change.closed stages,other,actual⟩

private theorem restarted_screen (accept : Retained μ → Bool) (a : Watch μ lim) (restarted : Bool) :
    (a.next accept (if restarted then [.restart] else [])).screen = a.screen := by
  cases restarted <;> rfl

private theorem Before.budget {a : Watch μ lim} {all : List (Grab.Delivery μ lim)}
    {e : Entry σ μ ε ρ lim} {mid next : Option Scale} (h : Before mode p cfg entries e mid a all)
    {t : State σ μ lim} (after : Between false e.result t)
    (stores : Stores e.result e.output t mid next) :
    ∃ a all, Known mode p cfg t next (entries ++ [e]) a all := by
  obtain ⟨watched,holds,accept,secure,trace,holding,pressed,staged,other,actual⟩ := h
  have screen := holds.1
  obtain ⟨c,did,_⟩ := feed_presented mode p e.prior e.feed e.commands e.restarted e.stamp screen
  obtain ⟨ds,dealt,next'⟩ := feed_dealt mode p e.prior e.feed e.commands e.restarted e.stamp screen holding
  have settled := feed_watched mode p e.prior.cfg.host e.prior e.feed e.commands holds
  have down := feed_pressed mode p e.prior e.feed e.commands holding.1 pressed
  unfold Entry.Actual at actual
  rw [actual] at did dealt next' settled down
  have told := settled e.restarted e.stamp c did
  have host : e.result.cfg.host = e.prior.cfg.host := told.2.2.2.1
  have noted : Noted mode p e _ := ⟨c,did,rfl⟩
  have shown := restarted_screen cfg.host.routing.accept a e.restarted
  have final : (a.next cfg.host.routing.accept (e.notices ++
      c.notices (published mode p e).host.clock.now (published mode p e).rescaling)).Holds
        e.result.cfg.host e.result := by
    rw [Entry.notices,List.append_assoc,Watch.next_append,host,← accept]
    rw [← accept] at told
    exact told
  refine ⟨_,_,watched.snoc noted,?_,(after.accept.trans (by rw [host])).trans accept,
    (after.secure.trans (by rw [host])).trans secure,trace.snoc dealt,after.holding next',after.pressed down,?_⟩
  · exact after.watched final
  · have eq : (a.next cfg.host.routing.accept (e.notices ++
        c.notices (published mode p e).host.clock.now (published mode p e).rescaling)).screen =
          c.next a.screen := by
      rw [Watch.next_append,Watch.next_outcome,Watch.next_moved _ _ _ (entry_moved e)]
    rw [eq]
    exact staged.budget (budget_moves staged.own actual other did) after.closed stores

private theorem Run.known (run : Run mode p cfg s saved entries) :
    ∃ a all, Known mode p cfg s saved entries a all := by
  induction run with
  | start fresh prior pump _ actual after stores =>
    exact (Before.first fresh prior pump actual).budget after stores
  | step _ change stages other actual after stores ih =>
    obtain ⟨a,all,known⟩ := ih
    exact (known.before change stages other actual).budget after stores

private theorem Run.at (run : Run mode p cfg s saved entries) {pre post : List (Entry σ μ ε ρ lim)}
    {e : Entry σ μ ε ρ lim} (cut : entries = pre ++ e :: post) :
    ∃ mid a all, Before mode p cfg pre e mid a all := by
  induction run generalizing post with
  | start fresh prior pump _ actual _ _ =>
    cases pre with
    | cons _ pre => cases pre <;> simp at cut
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at cut
      obtain ⟨rfl,_⟩ := cut
      exact ⟨_,_,_,.first fresh prior pump actual⟩
  | step prior change stages other actual _ _ ih =>
    rcases List.eq_nil_or_concat post with rfl | ⟨post,x,rfl⟩
    · obtain ⟨rfl,same⟩ := List.append_inj' cut rfl
      cases same
      obtain ⟨a,all,known⟩ := prior.known
      exact ⟨_,a,all,known.before change stages other actual⟩
    · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at cut
      exact ih (List.append_inj' cut rfl).1

/-- In every state that a driver stores, the router presents exactly the replayed screen, and the gate and
the pointer are the replayed ones. The policy of the window is that of its start. -/
theorem Run.watched (run : Run mode p cfg s saved entries) :
    ∃ a, Watched mode p cfg.host.routing.accept entries a ∧ a.Holds s.cfg.host s ∧
      s.cfg.host.routing.accept = cfg.host.routing.accept ∧
      s.cfg.host.routing.secure = cfg.host.routing.secure := by
  obtain ⟨a,_,known⟩ := run.known
  exact ⟨a,known.watched,known.holds,known.accept,known.secure⟩

/-- In every state that a driver stores, the trace of the run ends with what the router holds. -/
theorem Run.traced (run : Run mode p cfg s saved entries) :
    ∃ all, Trace mode p entries all ∧ Holding all s := by
  obtain ⟨_,all,known⟩ := run.known
  exact ⟨all,known.trace,known.holding⟩

/-- The view on the screen was drawn at the stored scale. While a resize still waits for its view, it was
drawn at the saved one. -/
theorem Run.scaled (run : Run mode p cfg s saved entries) {v : Presented.View μ lim}
    (last : Last mode p entries (.shown v)) : v.scale = saved.getD s.cfg.context.scale := by
  obtain ⟨a,_,known⟩ := run.known
  exact known.staged.seen v (by rw [known.watched.last.1.unique last]; rfl)

/-- A new view starts the monitor anew exactly if its scale is another one than that of the view before. -/
theorem Run.rescaled (run : Run mode p cfg s saved entries) {pre post : List (Entry σ μ ε ρ lim)}
    {e : Entry σ μ ε ρ lim} (cut : entries = pre ++ e :: post) {v : Presented.View μ lim} {x : Picture μ lim}
    (last : Last mode p pre (.shown v)) (did : Did mode p e (.drawn x)) :
    (published mode p e).rescaling.isSome = true ↔ x.scale ≠ v.scale := by
  obtain ⟨mid,a,_,before⟩ := run.at cut
  have screen := before.watched.last.1.unique last
  have staged := before.staged
  rw [screen] at staged
  have live : e.prior.closed = false := by
    cases h : e.prior.closed with
    | false => rfl
    | true => exact absurd (staged.over h) nofun
  have plain : ∀ value, e.feed.host ≠ .scale value := by
    intro value eq
    have other := before.other value
    cases f : e.feed with
    | input i => rw [f] at eq other; exact other (congrArg Feed.input eq)
    | _ => rw [f] at eq; cases eq
  obtain ⟨scale,held,_⟩ := update_staged mode p e.prior (e.feed.incoming p e.prior) e.commands
    e.feed.host .grid plain
  have drawn : x.scale = e.prior.cfg.context.scale := by
    cases did with
    | drawn _ made =>
      obtain ⟨_,_,_,_,rfl⟩ := made
      exact scale
  have was := staged.seen v rfl
  have change := staged.change live rfl
  rw [State.rescaling,Option.isSome_map,show (published mode p e).beforeScale = _ from held,change,drawn,was]
  cases mid with
  | none => simp
  | some old => simp [eq_comm]

/-- What is known just before any budget of a run, after a new start if there was one. -/
theorem Run.before (run : Run mode p cfg s saved entries) {pre post : List (Entry σ μ ε ρ lim)}
    {e : Entry σ μ ε ρ lim} (cut : entries = pre ++ e :: post) :
    ∃ a all, Watched mode p cfg.host.routing.accept pre a ∧
      (a.next cfg.host.routing.accept (if e.restarted then [.restart] else [])).Holds
        e.prior.cfg.host e.prior ∧
      e.prior.cfg.host.routing.accept = cfg.host.routing.accept ∧
      e.prior.cfg.host.routing.secure = cfg.host.routing.secure ∧
      Trace mode p pre all ∧ Holding all e.prior ∧ e.Actual mode p := by
  obtain ⟨_,a,all,h⟩ := run.at cut
  exact ⟨a,all,h.watched,h.holds,h.accept,h.secure,h.trace,h.holding,h.actual⟩

/-- The loss of the pointing device ends the grab in the budget that reports it. The holder gets one
cancellation, and nobody gets a press, a release or a tap. -/
theorem Run.lost (run : Run mode p cfg s saved entries) {pre post : List (Entry σ μ ε ρ lim)}
    {e : Entry σ μ ε ρ lim} (cut : entries = pre ++ e :: post) (lost : e.feed = .lost) :
    (e.feed.incoming p e.prior).state.route.grab = none ∧
    (∀ g, e.prior.host.route.grab = some g → ∃ before r after,
      e.feed.sent e.prior = before ++ ⟨r,.cancel g.button⟩ :: after ∧ r.owner = g.recipient.owner ∧
        ∀ d ∈ before ++ after, Grab.observation d.signal = true) ∧
    ∀ d ∈ e.feed.sent e.prior, (∃ b, d.signal = .cancel b) ∨ Grab.observation d.signal = true := by
  obtain ⟨_,_,_,known⟩ := run.at cut
  rw [lost]
  exact ⟨Route.cancelPointer_none _ e.prior.dispatchHost.route _ known.holding.1 known.pressed,
    fun g held => Route.lost_cancels _ e.prior.dispatchHost.route _ known.holding.1 known.pressed held,
    Route.lost_calm _ _ _⟩

/-- What the trace of a run gave to somebody and what is no cancellation came from the input of one budget,
with a known monitor before it. -/
theorem Run.entryOf (run : Run mode p cfg s saved entries) {all left right : List (Grab.Delivery μ lim)}
    {d : Grab.Delivery μ lim} (trace : Trace mode p entries all)
    (cut : all = left ++ d :: right) (real : ∀ b, d.signal ≠ .cancel b) :
    ∃ pre e post a, entries = pre ++ e :: post ∧ Watched mode p cfg.host.routing.accept pre a ∧
      (a.next cfg.host.routing.accept (if e.restarted then [.restart] else [])).Holds
        e.prior.cfg.host e.prior ∧
      e.prior.cfg.host.routing.accept = cfg.host.routing.accept ∧
      e.prior.cfg.host.routing.secure = cfg.host.routing.secure ∧
      (∃ before rest, Trace mode p pre before ∧ left = before ++ rest) ∧ d ∈ e.feed.sent e.prior := by
  obtain ⟨pre,e,post,before,xs,ys,split,first,⟨c,_,given⟩,eq⟩ := Replay.place trace cut
  obtain ⟨a,_,watched,holds,accept,secure,_⟩ := run.before split
  refine ⟨pre,e,post,a,split,watched,holds,accept,secure,⟨before,xs,first,eq⟩,?_⟩
  have mem : d ∈ e.feed.sent e.prior ++ c.sent (published mode p e) := by rw [← given]; simp
  rcases List.mem_append.mp mem with here | later
  · exact here
  · obtain ⟨_,_,rfl⟩ := Outcome.sent_cancel _ c d later
    exact absurd rfl (real _)

/-- A press in the trace of a run came from the feed of one budget, with a known monitor before it. -/
theorem Run.press (run : Run mode p cfg s saved entries) {all left right : List (Grab.Delivery μ lim)}
    {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent} (trace : Trace mode p entries all)
    (cut : all = left ++ d :: right) (down : d.signal = .down b q) :
    ∃ pre e post a, entries = pre ++ e :: post ∧ Watched mode p cfg.host.routing.accept pre a ∧
      (a.next cfg.host.routing.accept (if e.restarted then [.restart] else [])).Holds
        e.prior.cfg.host e.prior ∧
      e.prior.cfg.host.routing.accept = cfg.host.routing.accept ∧
      e.prior.cfg.host.routing.secure = cfg.host.routing.secure ∧
      (∃ before rest, Trace mode p pre before ∧ left = before ++ rest) ∧ d ∈ e.feed.sent e.prior :=
  run.entryOf trace cut (by rw [down]; nofun)

/-- A press that reaches a target is an accepted press among the events of its feed, not one that the
validator made up. It names the front target at its own place, and the policy of protected actions allowed
it there, after the monitor had seen every event of the feed before it and this very place. -/
theorem Feed.down (f : Feed μ ρ) (s : State σ μ lim) {d : Grab.Delivery μ lim} {b : UInt8}
    {q : PointerEvent} (mem : d ∈ f.sent s) (down : d.signal = .down b q) :
    let cfg := Host.routing s.cfg.host s.subscriptions
    let r := s.dispatchHost.route
    let now := (r.activation.tick lim s.host.clock.now).now
    ∃ pre post root, f.events s = pre ++ ⟨.pointer q,false⟩ :: post ∧ q.action = .down b ∧
      r.root = some root ∧
      let ctx : Grab.Context μ lim := {root,session := r.session,accept := cfg.accept}
      let gate := (pre.foldl (Route.heard cfg (Route.context cfg r) now) r.watch).1
      Grab.pick ctx q.position = some d.recipient ∧
      Route.allowed cfg ctx {r with
        activation := r.activation.tick lim s.host.clock.now
        gate := cfg.observe gate ctx now (some q.position)} d.recipient.target q.position = true := by
  cases f with
  | input i =>
    cases i with
    | native raw => exact Route.dealt_down _ _ _ d b q mem down
    | clock t =>
      obtain ⟨_,_,rfl⟩ := Route.clockSent_cancel _ _ _ d mem
      cases down
    | _ => cases mem
  | group raw => exact Route.dealt_down _ _ _ d b q mem down
  | lost => exact Route.dealt_down _ _ _ d b q mem down

/-- A release that reaches a protected target is an accepted event of its feed. The notices of the events
before it say that the target is not covered and shows the texts of its press, and that this press is not too old. -/
theorem Feed.up (f : Feed μ ρ) {host : Host.Config μ lim} {a : Watch μ lim} {s : State σ μ lim}
    (h : a.Holds host s) {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent} {tap : Bool}
    (mem : d ∈ f.sent s) (up : d.signal = .up b q tap)
    (secure : (d.recipient.owner.id.secureDefault || host.routing.secure d.recipient.owner.id) = true) :
    ∃ pre post, f.events s = pre ++ ⟨.pointer q,false⟩ :: post ∧ q.action = .up b ∧
      let told := a.next host.routing.accept (pre.filterMap (Notice.ofEvent s.host.clock.now))
      ∃ g, d.recipient.press = some g ∧ Grab.tooLong lim g.stamp q.gestureTimeMs = false ∧
      (∃ v, told.screen = .shown v ∧ SecureAction.Stands v.root d.recipient.owner.id g) ∧
      ∃ time, told.Pressed ⟨d.recipient.owner,b⟩ time g ∧
        (0 < lim.secureHold → s.host.clock.now < time + lim.secureHold) := by
  cases f with
  | input i =>
    cases i with
    | native raw => exact h.release _ mem up secure
    | clock t =>
      obtain ⟨_,_,rfl⟩ := Route.clockSent_cancel _ _ _ d mem
      cases up
    | _ => cases mem
  | group raw => exact h.release _ mem up secure
  | lost => exact h.release _ mem up secure

/-! ## The clock reading before input -/

/-- What a call of the backend of a driver has to do with the time of input. -/
inductive Tick where
  /-- It gives the backend this clock reading. -/
  | time (now : Instant)
  /-- It gives the backend input of the window system. -/
  | input
  /-- Neither. -/
  | aside
  deriving DecidableEq

/-- The last thing that these calls gave was the time `now`, apart from calls that give neither the time nor
input. -/
def ReadAt {α : Type} (kind : α → Tick) (calls : List α) (now : Instant) : Prop :=
  ∃ before op after, calls = before ++ op :: after ∧ kind op = .time now ∧ ∀ x ∈ after, kind x = .aside

/-- Before every input of the window system the backend got a new clock reading. -/
def Timely {α : Type} (kind : α → Tick) (calls : List α) : Prop :=
  ∀ before op after, calls = before ++ op :: after → kind op = .input → ∃ now, ReadAt kind before now

/-- The calls so far are timely. If input waits in the loop, its reading was given already, and it is not later
than `time`. -/
structure Timed {α : Type} (kind : α → Tick) (calls : List α) (waiting : Prop) (time : Instant) : Prop where
  /-- Every input had its reading. -/
  timely : Timely kind calls
  /-- And so has the one that waits. -/
  reading : waiting → ∃ now, ReadAt kind calls now ∧ now ≤ time

/-- No calls are timely. -/
theorem Timely.nil {α : Type} (kind : α → Tick) : Timely kind [] :=
  fun before op after eq => by simp at eq

private theorem Timely.snoc {α : Type} {kind : α → Tick} {calls : List α} (h : Timely kind calls) {op : α}
    (ok : kind op = .input → ∃ now, ReadAt kind calls now) : Timely kind (calls ++ [op]) := by
  intro before x after eq
  rcases List.eq_nil_or_concat after with rfl | ⟨after,y,rfl⟩
  · obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
    cases (List.cons.inj same).1
    exact ok
  · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at eq
    exact h before x after (List.append_inj' eq rfl).1

variable {α : Type} {kind : α → Tick} {calls : List α} {waiting next : Prop} {time later : Instant}

/-- A turn without a call. -/
theorem Timed.still (h : Timed kind calls waiting time) (keep : next → waiting) (le : time ≤ later) :
    Timed kind calls next later :=
  ⟨h.timely,fun has => (h.reading (keep has)).imp fun _ x => ⟨x.1,Nat.le_trans x.2 le⟩⟩

/-- A call that is no reading and no input. -/
theorem Timed.other {op : α} (h : Timed kind calls waiting time) (plain : kind op = .aside)
    (keep : next → waiting) (le : time ≤ later) : Timed kind (calls ++ [op]) next later := by
  refine ⟨h.timely.snoc fun no => Tick.noConfusion (plain.symm.trans no),fun has => ?_⟩
  obtain ⟨now,⟨before,x,after,eq,read,all⟩,early⟩ := h.reading (keep has)
  refine ⟨now,⟨before,x,after ++ [op],by simp [eq],read,fun y mem => ?_⟩,Nat.le_trans early le⟩
  rcases List.mem_append.mp mem with old | new
  · exact all y old
  · cases List.mem_singleton.mp new; exact plain

/-- A reading. -/
theorem Timed.clock {op : α} {now : Instant} (h : Timed kind calls waiting time) (read : kind op = .time now)
    (le : now ≤ later) : Timed kind (calls ++ [op]) next later :=
  ⟨h.timely.snoc fun no => Tick.noConfusion (read.symm.trans no),
    fun _ => ⟨now,⟨calls,op,[],rfl,read,fun _ mem => (List.not_mem_nil mem).elim⟩,le⟩⟩

/-- The input that waited. -/
theorem Timed.input {op : α} (h : Timed kind calls waiting time) (was : waiting) (gone : ¬ next) :
    Timed kind (calls ++ [op]) next later :=
  ⟨h.timely.snoc fun _ => (h.reading was).imp fun _ x => x.1,fun has => (gone has).elim⟩

end LeanGtk.Runtime.Native

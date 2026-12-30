import LeanGtk.App.LoginHost.Queue

/-! # One input of the host in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

`Host.input` gives an input to the router, or puts messages into the queue, or answers for a task or an effect. Here
each case makes alike outputs from alike hosts. The router is used by `Route.call_alike` alone, and what that asks
of a route is `Route.State.Ready`.

No running code uses this module. -/

namespace LeanGtk

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The router reads neither the drag that waits nor the serial numbers when it looks for the field with the keyboard. -/
theorem Route.EventAlike.armed {α : Type} {s t : Route.State μ lim α} {e f : RawEvent} (event : EventAlike s t e f)
    (p q : DragDrop.State lim) : EventAlike (s.arm p) (t.arm q) e f := by
  cases event with
  | same _ elsewhere => exact .same _ elsewhere
  | release key up => exact .release ⟨key.down,key.again,key.part,key.other⟩ up
  | press field field' key does => exact .press field field' ⟨key.down,key.again,key.part,key.other⟩ does
  | text field field' does => exact .text field field' does

theorem Route.PasteAlike.armed {α : Type} {s t : Route.State μ lim α} {ticket : Nat} {x y : String}
    (paste : PasteAlike s t ticket x y) (p q : DragDrop.State lim) : PasteAlike (s.arm p) (t.arm q) ticket x y :=
  ⟨paste.secret,paste.other⟩

namespace Host

/-- **Two inputs that nobody can tell apart**, for these two routes. An event and the text of a paste may differ in what
the password field takes, and messages that come back may differ by `r`. Every other input is the same. -/
inductive InputAlike (r : μ → μ → Prop) (s t : Route.State μ lim SecureAction.State) :
    HostInput μ ρ → HostInput μ ρ → Prop where
  | native {e f : RawEvent} (event : Route.EventAlike s t e f) : InputAlike r s t (.native e) (.native f)
  | pasted (ticket : Nat) {x y : String} (paste : Route.PasteAlike s t ticket x y) :
      InputAlike r s t (.pasted ticket x) (.pasted ticket y)
  | retry {xs ys : List (Pending μ)} (messages : Pairs (Pending.Alike r) xs ys) : InputAlike r s t (.retry xs) (.retry ys)
  | same (i : HostInput μ ρ) (event : ∀ e, i ≠ .native e) (paste : ∀ n x, i ≠ .pasted n x) : InputAlike r s t i i

/-- Every input is alike to itself for one and the same route. -/
theorem InputAlike.refl {r : μ → μ → Prop} (refl : ∀ m, r m m) (s : Route.State μ lim SecureAction.State) :
    ∀ i : HostInput μ ρ, InputAlike r s s i i
  | .native e => .native (.refl s e)
  | .pasted ticket x => .pasted ticket (.refl s ticket x)
  | .retry _ => .retry (.refl (Pending.Alike.refl refl) _)
  | .display _ | .clock _ | .taskDone .. | .effectDone .. | .acknowledge _ | .appearance _ | .scale _ | .pump =>
    .same _ (by simp) (by simp)

/-- What the lemmas ask of the settings of the router. `Login.Quiet` gives all four. -/
structure Config.Discreet (cfg : Config μ lim) (subs : List (Sub μ)) : Prop where
  blind : (Host.routing cfg subs).Blind
  unread : (Host.routing cfg subs).Unread
  focus : (Host.routing cfg subs).FocusBlind
  deaf : (Host.routing cfg subs).Deaf

variable {r : μ → μ → Prop} {s t : State μ lim}

/-- An output of the router becomes one of the host. -/
theorem routed_alike (same : s.Alike r t) {x y : Route.Output μ lim SecureAction.State} (route : x.Alike r y)
    (f : List Error → List Error) :
    ({enqueueTransactions {s with route := x.state} x.emissions with
        errors := x.errors,events := x.events,clips := x.clips,refused := f x.errors} : Output μ lim).Alike r
      {enqueueTransactions {t with route := y.state} y.emissions with
        errors := y.errors,events := y.events,clips := y.clips,refused := f y.errors} := by
  have sent := enqueueTransactions_alike (same.reroute route.state) route.emissions
  exact {sent with errors := route.errors,clips := route.clips,refused := by rw [route.errors]}

/-- **`Host.input`.** Two programs may have different checks. Their answers to an effect have to be the same. -/
theorem input_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) {cfg : Config μ lim} {p q : Program σ μ ε ρ} {a b : σ}
    {subs : List (Sub μ)} (left : p.subscriptions a = subs) (right : q.subscriptions b = subs)
    (effects : ∀ id x, p.onEffect id x = q.onEffect id x) (quiet : cfg.Discreet subs) (same : s.Alike r t)
    (ready : s.route.Ready (Route.Speaks lim r)) (every : t.route.Every (Route.Speaks lim r)) {i j : HostInput μ ρ}
    (inputs : InputAlike r s.route t.route i j) : (input p a cfg s i).Alike r (input q b cfg t j) := by
  have route {x y : Route.Call μ lim} (calls : Route.CallAlike (routing cfg subs) s.route t.route x y) :=
    Route.call_alike refl quiet.blind quiet.unread quiet.focus quiet.deaf same.route ready every calls
  cases inputs with
  | native event =>
    unfold input
    dsimp only
    rw [left,right]
    refine routed_alike same (x := Route.native (routing cfg subs) s.route s.clock.now _)
      (y := Route.native (routing cfg subs) t.route t.clock.now _) ?_ (·.filter (· == .secretRefused))
    rw [← same.clock]
    exact route (.native s.clock.now event)
  | pasted ticket paste =>
    unfold input
    dsimp only
    rw [left,right]
    exact routed_alike same (route (.pasted ticket paste)) id
  | retry messages => exact offer_alike same messages
  | same i event paste =>
    cases i with
    | native e => exact absurd rfl (event e)
    | pasted n x => exact absurd rfl (paste n x)
    | clock now =>
      unfold input
      dsimp only
      rw [left,right]
      refine clock_alike refl cfg subs same now .grid ?_
      rw [← same.clock]
      exact route (.clock _)
    | taskDone id msg =>
      unfold input taskDone
      dsimp only
      have answer : Commands.taskDone s.route.session s.commands id msg = Commands.taskDone t.route.session t.commands id msg := by
        rw [same.commands]
        unfold Commands.taskDone
        split
        · rfl
        · dsimp only
          split
          · rfl
          · unfold Lifecycle.deliver
            rw [same.route.session.owner]
      rw [answer,same.commands]
      refine offer_alike (same.command _) ?_
      exact .refl (Pending.Alike.refl refl) _
    | effectDone id x =>
      unfold input effectDone Commands.effectDone
      dsimp only
      rw [same.commands,effects]
      exact enqueue_alike (same.command _) (.refl refl _)
    | acknowledge id =>
      unfold input
      dsimp only
      rw [same.commands]
      exact .quiet (same.command _)
    | appearance value =>
      unfold input
      dsimp only
      rw [left,right]
      exact enqueue_alike same (.refl refl _)
    | retry xs => exact offer_alike same (.refl (Pending.Alike.refl refl) _)
    | pump | scale => exact .quiet same
    | display bytes => exact {Output.Alike.quiet same with errors := rfl}

/-- **The events of an input** are of one kind in both runs. -/
theorem events_alike {cfg : Config μ lim} (p q : Program σ μ ε ρ) (a b : σ) (same : s.Alike r t) {i j : HostInput μ ρ}
    (inputs : InputAlike r s.route t.route i j) :
    (input p a cfg s i).events.map Event.kind = (input q b cfg t j).events.map Event.kind := by
  rw [input_events,input_events]
  cases inputs with
  | native event =>
    rw [show t.route.stream = s.route.stream from (congrArg (fun u => u.stream) same.route.rest).symm]
    exact event.events _
  | pasted | retry => rfl
  | same i event =>
    cases i with
    | native e => exact absurd rfl (event e)
    | _ => rfl

/-- **`Host.close`**: the window ends. -/
theorem close_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) {cfg : Config μ lim} (quiet : cfg.Discreet [])
    (same : s.Alike r t) (ready : s.route.Ready (Route.Speaks lim r)) (every : t.route.Every (Route.Speaks lim r)) :
    (close cfg s).Alike r (close cfg t) := by
  have out := Route.call_alike refl quiet.blind quiet.unread quiet.focus quiet.deaf same.route ready every .close
  let ended (u : State μ lim) : State μ lim := {u with
    commands := {(Commands.cancelAll u.commands).1 with timers := {},effects := [],effectsBound := by simp}
    clock.lastFrame := none,frameAnchor := none}
  have start : (ended s).Alike r (ended t) := by
    dsimp only [ended]
    rw [same.commands,same.clock]
    exact same.with_ _ _ _
  have sent := routed_alike start out (·.filter (· == .secretRefused))
  have tasks : (Commands.cancelAll s.commands).2 = (Commands.cancelAll t.commands).2 := by rw [same.commands]
  exact {sent with cancelTasks := tasks}

/-- **`Host.withdraw`**: the view is taken away. -/
theorem withdraw_alike (refl : ∀ m, r m m) {cfg : Config μ lim} (quiet : cfg.Discreet [])
    (same : s.Alike r t) (first : List μ) : (withdraw cfg s first).Alike r (withdraw cfg t first) := by
  have out := Route.withdraw_alike refl quiet.unread quiet.blind.tells same.route
  have dead : Commands.cancelDead (Route.withdraw (routing cfg []) s.route).state.session s.commands =
      Commands.cancelDead (Route.withdraw (routing cfg []) t.route).state.session t.commands := by
    rw [same.commands]
    unfold Commands.cancelDead
    rw [funext (live_same out.state.session)]
  have whole : ({Route.withdraw (routing cfg []) s.route with
      emissions := Route.plain first ++ (Route.withdraw (routing cfg []) s.route).emissions} : Route.Output μ lim SecureAction.State).Alike r
      {Route.withdraw (routing cfg []) t.route with
      emissions := Route.plain first ++ (Route.withdraw (routing cfg []) t.route).emissions} :=
    {out with emissions := (Pairs.refl (fun x => ⟨refl x.1,rfl⟩) _).append out.emissions}
  have sent := routed_alike (same.command (Commands.cancelDead (Route.withdraw (routing cfg []) t.route).state.session t.commands).1)
    whole (·.filter (· == .secretRefused))
  unfold withdraw
  dsimp only
  rw [dead]
  exact {sent with cancelTasks := rfl}

end Host
end LeanGtk

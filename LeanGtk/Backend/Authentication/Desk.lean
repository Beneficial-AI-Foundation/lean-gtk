import LeanGtk.Backend.Authentication.Link

/-! # What a driver holds for trusted authentication (Plan.md §4.10 B-3, §4.11 C-1, C-5; docs/authentication.md)

`Desk` is for a driver with one window. It puts the readings of the driver (the window, its presses and the time)
beside the connection. A driver changes it only with `Desk.step`, and gets outcomes only as `Told`. No other
module can make a `Told`, so every answer that a driver gives with `Door.reply` has gone through
`Authentication.step`. `Door.elsewhere` is for all other drivers. -/

namespace LeanGtk.Authentication
open DBus
open WindowRoster (Owner)

variable {ε ρ : Type} {lim : Limits}

/-- How a program speaks to the service: which of its effects are requests, and what an outcome is for it. -/
structure Door (ε ρ : Type) where
  config : Config
  effect : ε → Option Effect
  outcome : Outcome → ρ

/-- An outcome on its way to the effect that asked. Only `Desk.next` makes one. -/
structure Told where
  private mk ::
  effect : EffectId
  outcome : Outcome

/-- The reply for the program. -/
def Door.reply (door : Door ε ρ) (t : Told) : ρ := door.outcome t.outcome

/-- The effect handler of a driver without a supported service: X11, macOS, Windows, a window in another program,
and no window at all. A request gets `unavailable` at once. There is nothing else to try. -/
def Door.elsewhere {m : Type → Type} [Pure m] (door : Door ε ρ) (effect : ε → m (Option ρ)) (e : ε) :
    m (Option ρ) :=
  match door.effect e with
  | none => effect e
  | some (.ask _) => pure (some (door.outcome .unavailable))
  | some .withdraw => pure none

/-- The only window. -/
def window : Owner := ⟨.main,1⟩

/-- The connection, the readings of the driver and the outcomes that were not fetched yet. -/
structure Desk (lim : Limits) where
  private mk ::
  link : Link.State lim
  notices : List Notice
  /-- The window is there. -/
  opened : Bool
  /-- When the clock of the window started, and its presses. `none` before the window has appeared. -/
  record : Option (Instant × Activation.State)

namespace Desk

/-- The window is about to appear. -/
def initial : Desk lim := ⟨.initial,[],true,none⟩

/-- What a driver tells. -/
inductive Input where
  /-- The presses of the window, with the start of the clock that dates them. -/
  | presses (start : Instant) (ledger : Activation.State)
  /-- The window has gone. -/
  | shut
  /-- Something for the connection or the adapter, at this time of the system. -/
  | step (time : Instant) (input : Link.Input)

/-- What the adapter reads. Times count from the start of the window's clock, as those of its presses do. -/
def place (d : Desk lim) (time : Instant) : Polkit.Place where
  roster := if d.opened then WindowRoster.sole .main else WindowRoster.empty
  ledger o := if o = window then d.record.map (·.2) else none
  now := match d.record with
    | some (start,_) => time - start
    | none => 0

/-- One step. -/
def step (cfg : Config) (d : Desk lim) : Input → Desk lim
  | .presses start ledger => {d with record := some (start,ledger)}
  | .shut => {d with opened := false}
  | .step time i =>
    let (link,told) := d.link.step cfg (d.place time) i
    {d with link,notices := d.notices ++ told}

/-- The oldest outcome, once. -/
def next (d : Desk lim) : Option (Told × Desk lim) :=
  match d.notices with
  | [] => none
  | n :: notices => some (⟨n.effect,n.outcome⟩,{d with notices})

/-- When the open request ends by itself, as a time of the system. -/
def wakeAt (d : Desk lim) : Option Instant := do
  let (start,_) ← d.record
  return start + (← d.link.adapter.wakeAt)

/-- A driver from its start, and the outcomes that it fetched, the oldest first. -/
inductive Run (cfg : Config) : List Told → Desk lim → Prop where
  | start : Run cfg [] initial
  | step {fetched d} (before : Run cfg fetched d) (i : Input) : Run cfg fetched (d.step cfg i)
  | next {fetched d t d'} (before : Run cfg fetched d) (eq : d.next = some (t,d')) :
      Run cfg (fetched ++ [t]) d'

/-- What a driver fetched is a beginning of what a session of the adapter told, in the same order. -/
theorem Run.adapter {cfg : Config} {fetched : List Told} {d : Desk lim} (run : Run cfg fetched d) :
    ∃ log rest, Polkit.Run cfg log d.link.adapter ∧
      (Link.told log).map (fun n => (n.effect,n.outcome)) = fetched.map (fun t => (t.effect,t.outcome)) ++ rest := by
  suffices ∃ notices, Link.Run cfg notices d.link ∧ notices.map (fun n => (n.effect,n.outcome)) =
      fetched.map (fun t => (t.effect,t.outcome)) ++ d.notices.map (fun n => (n.effect,n.outcome)) by
    obtain ⟨_,link,eq⟩ := this
    obtain ⟨log,adapter,rfl⟩ := link.adapter
    exact ⟨log,_,adapter,eq⟩
  induction run with
  | start => exact ⟨[],.start,rfl⟩
  | step _ i ih =>
    obtain ⟨notices,link,eq⟩ := ih
    cases i with
    | presses => exact ⟨notices,link,eq⟩
    | shut => exact ⟨notices,link,eq⟩
    | step time i => exact ⟨_,link.turn _ i,by simp [Desk.step,eq]⟩
  | @next fetched d t d' _ got ih =>
    obtain ⟨notices,link,eq⟩ := ih
    unfold Desk.next at got
    split at got
    · cases got
    · rename_i n rest waits
      cases got
      exact ⟨notices,link,by simp [eq,waits]⟩

end Desk

/-- Without a service the protocol sends nothing and says the same as `Door.elsewhere`. -/
theorem step_elsewhere (cfg : Config) (env : Reading) (s : State lim) (owner : Owner) (id : EffectId) (a : Ask)
    (none : env.channel = none) :
    let out := (Authentication.step cfg env s (.effect owner id (.ask a))).2
    out.send = .none ∧ out.told.getLast?.map (fun n => (n.owner,n.effect,n.outcome)) =
      some (owner,id,.unavailable) := by
  have no : ∀ (t : State lim), ∃ why, permit cfg env t owner id a = .error why := by
    intro t
    unfold permit
    rw [none]
    repeat' split
    all_goals first | exact ⟨_,rfl⟩ | contradiction
  obtain ⟨why,eq⟩ := no (settle env s).1
  simp only [Authentication.step,act,ask,eq]
  simp

end LeanGtk.Authentication

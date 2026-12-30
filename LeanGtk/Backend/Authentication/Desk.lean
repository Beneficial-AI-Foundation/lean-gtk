import LeanGtk.Backend.Authentication.Link

/-! # What a driver holds for trusted authentication (Plan.md §4.10 B-3, §4.11 C-1, C-5; docs/authentication.md)

`Desk` is for a driver with one window. It puts the readings of the driver (the window, its presses and the time)
beside the connection. A driver changes it only with `Desk.step`, and gets outcomes only as `Told`. No other
module can make a `Told`, so every answer that a driver gives with `Door.reply` has gone through
`Authentication.step`. A `Told` has no `Reason`: that is in `Desk.why`, for the host. `Door.elsewhere` is for all other drivers. -/

namespace LeanGtk.Authentication
open DBus
open WindowRoster (Owner)

variable {ε ρ : Type} {lim : Limits}

/-- How a program speaks to the service: which of its effects are requests, and what an outcome is for it. -/
structure Door (ε ρ : Type) where
  config : Config
  effect : ε → Option Effect
  outcome : Outcome → ρ

/-- Whether this effect is a question. -/
def Door.asks (door : Door ε ρ) (e : ε) : Bool := door.effect e matches some (.ask _)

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
  notices : List Report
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
  | n :: notices => some (⟨n.notice.effect,n.notice.outcome⟩,{d with notices})

/-- Why the outcome that `next` would give is `unavailable`. A driver gives it to the host and to nobody else:
`Door.reply` has no place for it. -/
def why (d : Desk lim) : Option Reason := d.notices.head?.bind (·.why)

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

/-- What was fetched and what waits, together, is what a session of the adapter told. -/
private theorem Run.split {cfg : Config} {fetched : List Told} {d : Desk lim} (run : Run cfg fetched d) :
    ∃ log past, Polkit.Run cfg log d.link.adapter ∧ Link.reported log = past ++ d.notices ∧
      past.map (fun r => (r.notice.effect,r.notice.outcome)) = fetched.map (fun t => (t.effect,t.outcome)) := by
  suffices ∃ past, Link.Run cfg (past ++ d.notices) d.link ∧
      past.map (fun r => (r.notice.effect,r.notice.outcome)) = fetched.map (fun t => (t.effect,t.outcome)) by
    obtain ⟨past,link,eq⟩ := this
    obtain ⟨log,adapter,all⟩ := link.adapter
    exact ⟨log,past,adapter,all.symm,eq⟩
  induction run with
  | start => exact ⟨[],.start,rfl⟩
  | step _ i ih =>
    obtain ⟨past,link,eq⟩ := ih
    cases i with
    | presses => exact ⟨past,link,eq⟩
    | shut => exact ⟨past,link,eq⟩
    | step time i => exact ⟨past,by simpa [Desk.step] using link.turn _ i,eq⟩
  | @next fetched d t d' _ got ih =>
    obtain ⟨past,link,eq⟩ := ih
    unfold Desk.next at got
    split at got
    · cases got
    · rename_i n rest waits
      cases got
      exact ⟨past ++ [n],by simpa [waits] using link,by simp [eq]⟩

/-- What a driver fetched is a beginning of what a session of the adapter told, in the same order. -/
theorem Run.adapter {cfg : Config} {fetched : List Told} {d : Desk lim} (run : Run cfg fetched d) :
    ∃ log rest, Polkit.Run cfg log d.link.adapter ∧
      (Link.told log).map (fun n => (n.effect,n.outcome)) = fetched.map (fun t => (t.effect,t.outcome)) ++ rest := by
  obtain ⟨log,past,adapter,all,eq⟩ := run.split
  refine ⟨log,d.notices.map (fun r => (r.notice.effect,r.notice.outcome)),adapter,?_⟩
  rw [← Link.reported_told,all,← eq]
  simp [Function.comp_def]

/-- The host has a reason exactly when the program is told `unavailable`. -/
theorem Run.why {cfg : Config} {fetched : List Told} {d d' : Desk lim} {t : Told} (run : Run cfg fetched d)
    (got : d.next = some (t,d')) : d.why.isSome = true ↔ t.outcome = .unavailable := by
  obtain ⟨log,past,_,all,_⟩ := run.split
  unfold Desk.next at got
  split at got
  · cases got
  · rename_i n rest waits
    cases got
    have mem : n ∈ Link.reported log := by simp [all,waits]
    obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp mem
    simpa [Desk.why,waits] using Polkit.Moment.reports_why mem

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

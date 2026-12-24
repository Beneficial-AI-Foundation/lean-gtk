import LeanGtk.App.Clipboard
import LeanGtk.A11y.Actions
import LeanGtk.App.Runtime
import LeanGtk.App.WindowRoster

/-!
# Multi-window application runtime (Plan.md §3.3, §4.6 H-5, §4.7 V-2/V-5/V-9/V-10)

`start` interprets init once. Pass an external input to `step` only after
servicing `resume` until `busy` is false. Every call consumes at most one
message budget. A shared publication barrier covers even the last window
of a clock sample. A commit may enqueue a new batch of lifecycle callbacks.

Read command receipts in order and echo both the owner and the assigned ID
on completion. A command blocked on capacity keeps the whole ordered suffix
with the producer. Send completions or clock samples to release capacity.
The app has one periodic clock. Global subscriptions dispatch from the first
live window, and native subscriptions observe just their receiving window.
-/

namespace LeanGtk.Windows
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

/-- An admitted assistive action stays bound to the node lifetime and
presentation on which it was requested. There is no user activation. -/
structure Assist where
  birth : Nat
  expected : A11y.Entry
  request : A11y.Action

/-- Host inputs retain the owner captured at the backend boundary. -/
inductive Input (μ ρ : Type) where
  | native (owner : Owner) (raw : RawEvent)
  | assist (owner : Owner) (action : Assist)
  | service (owner : Owner) (msg : μ)
  | taskDone (owner : Owner) (id : TaskId) (msg : μ)
  | effectDone (owner : Owner) (id : EffectId) (response : ρ)
  | acknowledge (owner : Owner) (id : EffectId)
  | clock (time : Instant)
  | appearance (value : Appearance)
  | scale (owner : Owner) (value : Scale)
  | reopen (key : WindowKey)
  | pump
  | quit

/-- A window contains no copy of the application model. -/
abbrev WindowState (μ : Type) (lim : Limits) := Runtime.State Unit μ lim

/-- One evolving model, one global schedule and separate per-owner sessions.
The last checked declaration remains available for independent redraws. -/
structure State (σ μ : Type) (lim : Limits) where
  cfg : Runtime.Config μ lim
  model : σ
  declared : WindowSet μ
  roster : WindowRoster.State
  windows : Std.HashMap Owner (WindowState μ lim)
  global : Host.State μ lim := {}
  subscriptions : List (Sub μ) := []
  appearance : Appearance := {}
  serial : Nat := 0
  nextTask : Nat := 0
  nextEffect : Nat := 0
  stopping : Bool := false

/-- Resolve a current key for a new external input. -/
def State.lookup (s : State σ μ lim) (key : WindowKey) : Option (WindowState μ lim) :=
  (s.roster.owner? key).bind fun o => s.windows[o]?

/-- Per-publication output. An unchanged front can have zero transfer bytes. -/
structure Frame where
  owner : Owner
  title : String
  options : WindowOptions
  present : Array PresentOp
  focus : Option NodeId

/-- Decisions and frames of exactly one budget, in host execution order. -/
structure Output (μ ε : Type) where
  processed : List (Owner × μ) := []
  events : List (Owner × Event) := []
  records : Array (Owner × Commands.Receipt μ ε) := #[]
  cancelTasks : Array (Owner × TaskId) := #[]
  removed : List Owner := []
  added : List Owner := []
  frames : Array Frame := #[]
  errors : Array Error := #[]
  plan : Scheduler.Plan := ⟨false,none⟩
  exit : Option UInt32 := none
  /-- Those of the errors that only say why a command had no effect although its receipt accepts it,
  as in `HostOutput.refused`. -/
  refused : Array Error := #[]

/-- Why single commands of this budget were refused, denied receipts first. -/
def Output.refusals (out : Output μ ε) : List Error :=
  Commands.denials (out.records.toList.map Prod.snd) ++ out.refused.toList

/-- The errors that are not the refusal of a command. The native driver ends with the first one. -/
def Output.failures (out : Output μ ε) : List Error :=
  Commands.failures out.errors.toList out.refusals

/-- Accepted effects only. Interpret the receipts when interleaving matters. -/
def Output.effects (out : Output μ ε) : List (Owner × EffectId × ε) :=
  out.records.toList.filterMap fun (o,r) => (Commands.effect? r.request).map (o,·)

/-- Deferred jobs only. Job functions are never executed by the runtime. -/
def Output.tasks (out : Output μ ε) : List (Owner × TaskId × Task μ) :=
  out.records.toList.filterMap fun (o,r) => (Commands.task? r.request).map (o,·)

/-- Producer-side cursor. Deferred suffixes are outside each bounded host
queue. Internal retry events retain the submitting owner until consumed. -/
structure Machine (σ μ ε ρ : Type) (lim : Limits) where
  state : State σ μ lim
  todo : List (Owner × HostInput μ ρ) := []
  pending : List (Owner × Cmd μ ε) := []
  staged : List (Owner × Cmd μ ε) := []
  changed : Bool := false
  reopen : List WindowKey := []
  added : List Owner := []
  /-- Native transports can consume clipboard receipts in one in-flight slot.
  The next clipboard command and its suffix remain at the producer. -/
  serializeClipboard : Bool := false
  clipboard : Option (Owner × Commands.Receipt μ ε) := none
  /-- Who starts the frames of the next clock input. A host paced by its display sets this. -/
  drive : Scheduler.Drive := .grid

/-- Continue without fresh input until this becomes false. Blocked commands
alone wait for capacity, without busy polling. -/
def Machine.busy (m : Machine σ μ ε ρ lim) : Bool := !m.todo.isEmpty

private def opening (cfg : Runtime.Config μ lim) (w : WindowSpec μ) : Result (Runtime.Config μ lim) := do
  let scale := cfg.context.scale
  let logical := fun n : Nat => Len.ofRat ((n : Rat) / scale.factor)
  let size ← w.options.openingSize ⟨logical cfg.target.w,logical cfg.target.h⟩ lim scale
  return {cfg with
    context.constraints := .tight size
    target.w := (scale.edge size.w).toNat, target.h := (scale.edge size.h).toNat
    target.force := true}

private def fresh (cfg : Runtime.Config μ lim) (now : Instant) (a : Appearance) :
    WindowState μ lim :=
  let h : Host.State μ lim := {}
  {cfg,model := (),dirty := true,
   host := {h with clock.now := now,route.activation := Activation.State.initial.tick lim now},
   animation.clock.now := now,animation.forceReduce := a.reduceMotion}

private def localSubs (subs : List (Sub μ)) := subs.filter fun
  | .every .. | .frames .. | .appearance .. => false
  | _ => true

private def register (s : State σ μ lim) (subs : List (Sub μ)) : State σ μ lim × List Error :=
  let g := s.global
  let (timers,blocked) := Host.reconcile g.commands.timers g.clock.now subs
  let armed := if Host.animation subs then {g with frameAnchor := g.frameAnchor <|> some g.clock.now}
    else {g with frameAnchor := none,clock.lastFrame := none}
  let errors := if blocked.isEmpty then [] else
    [.limitExceeded .eventQueue (lim.eventQueue + blocked.length) lim.eventQueue]
  ({s with subscriptions := subs,global := {armed with commands.timers := timers}},errors)

-- Capture commands in reverse order until the final input portion. Only
-- then execute them, behind the older unissued suffix, with the right ledger.
private def capture (p : Program σ μ ε ρ) : Program (σ × List (Cmd μ ε)) μ ε ρ where
  init := ((p.init.1,[]),[])
  update msg acc :=
    let (model,cmds) := p.update msg acc.1
    ((model,cmds.reverseAux acc.2),[])
  scene m := p.scene m.1
  onEffect := p.onEffect

private def drain (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) :
    Machine σ μ ε ρ lim × Output μ ε := Id.run do
  let s := m.state
  let w := {w with host.route.activation := w.host.route.activation.reserve s.serial}
  let current : Runtime.State (σ × List (Cmd μ ε)) μ lim := {w with model := (s.model,[])}
  let incoming := Runtime.receiveInput (capture p) current e
  let work := Runtime.update mode (capture p) current incoming [] e m.drive
  let (model,cmds) := work.state.model
  let next : WindowState μ lim := {work.state with model := ()}
  let more := if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: m.todo
    else if !next.host.queue.items.isEmpty then (o,.pump) :: m.todo else m.todo
  let staged := cmds.foldr (fun c acc => (o,c) :: acc) m.staged
  let state := {s with model,windows := s.windows.insert o next,serial := next.host.route.activation.issued}
  return ({m with
      state,staged,todo := more,
      changed := m.changed || !(mode.application work.processed).isEmpty},
    {processed := work.processed.map (o,·),events := incoming.events.map (o,·),
     errors := (incoming.errors ++ work.errors).toArray,refused := work.refused.toArray})

-- The application may still emit a farewell effect or quit from onDisappear.
-- Such an effect has a fresh ID but no live response channel. No retired
-- owner can create a task, focus a node or borrow another window's activation.
private def retired (s : State σ μ lim) (o : Owner) (cmd : Cmd μ ε) (out : Output μ ε) :
    State σ μ lim × Output μ ε :=
  let reason := Error.notFound "retired command window"
  let (next,request,errors) : State σ μ lim × Commands.Request μ ε × Array Error :=
    match cmd with
    | .app e => ({s with nextEffect := s.nextEffect+1},.app s.nextEffect e,out.errors)
    | .quit => ({s with stopping := true},.quit,out.errors)
    | _ => (s,.denied reason,out.errors.push reason)
  (next,{out with records := out.records.push (o,⟨cmd,request⟩),errors})

-- No window has pending messages at this point. Commands, including retries,
-- see the exact activation ledger of their source window and the latest clock.
private def flush (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε := Id.run do
  let mut s := m.state
  let mut out := out
  let cmds := m.pending ++ m.staged.reverse
  let mut count : Nat := 0
  let mut clipboard := m.clipboard
  for (o,c) in cmds do
    if let some w := s.windows[o]?.filter (fun _ => s.roster.live o) then
      if m.serializeClipboard && clipboard.isSome && Clipboard.command c then break
      let w := {w with host.commands.nextTask := s.nextTask,host.commands.nextEffect := s.nextEffect}
      let unit : Program Unit μ ε ρ := {
        init := ((),[]), update := fun _ _ => ((),[]),scene := fun _ => {toWindowSpec := s.declared.windows.head s.declared.nonempty} }
      let r := Runtime.update .ordinary unit w {state := w.host} [c]
      if !r.issued.retry.isEmpty then break
      s := {s with
        windows := s.windows.insert o r.state,stopping := s.stopping || r.issued.quit
        nextTask := r.issued.state.nextTask,nextEffect := r.issued.state.nextEffect}
      for receipt in r.issued.records do
        if m.serializeClipboard && Clipboard.accepted receipt.request then
          clipboard := some (o,receipt)
        else
          out := {out with records := out.records.push (o,receipt)}
      -- A clipboard command that waited for its slot is refused through its
      -- receipt alone. Preserve other errors.
      let errors := if m.serializeClipboard && Clipboard.command c then
          r.issued.errors.foldl List.erase r.errors
        else r.errors
      out := {out with errors := out.errors ++ errors.toArray,refused := out.refused ++ r.refused.toArray}
    else if m.serializeClipboard && Clipboard.command c then
      out := {out with records := out.records.push (o,⟨c,.denied (.notFound "retired clipboard window")⟩)}
    else
      let (next,receipt) := retired s o c out
      s := next
      out := receipt
    count := count+1
  return ({m with state := s,clipboard,pending := cmds.drop count,staged := []},out)

private def merge (a b : Scheduler.Plan) : Scheduler.Plan :=
  ⟨a.frame || b.frame, (a.wakeAt.toList ++ b.wakeAt.toList).min?⟩

/-- The earliest application or window wake. No quiescent window polls. -/
def plan (m : Machine σ μ ε ρ lim) : Scheduler.Plan :=
  let s := m.state
  if m.busy then ⟨true,some s.global.clock.now⟩ else
  if s.stopping then ⟨false,none⟩ else
  let base := Host.plan s.cfg.host s.subscriptions s.global false false
  s.roster.owners.foldl (fun acc o =>
    match s.windows[o]? with
    | some w => merge acc (Runtime.schedule w [])
    | none => acc) base

/-- Something wants continuous frames: a frame observer, or a live track in some window. -/
def animating (m : Machine σ μ ε ρ lim) : Bool :=
  !m.state.stopping && (m.state.global.frameAnchor.isSome || m.state.roster.owners.any fun o =>
    m.state.windows[o]?.any (·.animation.clock.lastFrame.isSome))

/-- As `plan`, without the frames of animations, for a host that starts those itself. -/
def otherPlan (m : Machine σ μ ε ρ lim) : Scheduler.Plan :=
  let s := m.state
  if m.busy then ⟨true,some s.global.clock.now⟩ else
  if s.stopping then ⟨false,none⟩ else
  s.roster.owners.foldl (fun acc o =>
    match s.windows[o]? with
    | some w => merge acc (Host.plan w.cfg.host [] w.host w.dirty false)
    | none => acc) (Host.plan s.cfg.host [] s.global false false)

private def notice (out : Output μ ε) (o : Owner) (post : Runtime.Publication Unit μ lim) :
    Output μ ε :=
  {out with
    errors := out.errors ++ post.errors.toArray
    cancelTasks := out.cancelTasks ++ (post.cancelTasks.map (o,·)).toArray}

private def again (o : Owner) (post : Runtime.Publication Unit μ lim) :
    Option (Owner × HostInput μ ρ) :=
  if !post.retry.isEmpty then some (o,.retry post.retry)
  else if !post.state.host.queue.items.isEmpty then some (o,.pump)
  else none

private def nextDelta (s : State σ μ lim) (declared : WindowSet μ)
    (reopen : List WindowKey) : Delta μ :=
  let close := s.roster.owners.filter fun o => s.stopping || (s.windows[o]?.any (·.closing))
  WindowRoster.reconcile s.roster (if s.stopping then s.declared else declared)
    {close,reopen := if s.stopping then [] else reopen}

private def arrange (s : State σ μ lim) (delta : Delta μ) :
    Result (Array (Slot μ × WindowState μ lim)) := do
  let mut live := #[]
  for (slot,prev) in delta.attach s.windows do
    let w ← match prev with
      | some prev => pure prev
      | none => do
        let cfg ← opening s.cfg slot.window
        pure (fresh cfg s.global.clock.now s.appearance)
    live := live.push (slot,w)
  return live

private def candidate (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Result (WindowSet μ × Delta μ × Array (Slot μ × WindowState μ lim)) := do
  let s := m.state
  let ws ← if m.changed && !s.stopping then p.windows s.model lim s.cfg.context.scale
    else pure s.declared
  let d := nextDelta s ws m.reopen
  return (ws,d,← arrange s d)

-- Retired states remain accessible only to internal departure continuations.
-- Drain those before the arrival callbacks from the newly published windows.
private def publish (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε := Id.run do
  let s := m.state
  let (declared,delta,slots,failed) := match candidate p m with
    | .ok (ws,d,slots) => (ws,d,slots,none)
    | .error err =>
      let d := nextDelta s s.declared []
      let slots := (d.attach s.windows).filterMap fun (x : Slot μ × Option (WindowState μ lim)) => Option.map (x.1,·) x.2
      (s.declared,d,slots.toArray,some err)
  let stopping := s.stopping || delta.slots.isEmpty
  let changed := m.changed && failed.isNone
  let subs := if stopping then [] else if changed || !m.added.isEmpty then p.subscriptions s.model
    else s.subscriptions
  let (base,errors) := if changed || stopping || !m.added.isEmpty then register s subs else (s,[])
  let mut out := {out with
    -- Init commands can close a window before its first backend announcement.
    removed := if m.added.isEmpty then delta.removed else []
    added := m.added.filter delta.state.live ++ delta.added
    errors := out.errors ++ (failed.toList ++ errors).toArray}
  let mut todo := []
  let mut windows : Std.HashMap Owner (WindowState μ lim) := ∅
  for o in delta.removed do
    if let some w := s.windows[o]? then
      let post := Runtime.shutdown w
      out := notice out o post
      if let some action := again (ρ := ρ) o post then
        todo := action :: todo
        windows := Std.HashMap.insert windows o post.state
  let native := localSubs subs
  for (slot,w) in slots do
    let o := slot.owner
    let post : Runtime.Publication Unit μ lim := if failed.isSome then
        {state := {w.rollbackScale with dirty := false, cfg.target.force := false,focus := none}}
      else if changed || w.dirty || w.cfg.target.force || w.focus.isSome then
        Runtime.publishWindow mode {w with dirty := changed || w.dirty} slot.window native
      else {state := w}
    windows := windows.insert o post.state
    out := notice out o post
    if post.published then
      let frame := Frame.mk o post.state.title slot.window.options post.ops post.state.host.route.focus
      out := {out with frames := out.frames.push frame}
    if let some action := again (ρ := ρ) o post then todo := action :: todo
  let state := {base with declared,roster := delta.state,windows,stopping}
  let next : Machine σ μ ε ρ lim := {m with
    state, todo := todo.reverse,changed := false,reopen := [],added := []}
  -- A close frees capacity. Resolve an orphaned head before waiting on the host.
  if next.pending.head?.any (fun (x : Owner × Cmd μ ε) => !delta.state.live x.1) then
    if next.busy then return (next,out)
    if let some first := delta.state.owners.head? then
      return ({next with todo := [(first,.pump)]},out)
    return flush next out
  return (next,out)

private def finish (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let done := m.state.stopping && !m.busy && m.pending.isEmpty && m.state.roster.order.isEmpty
  (m,{out with plan := plan m,exit := if done then some 0 else none})

/-- One shared message budget. The owner-tagged command suffix is retried
after admitting completions. Only a settled input can publish or close. -/
def resume (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ := .ordinary) : Machine σ μ ε ρ lim × Output μ ε := Id.run do
  let (m,out) := match m.todo with
    | [] => (m,({} : Output μ ε))
    | (o,e) :: tail =>
      let m := {m with todo := tail}
      match m.state.windows[o]? with
      | some w => drain mode p m o e w
      | none => (m,{errors := #[.notFound "window continuation"]})
  if m.busy then return finish m out
  let (m,out) := flush m out
  let s := m.state
  let redraw := s.roster.owners.any fun o => s.windows[o]?.any fun w =>
    w.dirty || w.cfg.target.force || w.closing || w.focus.isSome
  if !redraw && !m.changed && !s.stopping && m.added.isEmpty && m.reopen.isEmpty &&
      s.windows.size == s.roster.order.length then return finish m out
  let (m,out) := publish mode p m out
  return finish m out

private def target (m : Machine σ μ ε ρ lim) (o : Owner) (e : HostInput μ ρ) :
    Result (Machine σ μ ε ρ lim) :=
  if m.state.roster.live o then .ok {m with todo := [(o,e)]}
  else .error (.notFound "retired window owner")

-- A clock or input turn can replace a node between the D-Bus call and
-- this delivery. Never apply an edit based on old contents or coordinates.
private def assist (m : Machine σ μ ε ρ lim) (o : Owner) (a : Assist) :
    Machine σ μ ε ρ lim := Id.run do
  let s := m.state
  if s.stopping || !s.roster.live o then return m
  let some w := s.windows[o]? | return m
  if w.closing || w.closed then return m
  let some root := w.host.route.root | return m
  let token := Lifecycle.Owner.mk a.expected.id a.birth
  if Lifecycle.owner? w.host.route.session token.id != some token then return m
  let policy := w.accessibilityPolicy
  let some node := (A11y.nodes root).find? (·.id == token.id) | return m
  if A11y.describe w.host.route.focus policy node != a.expected then return m
  let .ok (reply,animation) := A11y.performTransaction root token.id a.request policy | return m
  match reply with
  | .message msg => return {m with todo := [(o,.retry [⟨msg,some token,animation⟩])]}
  | .focus id =>
    let windows := s.windows.insert o {w with focus := some id,dirty := true}
    return {m with state.windows := windows}

private def acceptInput (m : Machine σ μ ε ρ lim) (input : Input μ ρ) :
    Result (Machine σ μ ε ρ lim × List Error) := do
  let s := m.state
  let owners := s.roster.owners
  let some first := owners.head? | throw (.notFound "application has exited")
  match input with
  | .native o e =>
    let m ← target m o (.native e)
    let disconnected := match e with | .window .disconnected => true | _ => false
    return ({m with state.stopping := disconnected},[])
  | .assist o a => return (assist m o a,[])
  | .service o msg => return (← target m o (.retry [⟨msg,none,none⟩]),[])
  | .scale o value => return (← target m o (.scale value),[])
  | .taskDone o id msg => return (← target m o (.taskDone id msg),[])
  | .effectDone o id value => return (← target m o (.effectDone id value),[])
  | .acknowledge o id => return (← target m o (.acknowledge id),[])
  | .clock now =>
    let g := Host.clock s.cfg.host s.subscriptions s.global now m.drive
    let ticks := g.state.queue.items.toList ++ g.retry
    let events := owners.map fun o => (o,HostInput.clock now)
    let todo := if ticks.isEmpty then events else events ++ [(first,.retry ticks)]
    return ({m with state.global := {g.state with queue := {}},todo},g.errors)
  | .appearance a =>
    let callbacks := (Route.appearance s.subscriptions a).map fun x => Host.Pending.mk x none none
    let events := owners.map fun o => (o,HostInput.appearance a)
    let todo := if callbacks.isEmpty then events else events ++ [(first,.retry callbacks)]
    -- Later arrivals and reopened windows inherit the same root environment.
    let env := a.install s.cfg.context.env
    return ({m with state.appearance := a,state.cfg.context.env := env,todo},[])
  | .reopen key =>
    if (s.declared.lookup key).isNone then throw (.notFound "undeclared window")
    return ({m with reopen := [key]},[])
  | .pump =>
    -- Layout may have repaired focus, hover or scrolling after the previous
    -- paint. Re-sample its installed route before repainting that window.
    let dirty := owners.filter fun o => s.windows[o]?.any (fun w => w.dirty)
    return ({m with todo := dirty.map (·,.pump)},[])
  | .quit => return ({m with state.stopping := true},[])

/-- Accept exactly one new host input. A stale address or a caller violating
the continuation protocol is an error with no changes to the machine. -/
def step (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (input : Input μ ρ)
    (mode : Runtime.Mode μ := .ordinary) : Result (Machine σ μ ε ρ lim × Output μ ε) := do
  if m.busy then throw (.invalidArgument "resume the pending window input first")
  let (m,errors) ← acceptInput m input
  let (next,out) := resume p m mode
  return (next,{out with errors := errors.toArray ++ out.errors})

/-- Resolve file targets only at a settled presentation of the exact live
window. Retry a busy machine after draining its previous input. -/
def Machine.fileTargets (m : Machine σ μ ε ρ lim) (owner : Owner) :
    Option (Route.FileTargets μ lim) := do
  guard (!m.busy && !m.state.stopping && m.state.roster.live owner)
  let w ← m.state.windows[owner]?
  guard (!w.closing)
  Route.fileTargets (Host.routing w.cfg.host w.subscriptions) w.host.route

/-- Hand a platform-confirmed drop to its exact owner after revalidation.
Use only on completion, once per transfer. On success call resume before
the next input. This ordinary queue item carries no activation or task. -/
def Machine.fileDrop (m : Machine σ μ ε ρ lim) (owner : Owner) (d : FileDrop.Drop lim) :
    Option (Machine σ μ ε ρ lim) := do
  let targets ← m.fileTargets owner
  let msg ← targets.deliver d
  return {m with todo := [(owner,.retry [⟨msg,none,none⟩])]}

/-- Completion leaves the entire state, including all activation ledgers,
unchanged and installs exactly one ordinary retry at the same owner. -/
theorem Machine.fileDrop_queued (m next : Machine σ μ ε ρ lim) (owner : Owner)
    (d : FileDrop.Drop lim) (success : m.fileDrop owner d = some next) :
    next.state = m.state ∧ ∃ f msg, m.fileTargets owner = some f ∧
      f.deliver d = some msg ∧ next.todo = [(owner,.retry [⟨msg,none,none⟩])] := by
  cases ht : m.fileTargets owner with
  | none => simp [fileDrop,ht] at success
  | some targets =>
    cases hm : targets.deliver d with
    | none => simp [fileDrop,ht,hm] at success
    | some msg =>
      simp [fileDrop,ht,hm] at success
      subst next
      exact ⟨rfl,targets,msg,rfl,hm,rfl⟩

/-- Release one occupied native slot after a wire response. A paste enters the
normal message budget without focus, activation or an effect ID. Stale owners
can release backpressure but cannot deliver into another generation. -/
def Machine.completeClipboard (m : Machine σ μ ε ρ lim) (owner : Owner) (msg : Option μ) :
    Result (Machine σ μ ε ρ lim) := do
  if m.busy || !(m.clipboard.any fun r => r.1 == owner) then
    throw (.invalidArgument "unexpected clipboard completion")
  let m := {m with clipboard := none}
  if let some message := msg then
    if m.state.roster.live owner && !m.state.stopping then
      return ← target m owner (.retry [⟨message,none,none⟩])
  return m

/-- Validate every declaration and initial size before launching any window.
Only the first slot receives the program's initial command batch. -/
def start (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ := .ordinary) (serializeClipboard := false) :
    Result (Machine σ μ ε ρ lim × Output μ ε) := do
  let (model,commands) := p.init
  let declared ← p.windows model lim cfg.context.scale
  let d := WindowRoster.reconcile empty declared
  let some first := d.added.head? | throw (.invalidArgument "empty window roster")
  let mut windows : Std.HashMap Owner (WindowState μ lim) := ∅
  for slot in d.slots do
    let w := fresh (← opening cfg slot.window) 0 {}
    windows := Std.HashMap.insert windows slot.owner w
  let state : State σ μ lim := {cfg,model,declared,roster := d.state,windows}
  return resume p {state,serializeClipboard,added := d.added,pending := commands.map (first,·)} mode

end LeanGtk.Windows

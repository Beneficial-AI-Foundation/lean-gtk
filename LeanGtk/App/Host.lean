import LeanGtk.App.Commands
import LeanGtk.App.Queue
import LeanGtk.App.Route
import LeanGtk.Event.SecureAction

/-! # Pure native host input (Plan.md §3.3, §4.1 S-7, §4.7 V-2/V-5/V-9, §4.11 C-1)

Each accepted input is routed once. A producer retains any unaccepted message
suffix and resubmits that suffix before new input. It must never resend the raw
event to recover overflow. The consumer folds bounded portions in order and
waits for the queue and suffix to clear before publishing the new model.
-/

namespace LeanGtk

/-- Ordinary messages have no owner. A scoped task completion keeps its lifetime
through retries until it reaches the application update boundary. -/
structure Host.Pending (μ : Type) where
  message : μ
  owner : Option Lifecycle.Owner := none
  animation : Option Animation := none

/-- One host input. Retry carries only the suffix previously returned by the
runtime. A pump drains pending work without generating a clock or input event. -/
inductive HostInput (μ ρ : Type) where
  /-- Raw bytes from a display server. A backend must decode them; the runtime itself answers with
  an error. -/
  | display (bytes : ByteArray)
  /-- A decoded key, pointer, text or window event. -/
  | native (event : RawEvent)
  /-- The current time in nanoseconds. An earlier time than before counts as no change. -/
  | clock (now : Instant)
  /-- The result of a background task. It is dropped if the task was cancelled or has already
  answered. -/
  | taskDone (id : TaskId) (message : μ)
  /-- The reply to an application effect. Unknown and repeated identifiers are ignored. -/
  | effectDone (id : EffectId) (response : ρ)
  /-- An application effect is finished and has no reply. -/
  | acknowledge (id : EffectId)
  /-- The desktop's appearance settings. -/
  | appearance (value : Appearance)
  /-- Host device density changed at unchanged physical window dimensions. The program hears the new
  logical size as `.resized` (`Runtime.State.heed`). -/
  | scale (value : Scale)
  /-- The text of the clipboard for the request `Commands.Request.fieldPaste ticket`. Without an open
  paste with this ticket it changes nothing. A host decodes the bytes of the clipboard with
  `Clipboard.decode` before, as for a command of the program. -/
  | pasted (ticket : Nat) (text : String)
  /-- Messages that the last step returned because the queue was full. -/
  | retry (pending : List (Host.Pending μ))
  /-- Go on with queued work, without new input. -/
  | pump

/-- The messages of an earlier input that this one brings back, because the queue had no room for them. -/
def HostInput.unread {μ ρ : Type} : HostInput μ ρ → List (Host.Pending μ)
  | .retry xs => xs
  | _ => []

/-- The messages that wait in the continuation of a host. -/
def HostInput.leftover {μ ρ : Type} (next : Option (HostInput μ ρ)) : List (Host.Pending μ) :=
  (next.map HostInput.unread).getD []

namespace Host

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Routing policy and frame cadence in nanoseconds. Secure observation and
permission checks are always supplied by the host. -/
structure Config (μ : Type) (lim : Limits) where
  routing : Route.Config μ lim SecureAction.State := {}
  interval : Duration := 16666667
  frameCap : Duration := 100000000

/-- Pure state shared by input handling, command processing and presentation. -/
structure State (μ : Type) (lim : Limits) where
  route : Route.State μ lim SecureAction.State := .initial {}
  commands : Commands.State μ lim := {}
  clock : Scheduler.Clock := {}
  queue : MsgQueue lim (Pending μ) := {}
  frameAnchor : Option Instant := none

/-- Results for the step coordinator. Retry belongs to the producer, outside
the bounded FIFO. Failed timer registrations identify the affected slots. -/
structure Output (μ : Type) (lim : Limits) where
  state : State μ lim
  retry : List (Pending μ) := []
  errors : List Error := []
  events : List Event := []
  cancelTasks : List TaskId := []
  blockedSlots : List Nat := []
  /-- What the text field with the keyboard asks of the clipboard. -/
  clips : List Route.Clip := []
  /-- Those of the errors that only say why a text was not inserted: a paste, or any text in a field for a
  secret. They end no driver. -/
  refused : List Error := []

/-- The commands of the keys for copy and cut in a field. They pass the same gate as the program's own. -/
def Output.writes {ε : Type} (o : Output μ lim) : List (Cmd μ ε) :=
  o.clips.filterMap fun
    | .write token text => some (.clipboardWrite token text)
    | .read _ => none

/-- The tickets of the pastes that a field asks for. No command stands for them. -/
def Output.reads (o : Output μ lim) : List Nat :=
  o.clips.filterMap fun
    | .read ticket => some ticket
    | .write .. => none

/-- They are clipboard writes and nothing else. -/
theorem Output.writes_only {ε : Type} (o : Output μ lim) (c : Cmd μ ε) (h : c ∈ o.writes) :
    ∃ token text, c = .clipboardWrite token text := by
  obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp h
  cases x with
  | write token text => cases eq; exact ⟨token,text,rfl⟩
  | read _ => cases eq

/-- Publish a new model only after this input's queued and deferred work is done. -/
def Output.settled (o : Output μ lim) : Bool :=
  o.retry.isEmpty && o.state.queue.items.isEmpty

/-- Check the lifetime again at consumption in case the presentation changed
after the completion arrived. -/
def Pending.deliver (session : Lifecycle.Session μ) (m : Pending μ) : Option μ :=
  if Commands.live session m.owner then some m.message else none

/-- Offer the longest prefix that fits in the remaining space. -/
def offer (s : State μ lim) (xs : List (Pending μ)) : Output μ lim :=
  let room := lim.eventQueue - s.queue.items.size
  let items := s.queue.items ++ (xs.take room).toArray
  let q : MsgQueue lim (Pending μ) := ⟨items, by
    have bound := s.queue.bounded
    simp only [items,Array.size_append,List.size_toArray,List.length_take,room]
    omega⟩
  { state := {s with queue := q}, retry := xs.drop room }

/-- Enqueue unscoped application messages in dispatch order. -/
def enqueue (s : State μ lim) (xs : List μ) : Output μ lim :=
  offer s (xs.map fun m => {message := m})

/-- Enqueue messages and their requests as indivisible entries. -/
def enqueueTransactions (s : State μ lim) (xs : List (μ × Option Animation)) : Output μ lim :=
  offer s (xs.map fun x => Pending.mk x.1 none x.2)

/-- Nothing to say leaves the state as it is. -/
theorem enqueue_nil (s : State μ lim) : enqueue s [] = {state := s} := by
  simp [enqueue,offer]

/-- The next work portion and the state after removing its FIFO prefix. -/
structure Portion (μ : Type) (lim : Limits) where
  state : State μ lim
  items : Array (Pending μ)

/-- Live messages from this portion, in order, with no stale callbacks. -/
def Portion.messages (p : Portion μ lim) : List μ :=
  p.items.toList.filterMap (Pending.deliver p.state.route.session)

/-- Each accepted message paired with its specific request, in update order.
Filter revoked owners before the caller decides how to animate a publication. -/
def Portion.transactions (p : Portion μ lim) : List (μ × Option Animation) :=
  p.items.toList.filterMap fun x =>
    (x.deliver p.state.route.session).map (·,x.animation)

/-- Transaction-aware consumers deliver exactly the same live messages. -/
theorem Portion.transaction_messages (p : Portion μ lim) :
    p.transactions.map Prod.fst = p.messages := by
  simp [transactions,messages,List.map_filterMap,Function.comp_def]

/-- Remove at most one message budget. A rejected stale completion consumes
one slot of this portion so it cannot force an unbounded scan. -/
def drain (s : State μ lim) : Portion μ lim :=
  let (items,q) := s.queue.drainFrame
  ⟨{s with queue := q},items⟩

/-- Remove one budget from an input result, keeping diagnostics and retry data. -/
def Output.take (o : Output μ lim) : List μ × Output μ lim :=
  let part := drain o.state
  (part.messages,{o with state := part.state})

/-- A producer may retry exactly the returned suffix, without replay or loss. -/
theorem offer_order (s : State μ lim) (xs : List (Pending μ)) :
    (offer s xs).state.queue.items.toList ++ (offer s xs).retry = s.queue.items.toList ++ xs := by
  simp [offer,List.append_assoc]

/-- One portion contains the oldest entries, including any later revoked ones. -/
theorem drain_order (s : State μ lim) :
    (drain s).items.toList ++ (drain s).state.queue.items.toList = s.queue.items.toList ∧
    (drain s).messages.length ≤ lim.msgsPerFrame := by
  obtain ⟨len,ord⟩ := s.queue.drain_spec lim.msgsPerFrame
  refine ⟨ord, Nat.le_trans (List.length_filterMap_le ..) ?_⟩
  rw [Array.length_toList]
  exact Nat.le_trans (Nat.le_of_eq len) (Nat.min_le_left _ _)

/-- Install the secure monitor and the current model's subscriptions together. -/
def routing (cfg : Config μ lim) (subs : List (Sub μ)) :
    Route.Config μ lim SecureAction.State :=
  { cfg.routing with
    secure := fun id => id.secureDefault || cfg.routing.secure id
    subscriptions := subs, observe := SecureAction.observe, permit := SecureAction.permit
    clear := SecureAction.clear }

private def routed (s : State μ lim) (r : Route.Output μ lim SecureAction.State) :
    Output μ lim :=
  { enqueueTransactions {s with route := r.state} r.emissions with
    errors := r.errors, events := r.events, clips := r.clips
    refused := r.errors.filter (· == .secretRefused) }

/-- Process one native event directly. No intermediate pointer sample can be
coalesced away before hit testing and secure dwell observation. -/
def native (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (e : RawEvent) :
    Output μ lim :=
  routed s (Route.native (routing cfg subs) s.route s.clock.now e)

/-- Give the text of the clipboard to the field that asked for it. A text that is refused is reported,
and the driver goes on. -/
def pasted (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (ticket : Nat) (text : String) :
    Output μ lim :=
  let r := Route.pasted (routing cfg subs) s.route ticket text
  {routed s r with refused := r.errors}

/-- Run geometric cancellation only once the new scale has a renderable
frame. The following presentation restarts dwell in the new geometry. -/
def rescale (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (ratio : Option Rat) : Output μ lim :=
  match ratio with
  | none => {state := s}
  | some k =>
    let out := Route.rescale (routing cfg subs) s.route k
    routed s {out with state.gate := {}}

/-- A scale change cannot mint activation or advance a node lifetime. -/
theorem rescale_preserves (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (ratio : Option Rat) :
    (rescale cfg subs s ratio).state.route.activation = s.route.activation ∧
    (rescale cfg subs s ratio).state.route.session = s.route.session ∧
    (ratio.isSome → (rescale cfg subs s ratio).state.route.grab = none) := by
  cases ratio
  · exact ⟨rfl,rfl,by simp⟩
  · exact ⟨rfl,rfl,fun _ => rfl⟩

/-- Retain a one-shot, or update the payload of a surviving periodic timer
without moving its deadline. Changed intervals get a fresh registration. -/
def retain (subs : List (Sub μ)) (t : Scheduler.Timer μ) : Option (Scheduler.Timer μ) :=
  match t.recurring with
  | none => some t
  | some (i,d) =>
    match subs[i]? with
    | some (.every period m) => if d == max 1 period then some {t with message := m} else none
    | _ => none

/-- Reconcile periodic subscriptions by declaration slot and effective interval.
One-shot commands share the capacity. A blocked slot is reported for retry at
the next presentation or clock notification. -/
def reconcile (q : Scheduler.Timers lim μ) (now : Instant) (subs : List (Sub μ)) :
    Scheduler.Timers lim μ × List Nat := Id.run do
  let mut timers : Scheduler.Timers lim μ :=
    ⟨q.entries.filterMap (retain subs), Nat.le_trans (List.length_filterMap_le ..) q.bounded⟩
  let mut blocked := []
  for (slot,d,msg) in Route.periodic subs do
    if !timers.entries.any (fun t => t.recurring.map Prod.fst == some slot) then
      let (next,rest) := timers.every now slot d msg
      timers := next
      if rest.isSome then blocked := slot :: blocked
  return (timers,blocked.reverse)

private theorem reconcile_loop {α β : Type} (xs : List α) (r : β × List Nat)
    (f : α → β × List Nat → ForInStep (β × List Nat))
    (one : ∀ x r, ∃ next, f x r = .yield next ∧ next.2.length ≤ r.2.length + 1) :
    (forIn (m := Id) xs r f).2.length ≤ r.2.length + xs.length := by
  induction xs generalizing r with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨next,step,grows⟩ := one x r
    have eq : forIn (m := Id) (x :: xs) r f = forIn (m := Id) xs next f := by
      rw [List.forIn_cons,step]; rfl
    rw [eq,List.length_cons]
    exact Nat.le_trans (ih next) (by omega)

/-- Only periodic subscriptions can be blocked, each once. -/
theorem reconcile_blocked (q : Scheduler.Timers lim μ) (now : Instant) (subs : List (Sub μ)) :
    (reconcile q now subs).2.length ≤ subs.length := by
  have few : (Route.periodic subs).length ≤ subs.length :=
    Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  refine Nat.le_trans ?_ few
  unfold reconcile
  generalize Route.periodic subs = slots
  simp only [Id.run,bind,pure]
  generalize (⟨q.entries.filterMap (retain subs),_⟩ : Scheduler.Timers lim μ) = timers
  rw [List.length_reverse]
  refine Nat.le_trans (reconcile_loop slots (timers,[]) _ fun x r => ?_) (by simp)
  repeat' split
  all_goals exact ⟨_,rfl,by simp⟩

private def fires (now : Instant) (q : Scheduler.Timers lim μ) (rev : List μ) :
    List (Scheduler.Timer μ) → Scheduler.Timers lim μ × List μ
  | [] => (q,rev.reverse)
  | _ :: rest =>
    match q.fire now with
    | none => (q,rev.reverse)
    | some (msg,next) => fires now next (msg :: rev) rest

/-- Deliver due timers by deadline and registration order. Each initial entry
can fire at most once because periodic timers rearm strictly after this sample. -/
def due (q : Scheduler.Timers lim μ) (now : Instant) : Scheduler.Timers lim μ × List μ :=
  fires now q [] q.entries

/-- A frame observer is continuous demand while it appears in subscriptions. -/
def animation (subs : List (Sub μ)) : Bool := subs.any fun
  | .frames _ => true
  | _ => false

-- A subscription starts at its first presentation. Unrelated commits do not
-- move the first deadline, and resubscription starts with a zero frame delta.
private def arm (s : State μ lim) (subs : List (Sub μ)) : State μ lim :=
  if animation subs then {s with frameAnchor := s.frameAnchor <|> some s.clock.now}
  else {s with frameAnchor := none, clock.lastFrame := none}

/-- The host clock with the start of the last subscribed frame, or of the subscription, as its
last frame. -/
def State.paced (s : State μ lim) : Scheduler.Clock := {s.clock with lastFrame := s.frameAnchor}

private def sampleFrame (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (drive : Scheduler.Drive) : State μ lim × List μ :=
  match s.frameAnchor,drive.pace s.paced cfg.interval with
  | some anchor,some pace =>
    -- On the grid: due from the next grid point on, however late the last frame was.
    if s.clock.now < anchor + pace then (s,[]) else
      let (clock,info) := drive.publish s.clock cfg.interval cfg.frameCap
      ({s with clock, frameAnchor := some clock.now}, Route.frames subs info)
  | _,_ => (s,[])

private def register (s : State μ lim) (subs : List (Sub μ)) : State μ lim × List Nat :=
  let (timers,blocked) := reconcile s.commands.timers s.clock.now subs
  (arm {s with commands.timers := timers} subs,blocked)

private def report (out : Output μ lim) (blocked : List Nat) : Output μ lim :=
  if blocked.isEmpty then out else
    { out with
      blockedSlots := blocked
      errors := out.errors ++ [.limitExceeded .eventQueue (lim.eventQueue + blocked.length)
        lim.eventQueue] }

/-- Sample time once. Process held gestures, ready timers and at most one frame
sample in that order. Time never regresses even when host readings do. -/
def clock (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (time : Instant)
    (drive : Scheduler.Drive := .grid) : Output μ lim :=
  let c := s.clock.tick time
  let routedClock := Route.clock (routing cfg subs) s.route c.now
  let (current,_) := reconcile s.commands.timers c.now subs
  let (timers,ticks) := due current c.now
  let next := {s with route := routedClock.state, clock := c, commands.timers := timers}
  let (armed,blocked) := register next subs
  let (ready,frames) := sampleFrame cfg subs armed drive
  let out := enqueueTransactions ready (routedClock.emissions ++ (ticks ++ frames).map (·,none))
  report {out with errors := routedClock.errors} blocked

/-- A clock sample asks nothing of the clipboard. -/
theorem clock_clips (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (time : Instant)
    (drive : Scheduler.Drive := .grid) : (clock cfg subs s time drive).clips = [] := by
  unfold clock report
  dsimp only
  split <;> rfl

/-- Advance the committed lifetime roster, retire dead tasks and synchronize
subscriptions. Every presentation rechecks secure dwell and pointer ownership. `fresh` is that of `Route.present`. -/
def present (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) (fresh : Bool := true) : Output μ lim :=
  let r := Route.present (routing cfg subs) s.route s.clock.now root fresh
  let (commands,dead) := Commands.cancelDead r.state.session s.commands
  let (next,blocked) := register {s with commands} subs
  report {routed next r with cancelTasks := dead} blocked

variable {fresh : Bool}

/-- End all lifetimes and retire every outstanding task, effect and timer.
Keep monotone id counters so a late response cannot match a new request. -/
def close (cfg : Config μ lim) (s : State μ lim) : Output μ lim :=
  let r := Route.close (routing cfg []) s.route
  let (cancelled,all) := Commands.cancelAll s.commands
  let commands := {cancelled with timers := {}, effects := [], effectsBound := by simp}
  { routed (arm {s with commands} []) r with cancelTasks := all }

/-- Take the view away (`Route.withdraw`). The tasks of its views are given up. The window keeps its subscriptions, its timers
and its other tasks. The messages `first` go before those of the departing views. -/
def withdraw (cfg : Config μ lim) (s : State μ lim) (first : List μ := []) : Output μ lim :=
  let r := Route.withdraw (routing cfg []) s.route
  let (commands,dead) := Commands.cancelDead r.state.session s.commands
  {routed {s with commands} {r with emissions := Route.plain first ++ r.emissions} with cancelTasks := dead}

/-- Take the earliest wake for due work, the next continuous frame, or a
pending gesture timeout. Timers alone do not request immediate painting. -/
def plan (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (dirty pending : Bool) : Scheduler.Plan :=
  let d : Scheduler.Demand :=
    { dirty, animating := animation subs, pending := pending || !s.queue.items.isEmpty }
  let base := Scheduler.plan s.paced (s.paced.gridPace cfg.interval) d s.commands.timers
  match Route.deadline s.route with
  | none => base
  | some t =>
    let wake := max s.clock.now t
    { base with wakeAt := some (min wake (base.wakeAt.getD wake)) }

/-- Admit a task response only once, and attach the original job's owner to
the pending message. Delivery checks the lifetime again after backpressure. -/
def taskDone (s : State μ lim) (id : TaskId) (message : μ) : Output μ lim :=
  let job := s.commands.jobs.find? (fun j => j.id == id)
  let (commands,msg) := Commands.taskDone s.route.session s.commands id message
  offer {s with commands} (msg.toList.map fun m => ⟨m,job.bind Commands.Job.owner,none⟩)

/-- Apply the host's effect decoder only to a live, unacknowledged identifier. -/
def effectDone (p : Program σ μ ε ρ) (s : State μ lim) (id : EffectId) (response : ρ) :
    Output μ lim :=
  let (commands,msg) := Commands.effectDone p s.commands id response
  enqueue {s with commands} msg.toList

/-- Interpret one host input against the currently published model. Native
display bytes are reserved for a wire protocol decoder in the backend layer.
The subscriptions of `p` are taken as they are. `Runtime.receiveInput` gives
those that the window has installed, in which `Sub.inWindow` is resolved. -/
def input (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim) :
    HostInput μ ρ → Output μ lim
  | .native e => native cfg (p.subscriptions model) s e
  | .clock now => clock cfg (p.subscriptions model) s now
  | .taskDone id msg => taskDone s id msg
  | .effectDone id response => effectDone p s id response
  | .acknowledge id => { state := {s with commands := (Commands.acknowledge s.commands id).1} }
  | .appearance a => enqueue s (Route.appearance (p.subscriptions model) a)
  | .pasted ticket text => pasted cfg (p.subscriptions model) s ticket text
  | .retry xs => offer s xs
  | .pump | .scale _ => {state := s}
  | .display bytes =>
    let err := if bytes.size > lim.displayReply then
        Error.limitExceeded .displayReply bytes.size lim.displayReply
      else .unsupported "native host requires decoded display events"
    {state := s, errors := [err]}

/-- Only a native input reports events. In particular a timer firing or a
paste completing may send messages to the program but adds no validated events. -/
theorem input_events (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim)
    (s : State μ lim) (i : HostInput μ ρ) :
    (input p model cfg s i).events = match i with
      | .native raw => (Validator.run lim s.route.stream [raw]).events
      | _ => [] := by
  cases i with
  | clock t =>
    simp only [input,clock,report]
    split <;> rfl
  | pasted ticket text =>
    simp only [input,pasted,routed,Route.pasted]
    repeat' split
    all_goals rfl
  | _ => rfl

/-- Every refusal of a paste is reported as an error too. -/
theorem input_refused (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (e : HostInput μ ρ) : (input p model cfg s e).refused.Sublist (input p model cfg s e).errors := by
  cases e with
  | clock now =>
    have : (clock cfg (p.subscriptions model) s now).refused = [] := by
      unfold clock report
      dsimp only
      split <;> rfl
    show (clock cfg (p.subscriptions model) s now).refused.Sublist _
    rw [this]
    exact List.nil_sublist _
  | pasted _ _ => exact List.Sublist.refl _
  | native _ => exact List.filter_sublist
  | _ => exact List.nil_sublist _

/-- A text that a field for a secret refuses is no failure of an input, so it ends no driver. -/
theorem input_secret (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (e : HostInput μ ρ) (native : ∀ now, e ≠ .clock now) :
    .secretRefused ∉ Commands.failures (input p model cfg s e).errors (input p model cfg s e).refused := by
  have all (xs : List Error) : xs.count .secretRefused - (xs.filter (· == .secretRefused)).count .secretRefused = 0 := by
    rw [List.count_filter (by rfl),Nat.sub_self]
  rw [← List.count_eq_zero,Commands.count_failures]
  cases e with
  | clock now => exact absurd rfl (native now)
  | native _ => exact all _
  | pasted _ _ => exact Nat.sub_self _
  | display bytes =>
    simp only [input]
    split <;> rfl
  | _ => rfl

/-- No retry event changes validation, activation, dwell, timers or job ownership. -/
theorem retry_preserves (s : State μ lim) (xs : List (Pending μ)) :
    (offer s xs).state.route = s.route ∧ (offer s xs).state.clock = s.clock ∧
    (offer s xs).state.commands = s.commands := ⟨rfl,rfl,rfl⟩

/-- Draining and retaining the retry suffix partitions the original ordered stream.
A pending suffix always means the bounded queue was full at admission. -/
theorem partition (s : State μ lim) (xs : List (Pending μ)) :
    let o := offer s xs
    (drain o.state).items.toList ++ (drain o.state).state.queue.items.toList ++ o.retry =
      s.queue.items.toList ++ xs ∧
    (o.retry ≠ [] → o.state.queue.items.size = lim.eventQueue) := by
  refine ⟨?_,?_⟩
  · rw [(drain_order _).1,offer_order]
  · intro h
    have cap := s.queue.bounded
    simp only [offer,Array.size_append,List.size_toArray,List.length_take] at *
    have more : lim.eventQueue - s.queue.items.size < xs.length := by
      apply Nat.lt_of_not_ge
      intro hle
      exact h (List.drop_eq_nil_of_le hle)
    omega

/-- Every callback actually returned to update is still live in this session. -/
theorem message_live (s : State μ lim) (m : μ) (h : m ∈ (drain s).messages) :
    ∃ x ∈ (drain s).items.toList, x.message = m ∧ Commands.live s.route.session x.owner := by
  obtain ⟨x,hx,hmsg⟩ := List.mem_filterMap.mp h
  refine ⟨x,hx,?_⟩
  unfold Pending.deliver at hmsg
  split at hmsg
  · next hl => exact ⟨Option.some.inj hmsg,hl⟩
  · contradiction

/-- The ordered pending stream after native input includes every routed message.
The exact validator and activation state are retained even if the queue fills. -/
theorem native_state (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (e : RawEvent) :
    let out := native cfg subs s e
    let r := Route.native (routing cfg subs) s.route s.clock.now e
    out.state.route = r.state ∧ out.events = r.events ∧
    out.state.queue.items.toList ++ out.retry =
      s.queue.items.toList ++ (r.emissions.map fun x => Pending.mk x.1 none x.2) ∧
    Validator.Valid lim s.route.stream out.events out.state.route.stream ∧
    out.state.route.activation = out.events.foldl (fun a ev => (a.observe ev).1)
      (s.route.activation.tick lim s.clock.now) := by
  have hv := Route.batch_state (routing cfg subs) s.route s.clock.now [e]
  let r := Route.native (routing cfg subs) s.route s.clock.now e
  exact ⟨rfl,rfl,offer_order {s with route := r.state} _,hv.1,hv.2.2⟩

/-- Quiescent state has no reason to draw or wake. -/
theorem idle (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (noFrames : animation subs = false) (empty : s.queue.items.isEmpty)
    (timers : s.commands.timers.deadline = none) (gesture : Route.deadline s.route = none) :
    plan cfg subs s false false = ⟨false,none⟩ := by
  simp [plan,gesture,Scheduler.plan,noFrames,empty,timers]

private theorem register_route (s : State μ lim) (subs : List (Sub μ)) :
    (register s subs).1.route = s.route := by
  simp only [register,arm]
  split <;> rfl

private theorem sample_route (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (drive : Scheduler.Drive) : (sampleFrame cfg subs s drive).1.route = s.route := by
  unfold sampleFrame
  split
  · split <;> rfl
  · rfl

private theorem report_state (out : Output μ lim) (blocked : List Nat) :
    (report out blocked).state = out.state := by unfold report; split <;> rfl

/-- Timer reconciliation, enqueue failures and all frame pacing modes keep
the sampled wall clock. Only animation time may be capped or quantized. -/
theorem clock_now (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (time : Instant) (drive : Scheduler.Drive) :
    (clock cfg subs s time drive).state.clock.now = max s.clock.now time := by
  have sampled (ready : State μ lim) :
      (sampleFrame cfg subs ready drive).1.clock.now = ready.clock.now := by
    unfold sampleFrame
    split
    · split
      · rfl
      · cases drive <;> rfl
    · rfl
  simp only [clock,report_state,enqueueTransactions,offer,sampled,register,arm]
  split <;> rfl

/-- Timer, gesture and frame messages do not mint activation. -/
theorem clock_activation (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (time : Instant) :
    (clock cfg subs s time).state.route.activation =
      s.route.activation.tick lim (s.clock.tick time).now := by
  simp only [clock,report_state,enqueueTransactions,offer,sample_route,register_route]
  exact Route.clock_activation ..

/-- A clock input moves the frame anchor and the published time together, and only from the
next grid point on. Without a due frame it only tells the time. -/
theorem clock_frames (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (time last : Instant) (live : animation subs = true) (h : s.frameAnchor = some last) :
    let next := (clock cfg subs s time).state
    let c := s.clock.tick time
    if c.now < last + ({c with lastFrame := some last} : Scheduler.Clock).gridPace cfg.interval then
      next.frameAnchor = some last ∧ next.clock = c
    else next.frameAnchor = some c.now ∧ next.clock = (c.beat cfg.interval cfg.frameCap).1 := by
  simp only [clock,report_state,enqueueTransactions,offer,register,arm,live,ite_true,sampleFrame,
    Scheduler.Drive.pace,Scheduler.Drive.publish,State.paced,h,Option.orElse_eq_orElse,Option.orElse_some]
  split <;> exact ⟨rfl,rfl⟩

/-- When the display decides, a clock input starts a frame exactly if told to. The published
time is then the host's own. -/
theorem clock_driven (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (time last : Instant) (live : animation subs = true) (h : s.frameAnchor = some last) :
    let c := s.clock.tick time
    ((clock cfg subs s time .hold).state.frameAnchor = some last ∧
      (clock cfg subs s time .hold).state.clock = c) ∧
    (last < c.now → (clock cfg subs s time .now).state.frameAnchor = some c.now ∧
      (clock cfg subs s time .now).state.clock = (c.frame cfg.frameCap).1) := by
  refine ⟨?_,fun due => ?_⟩
  · simp only [clock,report_state,enqueueTransactions,offer,register,arm,live,ite_true,sampleFrame,
      Scheduler.Drive.pace,h,Option.orElse_eq_orElse,Option.orElse_some,and_self]
  · simp only [clock,report_state,enqueueTransactions,offer,register,arm,live,ite_true,sampleFrame,
      Scheduler.Drive.pace,Scheduler.Drive.publish,h,Option.orElse_eq_orElse,
      Option.orElse_some]
    split
    · rename_i early
      exact absurd early (Nat.not_lt.mpr due)
    · exact ⟨rfl,rfl⟩

/-- Offering twice, with both suffixes in order, is offering everything at once. Only the queue
counts, not the rest of the state in between. -/
theorem offer_twice (s t : State μ lim) (xs ys : List (Pending μ))
    (h : t.queue.items = (offer s xs).state.queue.items) :
    (offer t ys).state.queue.items = (offer s (xs ++ ys)).state.queue.items ∧
    (offer s xs).retry ++ (offer t ys).retry = (offer s (xs ++ ys)).retry := by
  have bound := s.queue.bounded
  simp only [offer] at h ⊢
  rw [h]
  simp only [Array.size_append,List.size_toArray,List.length_take,Array.append_assoc,
    List.append_toArray]
  by_cases fits : xs.length ≤ lim.eventQueue - s.queue.items.size
  · rw [Nat.min_eq_right fits,List.take_of_length_le fits,List.drop_eq_nil_of_le fits,
      List.take_append,List.drop_append,List.take_of_length_le fits,List.drop_eq_nil_of_le fits,
      Nat.sub_add_eq]
    exact ⟨rfl,rfl⟩
  · have full : lim.eventQueue - (s.queue.items.size +
        min (lim.eventQueue - s.queue.items.size) xs.length) = 0 := by omega
    have none : lim.eventQueue - s.queue.items.size - xs.length = 0 := by omega
    rw [full,List.take_append,List.drop_append,none]
    simp

/-- What a change of the scale and the installation of a view add to the queue, behind what is
already there. -/
theorem present_queue (cfg : Config μ lim) (old subs : List (Sub μ)) (s : State μ lim)
    (news : List μ) (ratio : Option Rat) (root : LaidOut μ lim) :
    let told := enqueue s news
    let moved := rescale cfg old told.state ratio
    let shown := present cfg subs moved.state root fresh
    let cancelled := match ratio with
      | none => []
      | some k => (Route.rescale (routing cfg old) s.route k).emissions
    let route := (rescale cfg old s ratio).state.route
    shown.state.queue.items.toList ++ (told.retry ++ moved.retry ++ shown.retry) =
      s.queue.items.toList ++ (news.map ({message := ·}) ++
        (cancelled ++ (Route.present (routing cfg subs) route s.clock.now root).emissions).map
          fun x => ⟨x.1,none,x.2⟩) := by
  have shown (t : State μ lim) (route : Route.State μ lim SecureAction.State)
      (same : t.route = route) (clock : t.clock = s.clock) :
      let xs := (Route.present (routing cfg subs) route s.clock.now root fresh).emissions.map
        fun x => Pending.mk x.1 none x.2
      (present cfg subs t root fresh).state.queue.items = (offer t xs).state.queue.items ∧
      (present cfg subs t root fresh).retry = (offer t xs).retry := by
    subst same
    rw [← clock]
    have queue (u : State μ lim) : (register u subs).1.queue = u.queue := by
      simp only [register,arm]
      split <;> rfl
    have retry (o : Output μ lim) (b : List Nat) : (report o b).retry = o.retry := by
      unfold report; split <;> rfl
    simp only [present,report_state,retry,routed,enqueueTransactions,offer,queue]
    exact ⟨trivial,trivial⟩
  intro told moved sh cancelled route
  rw [← Route.present_emissions (fresh := fresh)]
  let ns : List (Pending μ) := news.map ({message := ·})
  cases ratio with
  | none =>
    obtain ⟨q,r⟩ := shown told.state s.route rfl rfl
    have two := offer_twice s told.state ns
      ((Route.present (routing cfg subs) s.route s.clock.now root fresh).emissions.map
        fun x => Pending.mk x.1 none x.2) rfl
    show (present cfg subs told.state root fresh).state.queue.items.toList ++
      (told.retry ++ [] ++ (present cfg subs told.state root fresh).retry) = _
    rw [q,r,two.1,List.append_nil]
    refine (congrArg (_ ++ ·) two.2).trans ?_
    exact offer_order _ _
  | some k =>
    let xs := (Route.rescale (routing cfg old) s.route k).emissions.map
      fun x => Pending.mk x.1 none x.2
    let ys := (Route.present (routing cfg subs) route s.clock.now root fresh).emissions.map
      fun x => Pending.mk x.1 none x.2
    obtain ⟨q,r⟩ := shown moved.state route rfl rfl
    have one := offer_twice s told.state ns xs rfl
    have two := offer_twice s moved.state (ns ++ xs) ys (Eq.trans rfl one.1)
    show (present cfg subs moved.state root fresh).state.queue.items.toList ++
      (told.retry ++ moved.retry ++ (present cfg subs moved.state root fresh).retry) = _
    rw [q,r,two.1,show told.retry ++ moved.retry = _ from one.2]
    refine (congrArg (_ ++ ·) two.2).trans ?_
    rw [offer_order,List.map_append,List.append_assoc]

/-- Hit testing and accessibility both receive the supplied presentation. -/
theorem present_root (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) : (present cfg subs s root fresh).state.route.root = some root := by
  simp only [present,report_state]
  rfl

/-- Publication registers only the supplied live root. No display command
can add a focus candidate or keep a callback alive. -/
theorem present_registration (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) :
    (present cfg subs s root fresh).state.route.scope =
      Focus.Scope.ofTree root (routing cfg subs).focusable ∧
    (present cfg subs s root fresh).state.route.session =
      (Lifecycle.step s.route.session (some root.source)).1 := by
  simp only [present,report_state]
  exact ⟨rfl,rfl⟩

/-- Scale cancellation cannot advance the sample used for expiry. -/
theorem rescale_now (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (ratio : Option Rat) : (rescale cfg subs s ratio).state.clock.now = s.clock.now := by
  cases ratio <;> rfl

/-- Subscription changes may clear the frame anchor but preserve the current sample. -/
theorem present_now (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) : (present cfg subs s root fresh).state.clock.now = s.clock.now := by
  simp only [present,report_state,register,arm]
  split <;> rfl

/-- A departure callback retains the clock of the closing window. -/
theorem close_now (cfg : Config μ lim) (s : State μ lim) :
    (close cfg s).state.clock.now = s.clock.now := by
  simp only [close,arm]
  split <;> rfl

/-- A commit can expire tokens but cannot issue one. -/
theorem present_activation (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) :
    (present cfg subs s root fresh).state.route.activation =
      s.route.activation.tick lim s.clock.now := by
  simp only [present,report_state]
  rfl

/-- No input hands a grab to a view outside the presented tree. -/
theorem input_anchored (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (e : HostInput μ ρ) (h : s.route.Anchored) : (input p model cfg s e).state.route.Anchored := by
  cases e with
  | clock t =>
    simp only [input,clock,report_state,enqueueTransactions,offer,sample_route,register_route]
    exact Route.clock_anchored _ _ _ h
  | native e => exact Route.native_anchored _ _ _ _ h
  | pasted ticket text => exact Route.pasted_anchored _ _ ticket text h
  | _ => exact h

/-- After a presentation the owner of a grab is a view of the new tree. -/
theorem present_anchored (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) : (present cfg subs s root fresh).state.route.Anchored := by
  simp only [present,report_state]
  exact (Route.present_anchored (routing cfg subs) s.route s.clock.now root).2

/-- What the clock does to the hold is what it does in the router. -/
theorem clock_route (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (t : Instant) : (input p model cfg s (.clock t)).state.route =
      (Route.clock (routing cfg (p.subscriptions model)) s.route (s.clock.tick t).now).state := by
  simp only [input,clock,report_state,enqueueTransactions,offer,sample_route,register_route]

/-- Only an event of the display and the passing of time can change who holds the pointer before the
next view. -/
theorem input_grab (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (e : HostInput μ ρ) (other : ∀ raw, e ≠ .native raw) (still : ∀ t, e ≠ .clock t) :
    (input p model cfg s e).state.route.grab = s.route.grab := by
  cases e with
  | clock t => exact (still t rfl).elim
  | native e => exact (other e rfl).elim
  | pasted ticket text => exact (Route.quiet_grab _ _).2.2.1 ticket text
  | _ => rfl

/-- The same with the approved press of the holder. -/
theorem input_hold (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (e : HostInput μ ρ) (other : ∀ raw, e ≠ .native raw) (still : ∀ t, e ≠ .clock t) :
    (input p model cfg s e).state.route.hold = s.route.hold := by
  cases e with
  | clock t => exact (still t rfl).elim
  | native e => exact (other e rfl).elim
  | pasted ticket text => exact (Route.quiet_hold _ _).2.1 ticket text
  | _ => rfl

/-- A presentation stores the grab of the router. -/
theorem present_grab (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) : (present cfg subs s root fresh).state.route.grab =
      (Route.present (routing cfg subs) s.route s.clock.now root fresh).state.grab := by
  simp only [present,report_state]
  rfl

/-- Project a host step into trusted clock samples and validated events for C-1. -/
def actions (s : State μ lim) : HostInput μ ρ → List (Activation.Action μ ε)
  | .clock time => [.clock (s.clock.tick time).now]
  | .native e =>
    .clock s.clock.now :: (Validator.run lim s.route.stream [e]).events.map .input
  | _ => []

/-- The ledger after any host input is exactly the trusted history extension. -/
theorem input_activation (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim)
    (s : State μ lim) (e : HostInput μ ρ) :
    (input p model cfg s e).state.route.activation =
      (actions (ε := ε) s e).foldl (Activation.advance lim) s.route.activation := by
  cases e with
  | clock t => exact clock_activation cfg _ _ _
  | native e =>
    have h := (native_state cfg (p.subscriptions model) s e).2.2.2.2
    rw [input,h,actions,List.foldl_cons,List.foldl_map]
    rfl
  | pasted ticket text => exact (Route.pasted_activation _ _ ticket text).1
  | _ => rfl

/-- One host clock may emit at most one message per stored timer. -/
theorem due_limit (q : Scheduler.Timers lim μ) (now : Instant) :
    (due q now).2.length ≤ lim.eventQueue := by
  have aux (xs : List (Scheduler.Timer μ)) (rev : List μ) (timers : Scheduler.Timers lim μ) :
      (fires now timers rev xs).2.length ≤ rev.length + xs.length := by
    induction xs generalizing timers rev with
    | nil => simp [fires]
    | cons t rest ih =>
      rw [fires]
      split
      · simp
      · next msg next _ =>
        have h := ih (msg :: rev) next
        simp only [List.length_cons] at h ⊢
        omega
  simpa [due] using Nat.le_trans (aux q.entries [] q) (by simpa using q.bounded :
    ([] : List μ).length + q.entries.length ≤ lim.eventQueue)

/-- One more accepted host input extends the same activation trace. -/
theorem replay_input (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim)
    (s : State μ lim) (e : HostInput μ ρ) (history : List (Activation.Action μ ε))
    (h : s.route.activation = Activation.replay lim history) :
    (input p model cfg s e).state.route.activation =
      Activation.replay lim (history ++ actions s e) := by
  rw [input_activation,h,Activation.replay,Activation.replay,List.foldl_append]

/-- Installed snapshots use the precise lifecycle session for task cancellation. -/
theorem present_tasks (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) :
    let out := present cfg subs s root fresh
    let session := (Lifecycle.step s.route.session (some root.source)).1
    out.state.route.session = session ∧
      (∀ j, j ∈ out.state.commands.jobs ↔ j ∈ s.commands.jobs ∧ Commands.live session j.owner) ∧
      ∀ id, id ∈ out.cancelTasks ↔
        ∃ j ∈ s.commands.jobs, ¬Commands.live session j.owner ∧ j.id = id := by
  have aux (st : State μ lim) : (register st subs).1.commands.jobs = st.commands.jobs := by
    simp only [register,arm]
    split <;> rfl
  have cancels (o : Output μ lim) (blocked : List Nat) :
      (report o blocked).cancelTasks = o.cancelTasks := by unfold report; split <;> rfl
  simp only [present,report_state,cancels,routed,enqueueTransactions,offer,aux]
  exact ⟨rfl,Commands.cancelled _ _⟩

/-- All host inputs advance the stream by exactly the validated events
in their report, including any repairs on reset. -/
theorem input_stream (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim)
    (s : State μ lim) (e : HostInput μ ρ) :
    let out := input p model cfg s e
    Validator.Valid lim s.route.stream out.events out.state.route.stream := by
  cases e with
  | native raw => exact (native_state cfg _ s raw).2.2.2.1
  | clock t =>
    dsimp only; rw [input_events]
    simp only [input,clock,report_state,enqueueTransactions,offer,sample_route,register_route,
      Route.clock_stream]
    exact .nil _
  | pasted ticket text =>
    dsimp only; rw [input_events]
    simp only [input,pasted,routed,enqueueTransactions,offer,Route.pasted_stream]
    exact .nil _
  | _ => exact .nil _

/-- Presenting a view preserves the stream, including after grab repair. -/
theorem present_stream (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) : (present cfg subs s root fresh).state.route.stream = s.route.stream := by
  simp only [present,report_state]
  exact (Route.present_follows (routing cfg subs) s.route s.clock.now root).2.1

/-- A presentation with no pending scale leaves coordinates unchanged. -/
theorem rescale_stream (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (ratio : Option Rat) : (rescale cfg subs s ratio).state.route.stream =
      (ratio.map fun k => Route.rescaledStream lim k s.route.stream).getD s.route.stream := by
  cases ratio <;> rfl

/-- No host input replaces the presented tree or registers a lifetime (H-1). Only an event of the
display can be a sample for the monitor of protected actions. -/
theorem input_shows (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (e : HostInput μ ρ) :
    Route.Shows (input p model cfg s e).state.route s.route ∧
      ((∀ raw, e ≠ .native raw) → (input p model cfg s e).state.route.gate = s.route.gate) := by
  cases e with
  | clock t =>
    simp only [input,clock,report_state,enqueueTransactions,offer,sample_route,register_route]
    exact ⟨(Route.clock_shows ..).1,fun _ => (Route.clock_shows ..).2⟩
  | native raw => exact ⟨Route.native_shows ..,fun h => (h raw rfl).elim⟩
  | pasted ticket text =>
    exact ⟨(Route.pasted_shows ..).1,fun _ => (Route.pasted_shows ..).2⟩
  | _ => exact ⟨.refl _,fun _ => rfl⟩

/-- A change of the scale keeps the presented tree until the next presentation. A real change makes
the monitor of protected actions start again. -/
theorem rescale_shows (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (ratio : Option Rat) :
    Route.Shows (rescale cfg subs s ratio).state.route s.route ∧
      (rescale cfg subs s ratio).state.route.gate =
        if ratio.isSome then {} else s.route.gate := by
  cases ratio with
  | none => exact ⟨.refl _,rfl⟩
  | some k => exact ⟨Route.rescale_shows _ _ k,rfl⟩

/-- A native event is told to the monitor of protected actions as `Route.batch_watch` says, at the time
of the last clock sample. -/
theorem native_watch (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (raw : RawEvent) :
    (native cfg subs s raw).state.route.watch =
      (Validator.run lim s.route.stream [raw]).events.foldl
        (Route.heard (routing cfg subs) (Route.context (routing cfg subs) s.route)
          (s.route.activation.tick lim s.clock.now).now) s.route.watch :=
  Route.batch_watch _ _ _ _

/-- No other input moves the pointer. -/
theorem input_pointer (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim)
    (e : HostInput μ ρ) (other : ∀ raw, e ≠ .native raw) :
    (input p model cfg s e).state.route.pointer = s.route.pointer := by
  cases e with
  | clock t =>
    simp only [input,clock,report_state,enqueueTransactions,offer,sample_route,register_route]
    exact (Route.quiet_pointer (routing cfg (p.subscriptions model)) s.route).2.1 _
  | native raw => exact (other raw rfl).elim
  | pasted ticket text =>
    exact (Route.quiet_pointer (routing cfg (p.subscriptions model)) s.route).2.2.1 ticket text
  | _ => rfl

/-- A published view is one observation of its tree, by the resting pointer at the last clock sample. -/
theorem present_watch (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (root : LaidOut μ lim) :
    (present cfg subs s root fresh).state.route.watch =
      Route.seen (routing cfg subs)
        (some {root, session := (Lifecycle.step s.route.session (some root.source)).1
               accept := cfg.routing.accept})
        (s.route.activation.tick lim s.clock.now).now s.route.watch s.route.pointer := by
  simp only [present,report_state]
  exact Route.present_watch ..

/-- A real change of the scale resets the monitor and moves the resting pointer with the geometry. -/
theorem rescale_watch (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim)
    (ratio : Option Rat) :
    (rescale cfg subs s ratio).state.route.watch =
      (if ratio.isSome then {} else s.route.gate,
        ratio.elim s.route.pointer fun k => s.route.pointer.map (Route.rescaledPoint lim k)) := by
  cases ratio with
  | none => rfl
  | some k =>
    have h := congrArg Prod.snd (Route.rescale_watch (routing cfg subs) s.route k)
    exact Prod.ext rfl h

/-- A new view, after a real change of the scale or without one, ends a hold or leaves it with its approved
press. A protected holder that it leaves is not covered in the new tree, and it shows the texts of its press there. -/
theorem present_hold (cfg : Config μ lim) (subs news : List (Sub μ)) (s : State μ lim) (ratio : Option Rat)
    (root : LaidOut μ lim) :
    let post := (present cfg news (rescale cfg subs s ratio).state root fresh).state.route
    post.grab = none ∨ post.hold = s.route.hold ∧
      ∀ k, Grab.token s.route.grab = some k → (k.owner.id.secureDefault || cfg.routing.secure k.owner.id) = true →
        ∀ p, s.route.pressed = some p → SecureAction.Stands root k.owner.id p := by
  simp only [present,report_state]
  change (Route.present (routing cfg news) _ _ root fresh).state.grab = none ∨
    (Route.present (routing cfg news) _ _ root fresh).state.hold = _ ∧ _
  rcases Route.present_hold (routing cfg news) (rescale cfg subs s ratio).state.route
    (rescale cfg subs s ratio).state.clock.now root with gone | ⟨same,over⟩
  · exact .inl gone
  · cases ratio with
    | none => exact .inr ⟨same,fun k held secure p kept =>
      ⟨(SecureAction.clear_iff ..).mp (over k held secure).1,(over k held secure).2 p kept⟩⟩
    | some x =>
      have none : (rescale cfg subs s (some x)).state.route.grab = none :=
        (rescale_preserves cfg subs s (some x)).2.2 rfl
      have token := congrArg (·.1.1) same
      simp only [Route.State.hold,none] at token
      exact .inl (Option.map_eq_none_iff.mp token)

/-- The end of a window is one observation without a pointer. -/
theorem close_watch (cfg : Config μ lim) (s : State μ lim) :
    (close cfg s).state.route.watch =
      Route.seen (routing cfg []) (Route.context (routing cfg []) s.route) s.route.activation.now
        s.route.watch none := by
  have h := Route.close_watch (routing cfg []) s.route
  simp only [close,arm]
  split <;> exact h

/-- A closed window holds no pointer. -/
theorem close_grab (cfg : Config μ lim) (s : State μ lim) : (close cfg s).state.route.grab = none := by
  simp only [close,arm]
  split <;> rfl

/-- A new view reaches the router, and nothing else of the host changes the router with it. -/
theorem present_route (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (root : LaidOut μ lim) :
    (present cfg subs s root fresh).state.route =
      (Route.present (routing cfg subs) s.route s.clock.now root fresh).state := by
  simp only [present,report_state,routed,enqueueTransactions,offer]

/-- A closed window presents nothing, and its lifetimes have ended. -/
theorem close_route (cfg : Config μ lim) (s : State μ lim) :
    (close cfg s).state.route.root = none ∧
      (close cfg s).state.route.session = (Lifecycle.step s.route.session none).1 := by
  simp only [close,arm]
  split <;> exact ⟨rfl,rfl⟩

/-- Nor has it an editor. -/
theorem close_editor (cfg : Config μ lim) (s : State μ lim) : (close cfg s).state.route.editor = none := by
  simp only [close,arm]
  split <;> rfl

/-- An input marks each new editor if the view is out of date, and no other. -/
theorem input_marks (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim) (e : HostInput μ ρ) :
    (input p model cfg s e).state.route.Marks s.route := by
  cases e with
  | clock t => rw [clock_route]; exact Route.clock_marks ..
  | native e => exact Route.native_marks ..
  | pasted ticket text => exact Route.pasted_marks ..
  | _ => exact .refl _

/-- A closed window has no editor, and nothing new was said in it. -/
theorem close_tags (cfg : Config μ lim) (s : State μ lim) : (close cfg s).state.route.Tags s.route := by
  simp only [close,arm]
  split <;> exact ⟨id,fun _ no => nomatch no⟩

/-! ### A view that is taken away

For the router this is the end of a window, except for what it knows about the keys and buttons that are down. -/

/-- The clock and the activation stay. -/
theorem withdraw_now (cfg : Config μ lim) (s : State μ lim) (first : List μ) :
    (withdraw cfg s first).state.clock.now = s.clock.now ∧ (withdraw cfg s first).state.route.activation = s.route.activation := ⟨rfl,rfl⟩

/-- No tree is left, and every lifetime has ended. -/
theorem withdraw_route (cfg : Config μ lim) (s : State μ lim) (first : List μ) :
    (withdraw cfg s first).state.route.root = none ∧
      (withdraw cfg s first).state.route.session = (Lifecycle.step s.route.session none).1 := ⟨rfl,rfl⟩

/-- For the monitor of protected actions it is one observation without a pointer. -/
theorem withdraw_watch (cfg : Config μ lim) (s : State μ lim) (first : List μ) :
    (withdraw cfg s first).state.route.watch =
      Route.seen (routing cfg []) (Route.context (routing cfg []) s.route) s.route.activation.now
        s.route.watch none := Route.close_watch (routing cfg []) s.route

/-- Nothing is held, and no editor is left. -/
theorem withdraw_grab (cfg : Config μ lim) (s : State μ lim) (first : List μ) :
    (withdraw cfg s first).state.route.grab = none ∧ (withdraw cfg s first).state.route.editor = none := ⟨rfl,rfl⟩

/-- There is no editor, and the router knows that the next view is due. -/
theorem withdraw_tags (cfg : Config μ lim) (s : State μ lim) (first : List μ) : (withdraw cfg s first).state.route.Tags s.route :=
  ⟨fun _ => rfl,fun _ no => nomatch no⟩

/-- What waits afterwards: what waited before, then `first`, then the messages of the departing views. -/
theorem withdraw_order (cfg : Config μ lim) (s : State μ lim) (first : List μ) :
    (withdraw cfg s first).state.queue.items.toList ++ (withdraw cfg s first).retry =
      s.queue.items.toList ++ first.map ({message := ·}) ++
        (Route.close (routing cfg []) s.route).emissions.map fun x => ⟨x.1,none,x.2⟩ := by
  refine (offer_order _ _).trans ?_
  simp only [Route.plain,List.map_append,List.map_map,List.append_assoc]
  rfl

/-! ## Where the messages of the host come from (review/PLAN.md §4b.inv)

The same as in the router, for one run alone: `P` holds for every kept handler and `Q` for every message
that waits, in the queue, in a timer or in what goes back to the producer. -/

/-- What the host keeps: views with `P`, and waiting messages with `Q`, that of a held protected view too. An editor of one line has a view with the
keyboard, which is about no handler and holds for every program. -/
def State.Every (P : Handlers μ → Prop) (Q : μ → Prop) (s : State μ lim) : Prop :=
  (s.route.Every P Q ∧ s.route.Seated) ∧ (∀ x ∈ s.queue.items, Q x.message) ∧ ∀ t ∈ s.commands.timers.entries, Q t.message

/-- What the host keeps and what it gives back to the producer. -/
def Output.Says (P : Handlers μ → Prop) (Q : μ → Prop) (o : Output μ lim) : Prop :=
  o.state.Every P Q ∧ ∀ x ∈ o.retry, Q x.message

/-- The messages that an input brings along satisfy `Q`: the answer of a task and what comes back. -/
def _root_.LeanGtk.HostInput.Gives (Q : μ → Prop) : HostInput μ ρ → Prop
  | .taskDone _ m => Q m
  | .retry xs => ∀ x ∈ xs, Q x.message
  | _ => True

section
variable {P : Handlers μ → Prop} {Q : μ → Prop} {cfg : Config μ lim} {subs : List (Sub μ)}

/-- A new host keeps nothing. -/
theorem State.Every.initial : ({} : State μ lim).Every P Q :=
  ⟨⟨.initial P _,⟨fun no => (nomatch no),fun no => (nomatch no)⟩⟩,by simp,by simp⟩

/-- Weaker properties. -/
theorem State.Every.mono {P' : Handlers μ → Prop} {Q' : μ → Prop} (views : ∀ h, P h → P' h)
    (says : ∀ m, Q m → Q' m) {s : State μ lim} (h : s.Every P Q) : s.Every P' Q' :=
  ⟨⟨h.1.1.mono views says,h.1.2⟩,fun x mem => says _ (h.2.1 x mem),fun t mem => says _ (h.2.2 t mem)⟩

/-- Weaker properties. -/
theorem _root_.LeanGtk.HostInput.Gives.mono {Q' : μ → Prop} (says : ∀ m, Q m → Q' m) {i : HostInput μ ρ}
    (h : i.Gives Q) : i.Gives Q' := by
  cases i with
  | taskDone => exact says _ h
  | retry xs => exact fun x mem => says _ (h x mem)
  | _ => trivial

/-- The monitor for protected buttons says nothing. -/
theorem routing_gives (given : cfg.routing.Gives Q) (heard : ∀ s ∈ subs, s.Gives Q) : (routing cfg subs).Gives Q :=
  ⟨heard,given.commands,given.handler,given.onGesture,given.keyReply,given.table⟩

theorem offer_says {s : State μ lim} (h : s.Every P Q) {xs : List (Pending μ)} (new : ∀ x ∈ xs, Q x.message) :
    (offer s xs).Says P Q := by
  refine ⟨⟨h.1,fun x mem => ?_,h.2.2⟩,fun x mem => new x (List.mem_of_mem_drop mem)⟩
  rcases Array.mem_append.mp mem with old | mem
  · exact h.2.1 x old
  · exact new x (List.mem_of_mem_take (List.mem_toArray.mp mem))

theorem enqueue_says {s : State μ lim} (h : s.Every P Q) {xs : List μ} (new : ∀ m ∈ xs, Q m) :
    (enqueue s xs).Says P Q :=
  offer_says h fun x mem => by obtain ⟨m,here,rfl⟩ := List.mem_map.mp mem; exact new m here

theorem enqueueTransactions_says {s : State μ lim} (h : s.Every P Q) {xs : List (μ × Option Animation)}
    (new : ∀ x ∈ xs, Q x.1) : (enqueueTransactions s xs).Says P Q :=
  offer_says h fun x mem => by obtain ⟨m,here,rfl⟩ := List.mem_map.mp mem; exact new m here

/-- A portion hands out only what waited. -/
theorem drain_says {s : State μ lim} (h : s.Every P Q) :
    (drain s).state.Every P Q ∧ ∀ m ∈ (drain s).messages, Q m := by
  have order := (drain_order s).1
  have all : ∀ x ∈ (drain s).items.toList ++ (drain s).state.queue.items.toList, Q x.message := fun x mem =>
    h.2.1 x (Array.mem_toList_iff.mp (order ▸ mem))
  refine ⟨⟨h.1,fun x mem => all x (List.mem_append_right _ (Array.mem_toList_iff.mpr mem)),h.2.2⟩,fun m mem => ?_⟩
  obtain ⟨x,here,said⟩ := List.mem_filterMap.mp mem
  unfold Pending.deliver at said
  split at said <;> cases said
  exact all x (List.mem_append_left _ here)

private theorem routed_says {s : State μ lim} (h : s.Every P Q) {r : Route.Output μ lim SecureAction.State}
    (out : r.Says P Q) (seat : r.state.Seated) : (routed s r).Says P Q :=
  enqueueTransactions_says (s := {s with route := r.state}) ⟨⟨out.1,seat⟩,h.2⟩ fun x mem =>
    out.2 x.1 (List.mem_map_of_mem mem)

theorem native_says [Unicode.LineEndsAlone] (given : cfg.routing.Gives Q) (heard : ∀ s ∈ subs, s.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    {s : State μ lim} (h : s.Every P Q) (e : RawEvent) : (native cfg subs s e).Says P Q :=
  routed_says h (Route.native_says (routing_gives given heard) gives h.1.1 _ e) (Route.native_seated _ _ _ _ h.1.2)

theorem pasted_says [Unicode.LineEndsAlone] (given : cfg.routing.Gives Q) (heard : ∀ s ∈ subs, s.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    {s : State μ lim} (h : s.Every P Q) (ticket : Nat) (text : String) : (pasted cfg subs s ticket text).Says P Q :=
  routed_says h (Route.pasted_says (routing_gives given heard) gives h.1.1 ticket text)
    (Route.pasted_seated _ _ _ _ h.1.2)

theorem rescale_says [Unicode.LineEndsAlone] (given : cfg.routing.Gives Q) (heard : ∀ s ∈ subs, s.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    {s : State μ lim} (h : s.Every P Q) (ratio : Option Rat) : (rescale cfg subs s ratio).Says P Q := by
  cases ratio with
  | none => exact ⟨h,by simp [rescale]⟩
  | some k =>
    exact routed_says h (Route.rescale_says (routing_gives given heard) gives h.1.1 k)
      (Route.rescale_seated _ _ k h.1.2)

private theorem timers_offer {q : Scheduler.Timers lim μ} (h : ∀ t ∈ q.entries, Q t.message)
    {t : Scheduler.Timer μ} (new : Q t.message) : ∀ t' ∈ (q.offer t).1.entries, Q t'.message := by
  unfold Scheduler.Timers.offer
  split
  · intro x mem
    rcases List.mem_append.mp mem with old | mem
    · exact h x old
    · cases List.mem_singleton.mp mem; exact new
  · exact h

private theorem timers_loop (f : Nat × Duration × μ → Scheduler.Timers lim μ × List Nat →
      ForInStep (Scheduler.Timers lim μ × List Nat)) (xs : List (Nat × Duration × μ))
    (keep : ∀ x ∈ xs, ∀ r, (∀ t ∈ r.1.entries, Q t.message) → ∀ t ∈ (f x r).value.1.entries, Q t.message)
    (r : Scheduler.Timers lim μ × List Nat) (h : ∀ t ∈ r.1.entries, Q t.message) :
    ∀ t ∈ (forIn (m := Id) xs r f).1.entries, Q t.message := by
  induction xs generalizing r with
  | nil => exact h
  | cons x xs ih =>
    have k := keep x (.head _) r h
    rw [List.forIn_cons]
    simp only [bind]
    split
    · rename_i eq; rw [eq] at k; exact k
    · rename_i eq; rw [eq] at k; exact ih (fun y mem => keep y (.tail _ mem)) _ k

/-- Timers carry messages of commands and of the subscriptions. -/
theorem reconcile_gives (heard : ∀ s ∈ subs, s.Gives Q) {q : Scheduler.Timers lim μ}
    (h : ∀ t ∈ q.entries, Q t.message) (now : Instant) : ∀ t ∈ (reconcile q now subs).1.entries, Q t.message := by
  have news := (Route.news_gives heard).2.2.2.2
  refine timers_loop _ _ (fun x mem r old => ?_) _ fun t mem => ?_
  · have q := news x mem
    dsimp only
    repeat' split
    all_goals first
      | exact old
      | exact timers_offer (fun t mem => old t (List.mem_filter.mp mem).1) q
  · obtain ⟨t',here,kept⟩ := List.mem_filterMap.mp mem
    unfold retain at kept
    split at kept
    · cases kept; exact h _ here
    · split at kept
      · rename_i sub
        split at kept <;> cases kept
        exact heard _ (List.mem_of_getElem? sub)
      · contradiction

private theorem fire_gives {q next : Scheduler.Timers lim μ} (h : ∀ t ∈ q.entries, Q t.message) {now : Instant}
    {m : μ} (fired : q.fire now = some (m,next)) : Q m ∧ ∀ t ∈ next.entries, Q t.message := by
  unfold Scheduler.Timers.fire at fired
  obtain ⟨due,_,fired⟩ := Option.bind_eq_some_iff.mp fired
  split at fired
  · contradiction
  dsimp only [pure_bind] at fired
  split at fired
  · contradiction
  · rename_i t found
    have mine := h t (List.mem_of_find?_eq_some found)
    have others : ∀ x ∈ q.entries.eraseP fun t => t.due == due, Q x.message := fun x mem =>
      h x (List.mem_of_mem_eraseP mem)
    split at fired <;> cases fired
    · exact ⟨mine,others⟩
    · refine ⟨mine,fun x mem => ?_⟩
      rcases List.mem_append.mp mem with old | mem
      · exact others x old
      · cases List.mem_singleton.mp mem; exact mine

private theorem fires_gives (now : Instant) (ts : List (Scheduler.Timer μ)) (q : Scheduler.Timers lim μ)
    (rev : List μ) (h : ∀ t ∈ q.entries, Q t.message) (old : ∀ m ∈ rev, Q m) :
    (∀ t ∈ (fires now q rev ts).1.entries, Q t.message) ∧ ∀ m ∈ (fires now q rev ts).2, Q m := by
  induction ts generalizing q rev with
  | nil => exact ⟨h,fun m mem => old m (List.mem_reverse.mp mem)⟩
  | cons _ ts ih =>
    unfold fires
    split
    · exact ⟨h,fun m mem => old m (List.mem_reverse.mp mem)⟩
    · rename_i fired
      have k := fire_gives h fired
      exact ih _ _ k.2 (List.forall_mem_cons.mpr ⟨k.1,old⟩)

theorem due_gives {q : Scheduler.Timers lim μ} (h : ∀ t ∈ q.entries, Q t.message) (now : Instant) :
    (∀ t ∈ (due q now).1.entries, Q t.message) ∧ ∀ m ∈ (due q now).2, Q m :=
  fires_gives now _ q [] h (by simp)

private theorem arm_every {s : State μ lim} (h : s.Every P Q) : (arm s subs).Every P Q := by
  unfold arm; split <;> exact h

private theorem register_every (heard : ∀ s ∈ subs, s.Gives Q) {s : State μ lim} (h : s.Every P Q) :
    (register s subs).1.Every P Q :=
  arm_every (s := {s with commands.timers := _}) ⟨h.1,h.2.1,reconcile_gives heard h.2.2 _⟩

private theorem report_says {o : Output μ lim} (h : o.Says P Q) (blocked : List Nat) : (report o blocked).Says P Q := by
  unfold report; split <;> exact h

private theorem sampleFrame_says (heard : ∀ s ∈ subs, s.Gives Q) {s : State μ lim} (h : s.Every P Q)
    (drive : Scheduler.Drive) :
    (sampleFrame cfg subs s drive).1.Every P Q ∧ ∀ m ∈ (sampleFrame cfg subs s drive).2, Q m := by
  unfold sampleFrame
  repeat' split
  all_goals first
    | exact ⟨h,(Route.news_gives heard).1 _⟩
    | exact ⟨h,by simp⟩

theorem clock_says [Unicode.LineEndsAlone] (given : cfg.routing.Gives Q) (heard : ∀ s ∈ subs, s.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    {s : State μ lim} (h : s.Every P Q) (time : Instant) (drive : Scheduler.Drive := .grid) :
    (clock cfg subs s time drive).Says P Q := by
  unfold clock
  extract_lets c route
  have routed : route.Says P Q := Route.clock_says (routing_gives given heard) gives h.1.1 _
  have ticks := due_gives (reconcile_gives heard h.2.2 c.now) c.now
  dsimp only
  have armed := register_every heard (s := {s with
    route := route.state, clock := c
    commands.timers := (due (reconcile s.commands.timers c.now subs).1 c.now).1}) ⟨⟨routed.1,Route.clock_seated _ _ _ h.1.2⟩,h.2.1,ticks.1⟩
  have ready := sampleFrame_says (cfg := cfg) heard armed drive
  refine report_says (o := {enqueueTransactions _ _ with errors := _}) ?_ _
  refine enqueueTransactions_says ready.1 fun x mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact routed.2 _ (List.mem_map_of_mem mem)
  · obtain ⟨m,here,rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp here with here | here
    · exact ticks.2 m here
    · exact ready.2 m here

theorem present_says [Unicode.LineEndsAlone] (given : cfg.routing.Gives Q) (heard : ∀ s ∈ subs, s.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    {s : State μ lim} (h : s.Every P Q) {root : LaidOut μ lim} (new : root.Every P) :
    (present cfg subs s root fresh).Says P Q := by
  have out := Route.present_says (fresh := fresh) (routing_gives given heard) gives h.1.1 s.clock.now new
  have kept := routed_says (register_every heard
    (s := {s with commands := (Commands.cancelDead (Route.present (routing cfg subs) s.route s.clock.now root fresh).state.session
      s.commands).1}) h) out (Route.present_seated _ _ _ _)
  unfold present
  exact report_says (by exact kept) _

theorem close_says [Unicode.LineEndsAlone] (given : cfg.routing.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim} (h : s.Every P Q) :
    (close cfg s).Says P Q := by
  have kept := arm_every (subs := []) (P := P) (Q := Q)
    (s := {s with commands := {(Commands.cancelAll s.commands).1 with timers := {}, effects := [], effectsBound := by simp}})
    ⟨h.1,h.2.1,by simp⟩
  have out := routed_says kept (Route.close_says (routing_gives (subs := []) given (by simp)) gives h.1.1)
    (Route.close_seated _ _)
  unfold close
  exact out

theorem withdraw_says [Unicode.LineEndsAlone] (given : cfg.routing.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim}
    (h : s.Every P Q) {first : List μ} (news : ∀ m ∈ first, Q m) : (withdraw cfg s first).Says P Q := by
  have closed := Route.close_says (routing_gives (subs := []) given (by simp)) gives h.1.1
  let r := Route.withdraw (routing cfg []) s.route
  have out : Route.Output.Says P Q {r with emissions := Route.plain first ++ r.emissions} := by
    refine ⟨closed.1,fun m mem => ?_⟩
    simp only [Route.Output.messages,List.map_append,List.mem_append,Route.plain,List.map_map] at mem
    rcases mem with new | old
    · exact news m (by simpa [Function.comp_def] using new)
    · exact closed.2 m old
  have seat : r.state.Seated := ⟨fun no => (nomatch no),fun no => (nomatch no)⟩
  have kept : State.Every P Q {s with commands := (Commands.cancelDead r.state.session s.commands).1} := h
  have := routed_says kept out seat
  exact this

theorem taskDone_says {s : State μ lim} (h : s.Every P Q) (id : TaskId) {m : μ} (new : Q m) :
    (taskDone s id m).Says P Q := by
  have kept : (Commands.taskDone s.route.session s.commands id m).1.timers = s.commands.timers ∧
      ∀ x, (Commands.taskDone s.route.session s.commands id m).2 = some x → x = m := by
    unfold Commands.taskDone
    split
    · exact ⟨rfl,by simp⟩
    · dsimp only
      split
      · exact ⟨rfl,fun x eq => (Option.some.inj eq).symm⟩
      · refine ⟨rfl,fun x eq => ?_⟩
        dsimp only [Lifecycle.deliver] at eq
        split at eq <;> cases eq
        rfl
  refine offer_says (s := {s with commands := (Commands.taskDone s.route.session s.commands id m).1})
    ⟨h.1,h.2.1,by dsimp only; rw [kept.1]; exact h.2.2⟩ fun x mem => ?_
  obtain ⟨y,here,rfl⟩ := List.mem_map.mp mem
  exact kept.2 y (Option.mem_toList.mp here) ▸ new

/-- Every input. `inputs` is about the messages that the host brings, `effects` about the answers to the
effects of the program. -/
theorem input_says [Unicode.LineEndsAlone] {p : Program σ μ ε ρ} {model : σ} (given : cfg.routing.Gives Q)
    (heard : ∀ s ∈ p.subscriptions model, s.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    (effects : ∀ id r m, p.onEffect id r = some m → Q m) {s : State μ lim} (h : s.Every P Q)
    {i : HostInput μ ρ} (inputs : i.Gives Q) : (input p model cfg s i).Says P Q := by
  cases i with
  | native e => exact native_says given heard gives h e
  | clock now => exact clock_says given heard gives h now
  | taskDone id m => exact taskDone_says h id inputs
  | effectDone id r =>
    refine enqueue_says (by exact h) fun m mem => ?_
    have said := Option.mem_toList.mp mem
    unfold Commands.effectDone at said
    split at said
    · exact effects id r m said
    · contradiction
  | appearance a => exact enqueue_says h ((Route.news_gives heard).2.1 a)
  | pasted ticket text => exact pasted_says given heard gives h ticket text
  | retry xs => exact offer_says h inputs
  | _ => exact ⟨h,by simp [input]⟩

end

end Host
end LeanGtk

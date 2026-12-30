import LeanGtk.App.ClipboardPermissions
import LeanGtk.App.Restricted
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
`Sub.inWindow` is resolved when a publication reads the program's list: for the application by
`Sub.resolve`, for each window by `windowSubs`.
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
  /-- A direct field answer when clipboard receipts go to the output.
  Serialized hosts answer the occupied slot through `Machine.completePaste`. -/
  | pasted (owner : Owner) (ticket : Nat) (text : String)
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
  /-- The program's list at the last publication, resolved for no window. So `.inWindow` is left only
  around subscriptions to input, for `windowSubs`. -/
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
  /-- The mouse pointer over each of these windows gets this shape from now on. A window that is not
  named keeps its shape. A new or reopened window starts with the arrow and is `added` first. A host
  that cannot change the shape ignores this. -/
  pointers : List (Owner × PointerShape) := []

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

/-- How much waits in the two parts of the command queue, counted once per command. The proof makes a
stale count impossible. -/
abbrev Weight (pending staged : List (Owner × Cmd μ ε)) :=
  {l : Commands.Load // l = .of ((pending ++ staged.reverse).map Prod.snd)}

/-- There is one count for a queue. -/
instance (pending staged : List (Owner × Cmd μ ε)) : Subsingleton (Weight pending staged) :=
  ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩

private theorem weight_heq {pending s t : List (Owner × Cmd μ ε)} (h : s = t) (a : Weight pending s)
    (b : Weight pending t) : HEq a b := by
  subst h
  exact heq_of_eq (Subsingleton.elim _ _)

/-- Producer-side cursor. Deferred suffixes are outside each bounded host
queue. Internal retry events retain the submitting owner until consumed. -/
structure Machine (σ μ ε ρ : Type) (lim : Limits) where
  state : State σ μ lim
  todo : List (Owner × HostInput μ ρ) := []
  pending : List (Owner × Cmd μ ε) := []
  staged : List (Owner × Cmd μ ε) := []
  /-- The number and the text bytes of `waiting`. Only what is added or removed is counted. -/
  weight : Weight pending staged := ⟨_,rfl⟩
  changed : Bool := false
  reopen : List WindowKey := []
  added : List Owner := []
  /-- Native transports can consume clipboard receipts in one in-flight slot.
  The next clipboard command and its suffix remain at the producer. -/
  serializeClipboard : Bool := false
  clipboard : Option (Owner × Commands.Receipt μ ε) := none
  /-- Who starts the frames of the next clock input. A host paced by its display sets this. -/
  drive : Scheduler.Drive := .grid
  /-- The shapes of the mouse pointer that the host was told last, for the open windows where it is
  not the arrow. -/
  pointed : List (Owner × PointerShape) := []
  /-- The pastes into a text field that the host does not know yet, at most one of each window, and after a
  finished turn only of open windows (`History.Run.pastes`). -/
  pastes : List (Owner × Nat) := []
  /-- The clipboard authorities of a scoped host, `none` for every other one. No budget of the
  ordinary or class-only adapters reads or changes it, see `Restricted.Scoped`. -/
  scope : Option (Clipboard.Permissions.Vault μ lim) := none

/-- The shape of the mouse pointer that the host was told last for this window. -/
def Machine.told (m : Machine σ μ ε ρ lim) (o : Owner) : PointerShape := (m.pointed.lookup o).getD .arrow

/-- The shape that the view on the screen gives the mouse pointer in this window now. -/
def Machine.pointer (m : Machine σ μ ε ρ lim) (o : Owner) : PointerShape :=
  (m.state.windows[o]?.map Runtime.State.pointer).getD .arrow

/-- The commands that wait for execution, oldest first. -/
def Machine.waiting (m : Machine σ μ ε ρ lim) : List (Owner × Cmd μ ε) := m.pending ++ m.staged.reverse

/-- `waiting` without a copy of the queue if nothing is new. -/
def Machine.waitingFast (m : Machine σ μ ε ρ lim) : List (Owner × Cmd μ ε) :=
  match m.staged with
  | [] => m.pending
  | staged => m.pending ++ staged.reverse

/-- The two give the same list. -/
@[csimp] theorem Machine.waiting_fast : @Machine.waiting = @Machine.waitingFast := by
  funext _ _ _ _ _ m
  unfold waiting waitingFast
  split
  · rename_i none; simp [none]
  · rfl

/-- The largest number of live user activations in one window. Windows that are kept only for their
departure count too. -/
def Machine.activations (m : Machine σ μ ε ρ lim) : Nat :=
  m.state.windows.fold (fun n _ w => max n w.host.route.activation.size) 0

/-- How many messages of earlier inputs wait in the turns that are left, over all windows. They found no room in
the queue of their window. -/
def Machine.unread (m : Machine σ μ ε ρ lim) : Nat := m.todo.foldl (fun n x => n + x.2.unread.length) 0

/-- The largest total of a list of subscriptions, `Sub.total`: that of the application or of a window. -/
def Machine.subscribed (m : Machine σ μ ε ρ lim) : Nat :=
  m.state.windows.fold (fun n _ w => max n (Sub.total w.subscriptions)) (Sub.total m.state.subscriptions)

/-- What a host checks after every turn, before it keeps the machine or carries out the output: the
commands that this turn decided and those that wait, by number and text (`Limits.commands`,
`Limits.commandBytes`), and the activations of each window (`Limits.activations`). The messages that found no
room in a queue, over all windows, and the subscriptions are at most `Limits.nodes` each, because every node of a
view can send some and no smaller limit has room for all of them. Over a limit nothing
is cut: the host refuses the whole turn with the error, before any effect of it. The app has already
built its lists by then, so this limits what is kept and not what an update function allocates. -/
def Machine.allow (m : Machine σ μ ε ρ lim) (out : Output μ ε) : Result Unit := do
  (out.records.foldl (fun l r => l.add r.2.command) m.weight.val).check lim
  lim.check .activations m.activations
  lim.check .nodes m.unread
  lim.check .nodes m.subscribed

-- The checks are written out above, where the review of the capabilities looks for them. They are the shared ones.
private theorem Machine.allow_demand (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    m.allow out = Commands.Demand.check ⟨out.records.foldl (fun l r => l.add r.2.command) m.weight.val,
      m.activations,m.unread,m.subscribed⟩ lim := rfl

/-- What the limits allow a machine to keep between two turns. A host can add the one message of a finished drop
of files to an idle machine, also if the limit for messages is zero. -/
structure Machine.Fits (m : Machine σ μ ε ρ lim) : Prop where
  count : m.waiting.length ≤ lim.commands
  bytes : (m.waiting.map fun x => Commands.bytes x.2).sum ≤ lim.commandBytes
  activations : ∀ (o : Owner) w, m.state.windows[o]? = some w →
    w.host.route.activation.size ≤ lim.activations
  messages : (m.todo.map fun x => x.2.unread.length).sum ≤ max 1 lim.nodes
  subscriptions : Sub.total m.state.subscriptions ≤ lim.nodes ∧
    ∀ (o : Owner) w, m.state.windows[o]? = some w → Sub.total w.subscriptions ≤ lim.nodes

private theorem records_load (rs : List (Owner × Commands.Receipt μ ε)) (l : Commands.Load) :
    rs.foldl (fun l r => l.add r.2.command) l =
      ⟨l.count + rs.length,l.bytes + (rs.map fun r => Commands.bytes r.2.command).sum⟩ := by
  have h := Commands.Load.foldl_add l (rs.map (·.2.command))
  rw [List.foldl_map] at h
  simpa [Commands.Load.of,Function.comp_def] using h

private theorem largest (windows : Std.HashMap Owner (WindowState μ lim)) (f : WindowState μ lim → Nat) (a n : Nat) :
    windows.fold (fun n _ w => max n (f w)) a ≤ n ↔
      a ≤ n ∧ ∀ (o : Owner) w, windows[o]? = some w → f w ≤ n := by
  have go (xs : List (Owner × WindowState μ lim)) (a : Nat) :
      xs.foldl (fun n x => max n (f x.2)) a ≤ n ↔ a ≤ n ∧ ∀ x ∈ xs, f x.2 ≤ n := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.forall_mem_cons,Nat.max_le,and_assoc]
  rw [Std.HashMap.fold_eq_foldl_toList,go]
  refine and_congr_right fun _ => ⟨fun h o w found => ?_,fun h x mem => ?_⟩
  · exact h (o,w) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)
  · exact h x.1 x.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem)

/-- `activations` is the largest: every window has at most so many. -/
theorem Machine.activations_max (m : Machine σ μ ε ρ lim) (n : Nat) :
    m.activations ≤ n ↔ ∀ (o : Owner) w, m.state.windows[o]? = some w →
      w.host.route.activation.size ≤ n :=
  (largest _ _ _ _).trans (and_iff_right (Nat.zero_le _))

/-- `subscribed` is the largest: no list of subscriptions has a larger total. -/
theorem Machine.subscribed_max (m : Machine σ μ ε ρ lim) (n : Nat) :
    m.subscribed ≤ n ↔ Sub.total m.state.subscriptions ≤ n ∧
      ∀ (o : Owner) w, m.state.windows[o]? = some w → Sub.total w.subscriptions ≤ n :=
  largest _ _ _ _

/-- `unread` is the sum over the turns that are left. -/
theorem Machine.unread_eq (m : Machine σ μ ε ρ lim) :
    m.unread = (m.todo.map fun x => x.2.unread.length).sum := by
  have go (xs : List (Owner × HostInput μ ρ)) (a : Nat) :
      xs.foldl (fun n x => n + x.2.unread.length) a = a + (xs.map fun x => x.2.unread.length).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go _ _).trans (Nat.zero_add _)

/-- When a turn is allowed: the commands that it decided and those that wait are together within both
limits, and so are the activations of every window, the messages that found no room, and the subscriptions. -/
theorem Machine.allow_iff (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    m.allow out = .ok () ↔
      m.waiting.length + out.records.size ≤ lim.commands ∧
      (m.waiting.map fun x => Commands.bytes x.2).sum +
        (out.records.toList.map fun r => Commands.bytes r.2.command).sum ≤ lim.commandBytes ∧
      (∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.route.activation.size ≤ lim.activations) ∧
      (m.todo.map fun x => x.2.unread.length).sum ≤ lim.nodes ∧
      Sub.total m.state.subscriptions ≤ lim.nodes ∧
      ∀ (o : Owner) w, m.state.windows[o]? = some w → Sub.total w.subscriptions ≤ lim.nodes := by
  have load : out.records.foldl (fun l r => l.add r.2.command) m.weight.val =
      ⟨m.waiting.length + out.records.size,(m.waiting.map fun x => Commands.bytes x.2).sum +
        (out.records.toList.map fun r => Commands.bytes r.2.command).sum⟩ := by
    rw [← Array.foldl_toList,records_load,m.weight.property]
    simp [Commands.Load.of,Machine.waiting,Function.comp_def]
  rw [Machine.allow_demand,Commands.Demand.check_iff,load,Machine.activations_max,Machine.unread_eq,Machine.subscribed_max]

/-- What is allowed fits. -/
theorem Machine.allow_fits {m : Machine σ μ ε ρ lim} {out : Output μ ε} (ok : m.allow out = .ok ()) :
    m.Fits := by
  obtain ⟨a,b,c,d,e⟩ := (m.allow_iff out).mp ok
  exact ⟨by omega,by omega,c,Nat.le_trans d (Nat.le_max_right ..),e⟩

/-- A refusal is a limit error that says which limit, and it is right. -/
theorem Machine.allow_error {m : Machine σ μ ε ρ lim} {out : Output μ ε} {e : Error}
    (failed : m.allow out = .error e) :
    ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧ lim.get kind < n ∧
      (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations ∨ kind = .nodes) :=
  Commands.Demand.check_error (m.allow_demand out ▸ failed)

/-- `allow` with the one turn that no host refuses, so that no end fails for a limit: the one with the last
output. A turn after the connection is lost is asked like any other. -/
def Machine.permit (m : Machine σ μ ε ρ lim) (out : Output μ ε) : Result Unit :=
  if out.exit.isNone then m.allow out else .ok ()

/-- When a turn is admitted. -/
theorem Machine.permit_iff (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    m.permit out = .ok () ↔ (out.exit = none → m.allow out = .ok ()) := by
  unfold permit
  cases out.exit <;> simp

/-- What is admitted before the last output fits. -/
theorem Machine.permit_fits {m : Machine σ μ ε ρ lim} {out : Output μ ε}
    (ok : m.permit out = .ok ()) (more : out.exit = none) : m.Fits :=
  allow_fits ((m.permit_iff ..).mp ok more)

/-- A refusal is that of `allow`, before the last output. -/
theorem Machine.permit_error {m : Machine σ μ ε ρ lim} {out : Output μ ε} {e : Error}
    (failed : m.permit out = .error e) : out.exit = none ∧ m.allow out = .error e := by
  unfold permit at failed
  cases h : out.exit <;> simp_all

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

/-- The declaration is from before a message that the program could not answer with a new one. Each window that was open
then remembers it (`Runtime.Renewal.failed`), so all open windows do, or none. Without an open window it would be `true` too, but
the program stops when its last window closes. -/
def State.outdated (s : State σ μ lim) : Bool :=
  s.roster.owners.all fun o => s.windows[o]?.all (·.renewal == .failed)

/-- A new window for a declaration that may be such an old one. Then the window knows from the start that its first view is
out of date, as the other windows do, and stays so until the next declaration that succeeds. -/
def aged (old : Bool) (w : WindowState μ lim) : WindowState μ lim :=
  {w with renewal := if old then .failed else w.renewal,host.route.behind := old || w.host.route.behind}

/-- What one window hears of the application's subscriptions: those to input, without the ones that
`.inWindow` gives to another window. The rest belongs to the application. -/
def windowSubs (key : WindowKey) (subs : List (Sub μ)) : List (Sub μ) :=
  subs.filterMap fun s => match s.within (· == key) with
    | .every .. | .frames .. | .appearance .. | .inWindow .. => none
    | sub => some sub

/-- In every window a list without `.inWindow` is heard as before: the subscriptions to input. -/
theorem windowSubs_plain (key : WindowKey) {subs : List (Sub μ)} (h : ∀ s ∈ subs, s.wrapped = false) :
    windowSubs key subs = subs.filter (!·.shared) := by
  unfold windowSubs
  rw [← List.filterMap_eq_filter]
  induction subs with
  | nil => rfl
  | cons s ss ih =>
    have here := h s List.mem_cons_self
    rw [List.filterMap_cons,List.filterMap_cons,ih fun x mem => h x (List.mem_cons_of_mem _ mem),
      Sub.within_plain _ here]
    cases s <;> first | rfl | contradiction

/-- No wrapper is left for the runtime of the window. -/
theorem windowSubs_wrapped (key : WindowKey) (subs : List (Sub μ)) :
    ∀ s ∈ windowSubs key subs, s.wrapped = false := by
  intro s mem
  obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp mem
  split at eq <;> cases eq
  rename_i none
  generalize x.within (· == key) = s at *
  cases s with
  | inWindow k sub => exact (none k sub rfl).elim
  | _ => rfl

/-- The list that the application keeps gives each window the same as the program's own list. -/
theorem windowSubs_resolve (key : WindowKey) (subs : List (Sub μ)) :
    windowSubs key (Sub.resolve (fun _ => false) subs) = windowSubs key subs := by
  rw [Sub.resolve_eq,windowSubs,List.filterMap_map]
  exact congrArg (List.filterMap · subs) (funext fun s => by
    simp only [Function.comp_apply,Sub.within_within])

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

/-- One window seen as a single-window runtime: its own session with the model of the application.
Its next activation gets a number that no other window has used. -/
def Machine.single (m : Machine σ μ ε ρ lim) (w : WindowState μ lim) : Runtime.State σ μ lim :=
  {w with model := m.state.model,host.route.activation := w.host.route.activation.reserve m.state.serial}

/-- The pastes that wait after a field of this window has asked for these tickets. The newest takes the
place of the one that waited, because the router has forgotten that one. -/
def queuePaste (o : Owner) (tickets : List Nat) (waiting : List (Owner × Nat)) : List (Owner × Nat) :=
  match tickets.getLast? with
  | none => waiting
  | some ticket => waiting.filter (·.1 != o) ++ [(o,ticket)]

private theorem staged_load (o : Owner) (cmds : List (Cmd μ ε)) (pending staged : List (Owner × Cmd μ ε)) :
    cmds.foldr (fun c l => l.add c) (Commands.Load.of ((pending ++ staged.reverse).map Prod.snd)) =
      .of ((pending ++ (cmds.foldr (fun c acc => (o,c) :: acc) staged).reverse).map Prod.snd) := by
  induction cmds with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldr_cons,List.foldr_cons,ih,List.reverse_cons,← List.append_assoc]
    generalize pending ++ (cs.foldr (fun c acc => (o,c) :: acc) staged).reverse = queue
    rw [List.map_append]
    exact (Commands.Load.of_concat ..).symm

-- Take over the result of one portion: the model, the captured commands and the window's session.
-- The rest of the portion stays at the head of the queue of turns.
private def absorb (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (o : Owner)
    (incoming : Host.Output μ lim) (work : Runtime.Work (σ × List (Cmd μ ε)) μ ε lim) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let s := m.state
  let (model,cmds) := work.state.model
  let next : WindowState μ lim := {work.state with model := ()}
  let more := if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: m.todo
    else if !next.host.queue.items.isEmpty then (o,.pump) :: m.todo else m.todo
  let staged := cmds.foldr (fun c acc => (o,c) :: acc) m.staged
  let state := {s with model,windows := s.windows.insert o next,serial := next.host.route.activation.issued}
  ({m with
      state,staged,todo := more,
      weight := ⟨cmds.foldr (fun c l => l.add c) m.weight.val,by rw [m.weight.property]; exact staged_load o cmds ..⟩
      pastes := queuePaste o incoming.reads m.pastes
      changed := m.changed || !(mode.application work.processed).isEmpty},
    {processed := work.processed.map (o,·),events := incoming.events.map (o,·),
     errors := (incoming.errors ++ work.errors).toArray
     refused := (incoming.refused ++ work.refused).toArray})

private def drainInput (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) (incoming : Host.Output μ lim) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let current : Runtime.State (σ × List (Cmd μ ε)) μ lim := {m.single w with model := (m.state.model,[])}
  -- What the keys of a text field ask for waits with the commands of the program, before them.
  absorb mode m o incoming (Runtime.update mode (capture p)
    {current with model := (m.state.model,incoming.writes.reverse)} {incoming with clips := []} [] e m.drive)

private def drain (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let current : Runtime.State (σ × List (Cmd μ ε)) μ lim := {m.single w with model := (m.state.model,[])}
  let incoming := Runtime.receiveInput (capture p) current e
  drainInput mode p m o e w incoming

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

-- What the execution of the command stream changes, one command at a time.
private structure Flow (σ μ ε : Type) (lim : Limits) where
  state : State σ μ lim
  clipboard : Option (Owner × Commands.Receipt μ ε)
  out : Output μ ε

-- Execute one command in its source window, with the shared ID supply.
private def commandWork (s : State σ μ lim) (w : WindowState μ lim) (c : Cmd μ ε) :
    Runtime.Work Unit μ ε lim :=
  let w := {w with host.commands.nextTask := s.nextTask,host.commands.nextEffect := s.nextEffect}
  let unit : Program Unit μ ε Unit := {
    init := ((),[]), update := fun _ _ => ((),[]),scene := fun _ => {toWindowSpec := s.declared.windows.head s.declared.nonempty} }
  Runtime.update .ordinary unit w {state := w.host} [c]

-- An accepted clipboard request goes to the in-flight slot, any other receipt to the output.
private def place (serialize : Bool) (o : Owner)
    (acc : Option (Owner × Commands.Receipt μ ε) × Output μ ε) (receipt : Commands.Receipt μ ε) :
    Option (Owner × Commands.Receipt μ ε) × Output μ ε :=
  if serialize && Clipboard.accepted receipt.request then (some (o,receipt),acc.2)
  else (acc.1,{acc.2 with records := acc.2.records.push (o,receipt)})

-- A clipboard command that waited for its slot is refused through its
-- receipt alone. Preserve other errors.
private def commandErrors (serialize : Bool) (c : Cmd μ ε) (r : Runtime.Work Unit μ ε lim) :
    List Error :=
  if serialize && Clipboard.command c then r.issued.errors.foldl List.erase r.errors else r.errors

-- `none` means that this command and everything behind it has to wait.
private def issueOne (serialize : Bool) (f : Flow σ μ ε lim) (o : Owner) (c : Cmd μ ε) :
    Option (Flow σ μ ε lim) :=
  let s := f.state
  match s.windows[o]?.filter (fun _ => s.roster.live o) with
  | some w =>
    if serialize && f.clipboard.isSome && Clipboard.command c then none else
    if serialize && Clipboard.command c && lim.clipboard < Commands.bytes c then
      let refusal := Error.limitExceeded .clipboard (Commands.bytes c) lim.clipboard
      some {f with out := {f.out with records := f.out.records.push (o,⟨c,.denied refusal⟩)}} else
    let r := commandWork s w c
    if !r.issued.retry.isEmpty then none else
    let (clipboard,out) := r.issued.records.foldl (place serialize o) (f.clipboard,f.out)
    some {
      state := {s with
        windows := s.windows.insert o r.state,stopping := s.stopping || r.issued.quit
        nextTask := r.issued.state.nextTask,nextEffect := r.issued.state.nextEffect}
      clipboard
      out := {out with
        errors := out.errors ++ (commandErrors serialize c r).toArray
        refused := out.refused ++ r.refused.toArray}}
  | none =>
    if serialize && Clipboard.command c then
      some {f with out := {f.out with
        records := f.out.records.push (o,⟨c,.denied (.notFound "retired clipboard window")⟩)}}
    else
      let (state,out) := retired s o c f.out
      some {f with state,out}

-- Execute the longest possible prefix and return the exact rest.
private def issueAll (serialize : Bool) (f : Flow σ μ ε lim) :
    List (Owner × Cmd μ ε) → Flow σ μ ε lim × List (Owner × Cmd μ ε)
  | [] => (f,[])
  | (o,c) :: rest =>
    match issueOne serialize f o c with
    | none => (f,(o,c) :: rest)
    | some next => issueAll serialize next rest

-- The same, with the load of what is left. Only the commands that were executed are counted.
private def issueLoad (serialize : Bool) (f : Flow σ μ ε lim) (l : Commands.Load) :
    List (Owner × Cmd μ ε) → (Flow σ μ ε lim × List (Owner × Cmd μ ε)) × Commands.Load
  | [] => ((f,[]),l)
  | (o,c) :: rest =>
    match issueOne serialize f o c with
    | none => ((f,(o,c) :: rest),l)
    | some next => issueLoad serialize next (l.drop c) rest

private theorem issueLoad_eq (serialize : Bool) (f : Flow σ μ ε lim) (l : Commands.Load)
    (cs : List (Owner × Cmd μ ε)) : (issueLoad serialize f l cs).1 = issueAll serialize f cs := by
  induction cs generalizing f l with
  | nil => rfl
  | cons x xs ih =>
    rw [issueLoad,issueAll]
    cases issueOne serialize f x.1 x.2 with
    | none => rfl
    | some next => exact ih _ _

private theorem issueLoad_load (serialize : Bool) (f : Flow σ μ ε lim) (l : Commands.Load)
    (cs : List (Owner × Cmd μ ε)) (exact_ : l = .of (cs.map Prod.snd)) :
    (issueLoad serialize f l cs).2 = .of (((issueLoad serialize f l cs).1.2 ++ [].reverse).map Prod.snd) := by
  induction cs generalizing f l with
  | nil => exact exact_
  | cons x xs ih =>
    rw [issueLoad]
    cases issueOne serialize f x.1 x.2 with
    | none => simpa using exact_
    | some next => exact ih _ _ (by rw [exact_]; exact Commands.Load.drop_cons ..)

-- What the execution of a part of the queue leaves behind.
private def install (m : Machine σ μ ε ρ lim) (r : (Flow σ μ ε lim × List (Owner × Cmd μ ε)) × Commands.Load)
    (load : r.2 = .of ((r.1.2 ++ [].reverse).map Prod.snd)) : Machine σ μ ε ρ lim × Output μ ε :=
  ({m with
    state := r.1.1.state,clipboard := r.1.1.clipboard,pending := r.1.2,staged := [],weight := ⟨r.2,load⟩},
    r.1.1.out)

private theorem install_eq (m : Machine σ μ ε ρ lim)
    (r : (Flow σ μ ε lim × List (Owner × Cmd μ ε)) × Commands.Load) (load)
    (x : Flow σ μ ε lim × List (Owner × Cmd μ ε)) (eq : r.1 = x) :
    install m r load = ({m with
      state := x.1.state,clipboard := x.1.clipboard,pending := x.2,staged := [],weight := ⟨_,rfl⟩},x.1.out) := by
  subst eq
  unfold install
  congr 2
  exact Subsingleton.elim _ _

-- No window has pending messages at this point. Commands, including retries,
-- see the exact activation ledger of their source window and the latest clock.
private def flush (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  install m (issueLoad m.serializeClipboard ⟨m.state,m.clipboard,out⟩ m.weight.val m.waiting)
    (issueLoad_load _ _ _ _ m.weight.property)

private theorem flush_eq (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    let r := issueAll m.serializeClipboard ⟨m.state,m.clipboard,out⟩ m.waiting
    flush m out = ({m with state := r.1.state,clipboard := r.1.clipboard,pending := r.2,staged := []
                           weight := ⟨_,rfl⟩},r.1.out) := by
  exact install_eq _ _ _ _ (issueLoad_eq ..)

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
  let live ← (delta.attach s.windows).mapM fun (slot,prev) => do
    let w ← match prev with
      | some prev => pure prev
      | none => do
        let cfg ← opening s.cfg slot.window
        pure (aged s.outdated (fresh cfg s.global.clock.now s.appearance))
    return (slot,w)
  return live.toArray

private def candidate (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Result (WindowSet μ × Delta μ × Array (Slot μ × WindowState μ lim)) := do
  let s := m.state
  let ws ← if m.changed && !s.stopping then p.windows s.model lim s.cfg.context.scale
    else pure s.declared
  let d := nextDelta s ws m.reopen
  return (ws,d,← arrange s d)

-- What a publication accumulates over its windows. New work is in reverse order.
private structure Posting (μ ε ρ : Type) (lim : Limits) where
  out : Output μ ε
  todo : List (Owner × HostInput μ ρ) := []
  windows : Std.HashMap Owner (WindowState μ lim) := ∅

private def Posting.add (a : Posting μ ε ρ lim) (o : Owner) (post : Runtime.Publication Unit μ lim) :
    Posting μ ε ρ lim :=
  {a with out := notice a.out o post,todo := (again o post).toList ++ a.todo}

-- End the lifetime of one removed window. Keep it only for its departure callbacks.
private def Posting.remove (old : Std.HashMap Owner (WindowState μ lim))
    (a : Posting μ ε ρ lim) (o : Owner) : Posting μ ε ρ lim :=
  match old[o]? with
  | none => a
  | some w =>
    let post := Runtime.shutdown w
    let next := a.add o post
    if (again (ρ := ρ) o post).isSome then {next with windows := next.windows.insert o post.state}
    else next

namespace History

/-- The state that a window hands to the publisher. After a change of the model the program has made a new declaration,
which asks for a new view and may have new texts for the fields. -/
def offeredWindow (changed : Bool) (w : WindowState μ lim) : WindowState μ lim :=
  {w with dirty := changed || w.dirty,renewal := if changed then .due else w.renewal}

end History

-- The new state of one live window, with its frame if anything has to be drawn. A declaration that failed leaves the
-- old one, which is out of date from then on.
private def repaint (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (window : WindowSpec μ) (w : WindowState μ lim) : Runtime.Publication Unit μ lim :=
  if failed then
    let kept := w.keepView
    {kept with state.focus := none,state.renewal := .failed,state.host.route.behind := true}
  else if changed || w.dirty || w.cfg.target.force || w.focus.isSome then
    Runtime.publishWindow mode (History.offeredWindow changed w) window (native window.key)
  else {state := w}

private def Posting.show (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (a : Posting μ ε ρ lim) (x : Slot μ × WindowState μ lim) : Posting μ ε ρ lim :=
  let (slot,w) := x
  let o := slot.owner
  let post := repaint mode failed changed native slot.window w
  let next := a.add o post
  let next := {next with windows := next.windows.insert o post.state}
  if post.published then
    let frame := Frame.mk o post.state.title slot.window.options post.ops post.state.host.route.focus
    {next with out := {next.out with frames := next.out.frames.push frame}}
  else next

-- The declaration to install, or the last valid one with the reason why it has to stay.
private def decide (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    WindowSet μ × Delta μ × Array (Slot μ × WindowState μ lim) × Option Error :=
  match candidate p m with
  | .ok (ws,d,slots) => (ws,d,slots,none)
  | .error err =>
    let s := m.state
    let d := nextDelta s s.declared []
    let slots := (d.attach s.windows).filterMap fun (x : Slot μ × Option (WindowState μ lim)) => Option.map (x.1,·) x.2
    (s.declared,d,slots.toArray,some err)

-- Retired states remain accessible only to internal departure continuations.
-- Drain those before the arrival callbacks from the newly published windows.
private def publishWith
    (drainCommands : Machine σ μ ε ρ lim → Output μ ε → Machine σ μ ε ρ lim × Output μ ε)
    (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let s := m.state
  let (declared,delta,slots,failed) := decide p m
  let stopping := s.stopping || delta.slots.isEmpty
  let changed := m.changed && failed.isNone
  let subs := if stopping then [] else if changed || !m.added.isEmpty then
      Sub.resolve (fun _ => false) (p.subscriptions s.model)
    else s.subscriptions
  let (base,errors) := if changed || stopping || !m.added.isEmpty then register s subs else (s,[])
  let out := {out with
    -- Init commands can close a window before its first backend announcement.
    removed := if m.added.isEmpty then delta.removed else []
    added := m.added.filter delta.state.live ++ delta.added
    errors := out.errors ++ (failed.toList ++ errors).toArray}
  let gone : Posting μ ε ρ lim := delta.removed.foldl (Posting.remove s.windows) {out}
  let done := slots.foldl (Posting.show mode failed.isSome changed (windowSubs · subs)) gone
  let out := done.out
  let next : Machine σ μ ε ρ lim := {m with
    state := {base with declared,roster := delta.state,windows := done.windows,stopping}
    todo := done.todo.reverse,changed := false,reopen := [],added := []}
  -- A close frees capacity. Resolve an orphaned head before waiting on the host.
  if next.pending.head?.any (fun (x : Owner × Cmd μ ε) => !delta.state.live x.1) then
    if next.busy then (next,out)
    else match delta.state.owners.head? with
      | some first => ({next with todo := [(first,.pump)]},out)
      | none => drainCommands next out
  else (next,out)

private def publish (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  publishWith flush mode p m out

private def finish (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let done := m.state.stopping && !m.busy && m.pending.isEmpty && m.state.roster.order.isEmpty
  (m,{out with plan := plan m,exit := if done then some 0 else none})

-- Tell the host each shape of the mouse pointer that changed. This comes after everything else, so it
-- is about the views that this turn leaves on the screen, whether or not a window was drawn.
private def point (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let now := m.state.roster.owners.map fun o => (o,m.pointer o)
  ({m with pointed := now.filter (·.2 != .arrow)},
    {out with pointers := now.filter fun x => x.2 != m.told x.1})

/-- Give one budget to the oldest waiting window and stage its commands before dispatch. -/
def serve (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Machine σ μ ε ρ lim × Output μ ε :=
  match m.todo with
  | [] => (m,{})
  | (o,e) :: tail =>
    let m := {m with todo := tail}
    match m.state.windows[o]? with
    | some w => drain mode p m o e w
    | none => (m,{errors := #[.notFound "window continuation"]})

-- No window has to be opened, closed or drawn.
private def quiet (m : Machine σ μ ε ρ lim) : Bool :=
  let s := m.state
  let redraw := s.roster.owners.any fun o => s.windows[o]?.any fun w =>
    w.dirty || w.cfg.target.force || w.closing || w.focus.isSome
  !redraw && !m.changed && !s.stopping && m.added.isEmpty && m.reopen.isEmpty &&
    s.windows.size == s.roster.order.length

-- Hand the waiting pastes to the host as soon as no command waits. With a transfer slot they go one at a
-- time into the free slot. The paste of a closed window is dropped, also while a command waits. Otherwise
-- windows that come and go behind a command that waits long would leave one each.
private def ask (m : Machine σ μ ε ρ lim) (out : Output μ ε) : Machine σ μ ε ρ lim × Output μ ε :=
  if m.pastes.isEmpty || m.busy then (m,out) else
  let live := m.pastes.filter (m.state.roster.live ·.1)
  if !m.waiting.isEmpty then ({m with pastes := live},out) else
  if m.serializeClipboard then
    match m.clipboard,live with
    | none,(o,ticket) :: rest => ({m with clipboard := some (o,.paste ticket),pastes := rest},out)
    | _,_ => ({m with pastes := live},out)
  else ({m with pastes := []},
    {out with records := out.records ++ (live.map fun x => (x.1,.paste x.2)).toArray})

-- A turn without the pastes.
private def advanceWith
    (drainCommands : Machine σ μ ε ρ lim → Output μ ε → Machine σ μ ε ρ lim × Output μ ε)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (portion : Machine σ μ ε ρ lim × Output μ ε) : Machine σ μ ε ρ lim × Output μ ε :=
  let (m,out) := portion
  if m.busy then finish m out else
  let (m,out) := drainCommands m out
  let (m,out) := if quiet m then (m,out) else publishWith drainCommands mode p m out
  let (m,out) := finish m out
  point m out

private def advance (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : Machine σ μ ε ρ lim × Output μ ε :=
  advanceWith flush p mode (serve mode p m)

/-- One shared message budget. The owner-tagged command suffix is retried
after admitting completions. Only a settled input can publish or close. A paste
into a text field is asked for last, when no command waits. -/
def resume (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ := .ordinary) : Machine σ μ ε ρ lim × Output μ ε :=
  let (m,out) := advance p m mode
  ask m out

private def target (m : Machine σ μ ε ρ lim) (o : Owner) (e : HostInput μ ρ) :
    Result (Machine σ μ ε ρ lim) :=
  if m.state.roster.live o then .ok {m with todo := [(o,e)]}
  else .error (.notFound "retired window owner")

-- A clock or input turn can replace a node between the D-Bus call and
-- this delivery. Never apply an edit based on old contents or coordinates.
private def assistReply (m : Machine σ μ ε ρ lim) (o : Owner) (a : Assist) :
    Option (WindowState μ lim × Lifecycle.Owner × A11y.Reply μ × Option Animation) :=
  let s := m.state
  if s.stopping || !s.roster.live o then none else
  match s.windows[o]? with
  | none => none
  | some w =>
    if w.closing || w.closed then none else do
    let root ← w.host.route.root
    let token := Lifecycle.Owner.mk a.expected.id a.birth
    guard (Lifecycle.owner? w.host.route.session token.id == some token)
    let policy := w.accessibilityPolicy
    let node ← (A11y.nodes root).find? (·.id == token.id)
    guard (A11y.describe w.host.route.focus policy node == a.expected)
    let (reply,animation) ← (A11y.performTransaction root token.id a.request policy).toOption
    return (w,token,reply,animation)

private def assist (m : Machine σ μ ε ρ lim) (o : Owner) (a : Assist) :
    Machine σ μ ε ρ lim :=
  match assistReply m o a with
  | none => m
  | some (_,token,.message msg,animation) => {m with todo := [(o,.retry [⟨msg,some token,animation⟩])]}
  | some (w,_,.focus id,_) =>
    {m with state.windows := m.state.windows.insert o {w with focus := some id,dirty := true}}

/-- Admit one external input: address it to its window and install the shared part of a clock sample
or of an appearance change. No message is processed and no command is executed. -/
def accept (m : Machine σ μ ε ρ lim) (input : Input μ ρ) :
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
  | .pasted o ticket text =>
    -- Cancellation frees the slot before another turn. A field can still
    -- remember the ticket, so checking for a currently occupied slot is insufficient.
    if m.serializeClipboard then throw (.invalidArgument "serialized paste requires slot completion")
    return (← target m o (.pasted ticket text),[])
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
  let (m,errors) ← accept m input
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

/-- A drop of files needs a machine without unfinished input. It says nothing for the program. -/
theorem Machine.fileDrop_quiet {m next : Machine σ μ ε ρ lim} {owner : Owner} {d : FileDrop.Drop lim}
    (success : m.fileDrop owner d = some next) :
    m.busy = false ∧ next.waiting = m.waiting ∧ next.changed = m.changed := by
  obtain ⟨_,targets,rest⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  refine ⟨?_,rfl,rfl⟩
  unfold Machine.fileTargets at targets
  cases busy : m.busy with
  | false => rfl
  | true => simp [busy,guard,failure] at targets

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

/-- As `completeClipboard`, for the request of a text field that has the slot. The text goes back with the
ticket of that request, `none` if there is no text or the host refuses. -/
def Machine.completePaste (m : Machine σ μ ε ρ lim) (owner : Owner) (text : Option String) :
    Result (Machine σ μ ε ρ lim) := do
  let some ticket := m.clipboard.bind (·.2.request.ticket?)
    | throw (.invalidArgument "unexpected paste completion")
  let m ← m.completeClipboard owner none
  if let some text := text then
    if m.state.roster.live owner && !m.state.stopping then
      return ← target m owner (.pasted ticket text)
  return m

/-- `completeClipboard` in one line for each outcome. The message goes to its window if that is still open. -/
theorem Machine.completeClipboard_eq (m : Machine σ μ ε ρ lim) (o : Owner) (msg : Option μ) :
    m.completeClipboard o msg =
      if m.busy || !(m.clipboard.any fun r => r.1 == o) then .error (.invalidArgument "unexpected clipboard completion")
      else if m.state.roster.live o && !m.state.stopping then
        .ok {m with clipboard := none, todo := match msg with
          | some message => [(o,.retry [⟨message,none,none⟩])]
          | none => m.todo}
      else .ok {m with clipboard := none} := by
  simp only [completeClipboard,target,bind,Except.bind,pure,Except.pure]
  split
  · rfl
  · cases msg <;> dsimp only <;> split
    · rfl
    · rfl
    · rename_i live
      rw [(Bool.and_eq_true_iff.mp live).1]
      rfl
    · rfl

/-- The same for the answer to a paste. -/
theorem Machine.completePaste_eq (m : Machine σ μ ε ρ lim) (o : Owner) (text : Option String) :
    m.completePaste o text = match m.clipboard.bind (·.2.request.ticket?) with
      | none => .error (.invalidArgument "unexpected paste completion")
      | some ticket =>
        if m.busy || !(m.clipboard.any fun r => r.1 == o) then .error (.invalidArgument "unexpected clipboard completion")
        else if m.state.roster.live o && !m.state.stopping then
          .ok {m with clipboard := none, todo := match text with
            | some text => [(o,.pasted ticket text)]
            | none => m.todo}
        else .ok {m with clipboard := none} := by
  simp only [completePaste,bind,Except.bind,pure,Except.pure]
  cases m.clipboard.bind (·.2.request.ticket?) with
  | none => rfl
  | some ticket =>
    dsimp only
    rw [completeClipboard_eq]
    by_cases bad : (m.busy || !(m.clipboard.any fun r => r.1 == o)) = true
    · simp only [bad,↓reduceIte]
    by_cases live : (m.state.roster.live o && !m.state.stopping) = true
    · cases text with
      | none => simp only [bad,live,↓reduceIte,Bool.false_eq_true]
      | some =>
        have here := (Bool.and_eq_true_iff.mp live).1
        have going := (Bool.and_eq_true_iff.mp live).2
        simp only [bad,here,going,↓reduceIte,Bool.false_eq_true,target,Bool.and_self]
    · cases text <;> simp only [bad,live,↓reduceIte,Bool.false_eq_true]

-- The initial session of every declared window, or the first invalid size.
private def openAll (cfg : Runtime.Config μ lim) :
    List (Slot μ) → Std.HashMap Owner (WindowState μ lim) → Result (Std.HashMap Owner (WindowState μ lim))
  | [],windows => .ok windows
  | slot :: rest,windows => do
    let w := fresh (← opening cfg slot.window) 0 {}
    openAll cfg rest (windows.insert slot.owner w)

/-- Validate every declaration and initial size before launching any window.
Only the first slot receives the program's initial command batch. -/
def start (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ := .ordinary) (serializeClipboard := false) :
    Result (Machine σ μ ε ρ lim × Output μ ε) := do
  let (model,commands) := p.init
  let declared ← p.windows model lim cfg.context.scale
  let d := WindowRoster.reconcile empty declared
  let some first := d.added.head? | throw (.invalidArgument "empty window roster")
  let windows ← openAll cfg d.slots ∅
  let state : State σ μ lim := {cfg,model,declared,roster := d.state,windows}
  return resume p {state,serializeClipboard,added := d.added,pending := commands.map (first,·)} mode

/-! ## Opt-in command policy

Use the same message budget and publication barrier, including the final flush
when the last window closes. A denied head consumes no capacity and has no
effect on the state or the in-flight slot. An allowed but blocked head keeps
the entire suffix, including any later disallowed command.
-/

namespace Restricted

/-- The host fixes the profile for a session. Only the runtime can construct
a session. Backend operations must preserve its profile index. -/
structure Session (profile : Profile) (σ μ ε ρ : Type) (lim : Limits) where
  private mk ::
  machine : Machine σ μ ε ρ lim

private def refuse (out : Output μ ε) (o : Owner) (c : Capability) : Output μ ε :=
  {out with records := out.records.push (o,denial (reason c))}

private def issue (policy : Capability.Policy) (serialize : Bool) (f : Flow σ μ ε lim) :
    List (Owner × Cmd μ ε) → Flow σ μ ε lim × List (Owner × Cmd μ ε)
  | [] => (f,[])
  | (o,c) :: rest =>
    match policy.check (Capability.command c) with
    | .error cap => issue policy serialize {f with out := refuse f.out o cap} rest
    | .ok () =>
      match issueOne serialize f o c with
      | none => (f,(o,c) :: rest)
      | some next => issue policy serialize next rest

-- The same, with the load of what is left. Only the commands that were decided are counted.
private def issueLoad (policy : Capability.Policy) (serialize : Bool) (f : Flow σ μ ε lim)
    (l : Commands.Load) :
    List (Owner × Cmd μ ε) → (Flow σ μ ε lim × List (Owner × Cmd μ ε)) × Commands.Load
  | [] => ((f,[]),l)
  | (o,c) :: rest =>
    match policy.check (Capability.command c) with
    | .error cap => issueLoad policy serialize {f with out := refuse f.out o cap} (l.drop c) rest
    | .ok () =>
      match issueOne serialize f o c with
      | none => ((f,(o,c) :: rest),l)
      | some next => issueLoad policy serialize next (l.drop c) rest

private theorem issueLoad_eq (policy : Capability.Policy) (serialize : Bool) (f : Flow σ μ ε lim)
    (l : Commands.Load) (cs : List (Owner × Cmd μ ε)) :
    (issueLoad policy serialize f l cs).1 = issue policy serialize f cs := by
  induction cs generalizing f l with
  | nil => rfl
  | cons x xs ih =>
    rw [issueLoad,issue]
    split
    · exact ih _ _
    · cases issueOne serialize f x.1 x.2 with
      | none => rfl
      | some next => exact ih _ _

private theorem issueLoad_load (policy : Capability.Policy) (serialize : Bool) (f : Flow σ μ ε lim)
    (l : Commands.Load) (cs : List (Owner × Cmd μ ε)) (exact_ : l = .of (cs.map Prod.snd)) :
    (issueLoad policy serialize f l cs).2 =
      .of (((issueLoad policy serialize f l cs).1.2 ++ [].reverse).map Prod.snd) := by
  induction cs generalizing f l with
  | nil => exact exact_
  | cons x xs ih =>
    have less : l.drop x.2 = .of (xs.map Prod.snd) := by rw [exact_]; exact Commands.Load.drop_cons ..
    rw [issueLoad]
    split
    · exact ih _ _ less
    · cases issueOne serialize f x.1 x.2 with
      | none => simpa using exact_
      | some next => exact ih _ _ less

/-- Flush pending and newly staged commands under the same policy. -/
def checkedFlush (policy : Capability.Policy) (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  install m (issueLoad policy m.serializeClipboard ⟨m.state,m.clipboard,out⟩ m.weight.val m.waiting)
    (issueLoad_load _ _ _ _ _ m.weight.property)

theorem checkedFlush_eq (policy : Capability.Policy) (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    let r := issue policy m.serializeClipboard ⟨m.state,m.clipboard,out⟩ m.waiting
    checkedFlush policy m out = ({m with
      state := r.1.state,clipboard := r.1.clipboard,pending := r.2,staged := [],weight := ⟨_,rfl⟩},r.1.out) := by
  exact install_eq _ _ _ _ (issueLoad_eq ..)

-- Field paste bypasses command issue. Observe the same retirement and waiting
-- rules as ask, but never give an unauthorized ticket to the slot or output.
/-- Transfer or refuse the live field paste requests after command processing. -/
def checkedAsk (policy : Capability.Policy) (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Machine σ μ ε ρ lim × Output μ ε :=
  match policy.check .fieldPaste with
  | .ok () => ask m out
  | .error cap =>
    if m.pastes.isEmpty || m.busy then (m,out) else
    let live := m.pastes.filter (m.state.roster.live ·.1)
    if !m.waiting.isEmpty then ({m with pastes := live},out) else
    ({m with pastes := []}, live.foldl (fun a x => refuse a x.1 cap) out)

-- Also discard the command payload on ordinary runtime denials such as
-- expired activation. Retain the owner's identity and the existing reason.
private def redact (x : Owner × Commands.Receipt μ ε) : Owner × Commands.Receipt μ ε :=
  match x.2.request with
  | .denied e => (x.1,denial e)
  | _ => x

variable {cfg : Profile}

/-- Only a granted read can return a message. A field ticket or write
may be released here, but neither has an ordinary read callback. The
underlying completion checks the owner and requires an idle machine. -/
def Session.completeClipboard (s : Session cfg σ μ ε ρ lim) (o : Owner) (msg : Option μ) :
    Result (Session cfg σ μ ε ρ lim) := do
  let reply := match s.machine.clipboard with
    | some (_,{request := .clipboardRead _,..}) =>
      if Capability.clipboardRead ∈ cfg.policy.grants then msg else none
    | _ => none
  return ⟨← s.machine.completeClipboard o reply⟩

/-- Treat an ungranted field completion as cancellation. Keep ordinary
ticket and owner checks, including cleanup of a matching slot. -/
def Session.completePaste (s : Session cfg σ μ ε ρ lim) (o : Owner) (text : Option String) :
    Result (Session cfg σ μ ε ρ lim) := do
  let answer := if Capability.fieldPaste ∈ cfg.policy.grants then text else none
  return ⟨← s.machine.completePaste o answer⟩

/-- Cancellation is a separate host operation, outside the command queue.
A backend passing a foreign machine with outstanding tasks to a task-free
profile gets an explicit error if publication tries to cancel one. -/
def release (cfg : Profile) (out : Output μ ε) : Output μ ε :=
  {out with
    records := out.records.map redact
    cancelTasks := if Capability.task ∈ cfg.policy.grants then out.cancelTasks else #[]
    errors := if Capability.task ∈ cfg.policy.grants ∨ out.cancelTasks.isEmpty then out.errors
      else out.errors.push (reason .task)}

/-- The only input for which restricted staging replaces ordinary routing.
Use the reserved activation ledger and currently installed subscriptions. -/
def deniedCut? (cfg : Profile) (s : Runtime.State σ μ lim) (e : HostInput μ ρ) :
    Option (Route.Output μ lim SecureAction.State) :=
  if Capability.clipboardWrite ∈ cfg.policy.grants then none else
  match e with
  | .native (.key k) =>
    let h := s.dispatchHost
    match hit : Route.cutTarget? h.route k with
    | some f => some (Route.refusedCut (Host.routing s.cfg.host s.subscriptions) h.route h.clock.now k f hit)
    | none => none
  | _ => none

/-- Replace the field edit before queuing any handlers. Keep the validated event,
activation and passive subscriptions in this same input portion. -/
def cutInput (cfg : Profile) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (e : HostInput μ ρ) :
    Host.Output μ lim :=
  match deniedCut? cfg s e with
  | none => Runtime.receiveInput p s e
  | some r =>
    {Host.enqueueTransactions {s.dispatchHost with route := r.state} r.emissions with
      errors := r.errors,events := r.events,clips := r.clips}

/-- A refusal changes neither the owner's input history nor the ordered
clipboard requests. Only the local edit and its change handler are suppressed. -/
theorem cutInput_spec (cfg : Profile) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (e : HostInput μ ρ) :
    let a := cutInput cfg p s e
    let b := Runtime.receiveInput p s e
    a.events = b.events ∧ a.state.route.activation = b.state.route.activation ∧ a.clips = b.clips := by
  simp only [cutInput,deniedCut?]
  split
  · exact ⟨rfl,rfl,rfl⟩
  rename_i r eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i k
  split at eq <;> try contradiction
  rename_i f hit
  cases eq
  exact (Route.refusedCut_spec (Host.routing s.cfg.host s.subscriptions)
    s.dispatchHost.route s.dispatchHost.clock.now k f hit).2.2

/-- Serve the same budget as ordinary windows with the input checked before
the field's change handler can enqueue an application message. -/
def stage (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Machine σ μ ε ρ lim × Output μ ε :=
  match m.todo with
  | [] => (m,{})
  | (o,e) :: tail =>
    match m.state.windows[o]? with
    | some w => drainInput mode p {m with todo := tail} o e w (cutInput cfg p (m.single w) e)
    | none => ({m with todo := tail},{errors := #[.notFound "window continuation"]})

/-- Continue one budget. Both flush sites and the field paste path use the
profile selected at startup, including when retrying a blocked command. -/
def resume (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim)
    (mode : Runtime.Mode μ := .ordinary) : Session cfg σ μ ε ρ lim × Output μ ε :=
  let (m,out) := advanceWith (checkedFlush cfg.policy) p mode (stage cfg mode p s.machine)
  let (next,out) := checkedAsk cfg.policy m out
  (⟨next⟩,release cfg out)

/-- Direct field answers require their own grant. Ordinary read permission
does not cover them. Other inputs retain their usual admission rules. -/
def pasteDenied (cfg : Profile) : Input μ ρ → Bool
  | .pasted .. => if Capability.fieldPaste ∈ cfg.policy.grants then false else true
  | _ => false

/-- Reject an unsolicited field reply before admission, even if a denied
request left a matching ticket on the route. Permitted inputs retain the
ordinary busy and lifetime checks before the restricted budget. -/
def step (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (input : Input μ ρ)
    (mode : Runtime.Mode μ := .ordinary) : Result (Session cfg σ μ ε ρ lim × Output μ ε) := do
  if pasteDenied cfg input then throw (reason .fieldPaste)
  if s.machine.busy then throw (.invalidArgument "resume the pending window input first")
  let (m,errors) ← accept s.machine input
  let (next,out) := resume p (cfg := cfg) ⟨m⟩ mode
  return (next,{out with errors := errors.toArray ++ out.errors})

/-- Start with the ordinary initial declarations, sizes and owner assignment.
The first command already passes through the restricted budget. -/
def start (cfg : Profile) (p : Program σ μ ε ρ) (config : Runtime.Config μ lim)
    (mode : Runtime.Mode μ := .ordinary) (serializeClipboard := false) :
    Result (Session cfg σ μ ε ρ lim × Output μ ε) := do
  let (model,commands) := p.init
  let declared ← p.windows model lim config.context.scale
  let d := WindowRoster.reconcile empty declared
  let some first := d.added.head? | throw (.invalidArgument "empty window roster")
  let windows ← openAll config d.slots ∅
  let state : State σ μ lim := {cfg := config,model,declared,roster := d.state,windows}
  return resume p (cfg := cfg)
    ⟨{state,serializeClipboard,added := d.added,pending := commands.map (first,·)}⟩ mode

/-- Backend continuation for a raw machine held alongside transport state.
Use the fixed profile of the launching host even after the backend updates
the clock, completes a transfer or admits a drop. -/
def resumeMachine (profile : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : Machine σ μ ε ρ lim × Output μ ε :=
  let (next,out) := resume (cfg := profile) p ⟨m⟩ mode
  (next.machine,out)

/-- Backend input adapter for the same fixed profile as `resumeMachine`. -/
def stepMachine (profile : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (input : Input μ ρ) (mode : Runtime.Mode μ) : Result (Machine σ μ ε ρ lim × Output μ ε) := do
  let (next,out) ← step (cfg := profile) p ⟨m⟩ input mode
  return (next.machine,out)

end Restricted

/-! ## What one turn does

A turn is one call of `resume`. `step` is `accept` and then one turn, and `start` ends with one.
The definitions below name what the statements in `Spec/Correctness/WindowRuntime.lean` speak
about. No running code uses them. -/

/-- The window whose turn it is, with its waiting input. -/
def Machine.turn? (m : Machine σ μ ε ρ lim) : Option (Owner × HostInput μ ρ × WindowState μ lim) :=
  m.todo.head?.bind fun (o,e) => (m.state.windows[o]?).map (o,e,·)

/-- What the keys for copy and cut in a text field ask for in the turn that comes now. These commands belong
to the window whose turn it is. No program issues them. -/
def Machine.fieldWrites (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : List (Cmd μ ε) :=
  match m.turn? with
  | some (_,e,w) => (Runtime.receiveInput p (m.single w) e).writes
  | none => []

/-- The pastes that wait in the turn that comes now: the older ones and the one that its input asks for. -/
def Machine.asking (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : List (Owner × Nat) :=
  match m.turn? with
  | some (o,e,w) => queuePaste o (Runtime.receiveInput p (m.single w) e).reads m.pastes
  | none => m.pastes

/-- The routing state by which a turn judges the commands of a window. For the window whose turn it
is this is the state after its input, otherwise the state that the window has. -/
def Machine.judge (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) :
    Option (Route.State μ lim SecureAction.State) :=
  (m.state.windows[o]?).map fun w =>
    match m.todo.head? with
    | some (x,e) => if x = o then (Runtime.receiveInput p (m.single w) e).state.route else w.host.route
    | none => w.host.route

/-- How the receipts of a turn reach the host: all are in the output, in order, except at most one
accepted clipboard request. That one is in the transfer slot, which was free. -/
def Delivered (slot : Option (Owner × Commands.Receipt μ ε)) (issued records : List (Owner × Commands.Receipt μ ε))
    (next : Option (Owner × Commands.Receipt μ ε)) : Prop :=
  (records = issued ∧ next = slot) ∨
  (slot = none ∧ ∃ before r after, issued = before ++ r :: after ∧ records = before ++ after ∧
    next = some r ∧ Clipboard.accepted r.2.request = true)

/-- Where a receipt comes from. Either the command was executed against the ledger and the session of
its own window, or that window is closed. A closed window can only send an application effect, quit,
or be denied. -/
def Authentic (judge : Owner → Option (Route.State μ lim SecureAction.State))
    (x : Owner × Commands.Receipt μ ε) : Prop :=
  (∃ r, judge x.1 = some r ∧ ∃ u v : Commands.State μ lim,
    Commands.issue r.activation r.session none u x.2.command = some (v,x.2.request)) ∨
  (∃ id e, x.2.command = .app e ∧ x.2.request = .app id e) ∨
  (x.2.command = .quit ∧ x.2.request = .quit) ∨ ∃ reason, x.2.request = .denied reason

/-- No message is forgotten: a window with queued messages has a turn to come. -/
def Machine.Kept (m : Machine σ μ ε ρ lim) : Prop :=
  ∀ (o : Owner) (w : WindowState μ lim), m.state.windows[o]? = some w → w.host.queue.items ≠ #[] →
    ∃ e, (o,e) ∈ m.todo

/-- What a window may have installed: nothing yet or no longer, or its own part of the list that the
program gave for some model. -/
def Hears (p : Program σ μ ε ρ) (key : WindowKey) (subs : List (Sub μ)) : Prop :=
  subs = [] ∨ ∃ model, subs = windowSubs key (p.subscriptions model)

/-- Every window has only its own part of the program's subscriptions installed. The application
keeps the whole list for the next publications. -/
def Machine.Heard (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : Prop :=
  (m.state.subscriptions = [] ∨
    ∃ model, m.state.subscriptions = Sub.resolve (fun _ => false) (p.subscriptions model)) ∧
  ∀ (o : Owner) (w : WindowState μ lim), m.state.windows[o]? = some w → Hears p o.key w.subscriptions

/-- An authentic receipt is that of a command, never a paste into a text field. -/
theorem Authentic.commanded {judge : Owner → Option (Route.State μ lim SecureAction.State)}
    {x : Owner × Commands.Receipt μ ε} (h : Authentic judge x) : x.2.request.ticket? = none := by
  rcases h with ⟨_,_,_,_,made⟩ | ⟨_,_,_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
  · exact Commands.issue_ticket _ _ _ _ _ _ _ made
  all_goals rw [eq]; rfl

private theorem Delivered.trans {a b c : Option (Owner × Commands.Receipt μ ε)}
    {xs ys rs ts : List (Owner × Commands.Receipt μ ε)}
    (h : Delivered a xs rs b) (k : Delivered b ys ts c) : Delivered a (xs ++ ys) (rs ++ ts) c := by
  rcases h with ⟨rfl,rfl⟩ | ⟨free,x,r,y,rfl,rfl,rfl,ok⟩
  · rcases k with ⟨rfl,rfl⟩ | ⟨free,x,r,y,rfl,rfl,rfl,ok⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨free,rs ++ x,r,y,by simp,by simp,rfl,ok⟩
  · rcases k with ⟨rfl,rfl⟩ | ⟨taken,_⟩
    · exact .inr ⟨free,x,r,y ++ ts,by simp,by simp,rfl,ok⟩
    · contradiction

/-- Only a live generation can supply a ledger for command authorization.
A retained departure window is still stored but no longer eligible. -/
def State.liveRoute (s : State σ μ lim) (o : Owner) : Option (Route.State μ lim SecureAction.State) :=
  if s.roster.live o then (s.windows[o]?).map (·.host.route) else none

/-- The text of the command in the transfer slot is within the limit for a clipboard. -/
def SlotFits (lim : Limits) (slot : Option (Owner × Commands.Receipt μ ε)) : Prop :=
  ∀ x, slot = some x → Commands.bytes x.2.command ≤ lim.clipboard

private structure Ran (f g : Flow σ μ ε lim) (issued : List (Owner × Commands.Receipt μ ε)) : Prop where
  records : ∃ rs, g.out.records.toList = f.out.records.toList ++ rs ∧
    Delivered f.clipboard issued rs g.clipboard
  model : g.state.model = f.state.model
  cfg : g.state.cfg = f.state.cfg
  stop : g.state.stopping = false → f.state.stopping = false
  declared : g.state.declared = f.state.declared
  roster : g.state.roster = f.state.roster
  subs : g.state.subscriptions = f.state.subscriptions
  hears : ∀ o : Owner, (g.state.windows[o]?).map (·.subscriptions) = (f.state.windows[o]?).map (·.subscriptions)
  authorized : ∀ x ∈ issued, Authentic f.state.liveRoute x
  serial : g.state.serial = f.state.serial
  global : g.state.global = f.state.global
  clock : ∀ o : Owner, (g.state.windows[o]?).map (·.host.clock) = (f.state.windows[o]?).map (·.host.clock)
  route : ∀ o : Owner, (g.state.windows[o]?).map (·.host.route) = (f.state.windows[o]?).map (·.host.route)
  idle : (∀ (o : Owner) w, f.state.windows[o]? = some w → w.host.queue.items = #[]) →
    ∀ (o : Owner) w, g.state.windows[o]? = some w → w.host.queue.items = #[]
  closed : (∀ o, f.state.roster.live o = false) → g.state.windows = f.state.windows ∧
    ∀ x ∈ issued, ∀ judge : Owner → Option (Route.State μ lim SecureAction.State), Authentic judge x
  rest : g.out = {f.out with records := g.out.records,errors := g.out.errors,refused := g.out.refused}
  refused : f.out.refused.toList.Sublist f.out.errors.toList →
    g.out.refused.toList.Sublist g.out.errors.toList
  hosts : ∀ o : Owner, (g.state.windows[o]?).map (·.cfg.host) = (f.state.windows[o]?).map (·.cfg.host)
  renewals : (∀ (o : Owner) w, f.state.windows[o]? = some w → w.host.queue.items = #[]) →
    ∀ o : Owner, (g.state.windows[o]?).map (·.renewal) = (f.state.windows[o]?).map (·.renewal)
  wants : ∀ o : Owner, (f.state.windows[o]?).any (·.dirty) = true → (g.state.windows[o]?).any (·.dirty) = true
  slot : SlotFits lim f.clipboard → SlotFits lim g.clipboard

-- Recover the original routing statement by forgetting the live-owner check.
private theorem Ran.authentic {f g : Flow σ μ ε lim} {issued : List (Owner × Commands.Receipt μ ε)}
    (h : Ran f g issued) :
    ∀ x ∈ issued, Authentic (fun o => (f.state.windows[o]?).map (·.host.route)) x := by
  intro x hx
  rcases h.authorized x hx with ⟨r,hit,action⟩ | other
  · unfold State.liveRoute at hit
    split at hit <;> try contradiction
    exact .inl ⟨r,hit,action⟩
  · exact .inr other

private theorem Ran.refl (f : Flow σ μ ε lim) : Ran f f [] where
  records := ⟨[],by simp,.inl ⟨rfl,rfl⟩⟩
  model := rfl
  cfg := rfl
  stop h := h
  declared := rfl
  roster := rfl
  subs := rfl
  hears _ := rfl
  authorized := fun _ h => (List.not_mem_nil h).elim
  serial := rfl
  global := rfl
  clock _ := rfl
  route _ := rfl
  idle h := h
  closed _ := ⟨rfl,fun _ h => (List.not_mem_nil h).elim⟩
  rest := rfl
  refused h := h
  hosts _ := rfl
  renewals _ _ := rfl
  wants _ h := h
  slot h := h

private theorem Ran.trans {f g h : Flow σ μ ε lim} {xs ys : List (Owner × Commands.Receipt μ ε)}
    (a : Ran f g xs) (b : Ran g h ys) : Ran f h (xs ++ ys) where
  records := by
    obtain ⟨rs,eq,d⟩ := a.records
    obtain ⟨ts,eq',d'⟩ := b.records
    exact ⟨rs ++ ts,by rw [eq',eq,List.append_assoc],d.trans d'⟩
  model := b.model.trans a.model
  cfg := b.cfg.trans a.cfg
  stop h := a.stop (b.stop h)
  declared := b.declared.trans a.declared
  roster := b.roster.trans a.roster
  subs := b.subs.trans a.subs
  hears o := (b.hears o).trans (a.hears o)
  authorized x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact a.authorized x hx
    · have same : g.state.liveRoute = f.state.liveRoute := by
        funext o
        simp only [State.liveRoute,a.roster,a.route]
      rw [← same]
      exact b.authorized x hx
  serial := b.serial.trans a.serial
  global := b.global.trans a.global
  clock o := (b.clock o).trans (a.clock o)
  route o := (b.route o).trans (a.route o)
  idle h := b.idle (a.idle h)
  closed h := by
    obtain ⟨eq,auth⟩ := a.closed h
    obtain ⟨eq',auth'⟩ := b.closed (by rw [a.roster]; exact h)
    exact ⟨eq'.trans eq,fun x hx => (List.mem_append.mp hx).elim (auth x) (auth' x)⟩
  rest := by rw [b.rest,a.rest]
  refused h := b.refused (a.refused h)
  hosts o := (b.hosts o).trans (a.hosts o)
  renewals h o := (b.renewals (a.idle h) o).trans (a.renewals h o)
  wants o h := b.wants o (a.wants o h)
  slot h := b.slot (a.slot h)

private theorem commandWork_issued (s : State σ μ lim) (w : WindowState μ lim) (c : Cmd μ ε) :
    (commandWork s w c).issued = Commands.run w.host.route.activation w.host.route.session
      {w.host.commands with nextTask := s.nextTask,nextEffect := s.nextEffect} [c] := by
  have none (q : Program Unit μ ε Unit) (h : q.update = fun _ _ => ((),[])) (xs : List μ)
      (b : Snapshot.Batch Unit μ ε) : (xs.foldl (Snapshot.update q) b).commands = b.commands := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih]; simp [Snapshot.update,h]
  simp only [commandWork,Runtime.update]
  rw [Snapshot.fold_eq,none _ rfl]
  rfl

private theorem commandWork_renewal (s : State σ μ lim) (w : WindowState μ lim) (c : Cmd μ ε)
    (idle : w.host.queue.items = #[]) : (commandWork s w c).state.renewal = w.renewal := by
  have none_ : (commandWork s w c).processed = [] := by
    have order := (Host.drain_order (lim := lim) {w.host with
      commands.nextTask := s.nextTask,commands.nextEffect := s.nextEffect}).1
    rw [show (Host.State.queue _).items = #[] from idle] at order
    have empty := (List.append_eq_nil_iff.mp order).1
    change List.filterMap _ _ = []
    rw [empty]
    rfl
  unfold commandWork at none_ ⊢
  rw [Runtime.update_renewal,none_]
  dsimp only
  cases w.renewal <;> rfl

private theorem commandWork_refused (s : State σ μ lim) (w : WindowState μ lim) (c : Cmd μ ε) :
    ((commandWork s w c).issued.errors ++ (commandWork s w c).refused).Sublist (commandWork s w c).errors :=
  Runtime.update_refused _ _ _ _ _ _ _

private theorem commandErrors_refused (serialize : Bool) (c : Cmd μ ε) (r : Runtime.Work Unit μ ε lim)
    (h : (r.issued.errors ++ r.refused).Sublist r.errors) :
    r.refused.Sublist (commandErrors serialize c r) := by
  have aux (xs ys es : List Error) (h : (xs ++ ys).Sublist es) : ys.Sublist (xs.foldl List.erase es) := by
    induction xs generalizing es with
    | nil => exact h
    | cons x xs ih => exact ih _ (by simpa using h.erase x)
  unfold commandErrors
  split
  · exact aux _ _ _ h
  · exact (List.sublist_append_right _ _).trans h

private theorem drained {h : Host.State μ lim} (empty : h.queue.items = #[]) :
    (Host.drain h).state.queue.items = #[] := by
  have := (Host.drain_order h).1
  rw [empty] at this
  simpa using (List.append_eq_nil_iff.mp this).2

private theorem accepted_command {a : Activation.State} {session : Lifecycle.Session μ}
    {u v : Commands.State μ lim} {c : Cmd μ ε} {q : Commands.Request μ ε}
    (h : Commands.issue a session none u c = some (v,q)) (ok : Clipboard.accepted q = true) :
    Clipboard.command c = true := by
  unfold Clipboard.accepted at ok
  split at ok
  · have := (Cmd.execute_checked _ _ _ _ _ (Commands.issued_guard _ _ _ u v c _ _ h)).1
    rw [this]; rfl
  · cases c with
    | clipboardRead => rfl
    | task job =>
      have eq : Commands.issue (ε := ε) a session none u (.task job) =
          if ex : u.jobs.length < lim.eventQueue then some ({u with
            nextTask := u.nextTask+1,jobs := ⟨u.nextTask,none⟩ :: u.jobs
            jobsBound := Nat.succ_le_of_lt ex},.task u.nextTask job) else none := rfl
      rw [eq] at h
      split at h <;> cases h
    | after d msg =>
      have eq : Commands.issue (ε := ε) a session none u (.after d msg) =
          match u.timers.after a.now d msg with
          | (timers,none) => some ({u with timers},.scheduled (a.now+d))
          | (_,some _) => none := rfl
      rw [eq] at h
      split at h <;> cases h
    | app e =>
      simp only [Commands.issue,Cmd.execute] at h
      split at h <;> cases h
    | _ =>
      first
      | rfl
      | (cases h; done)
      | (simp only [Commands.issue,Cmd.execute] at h
         split at h <;> rename_i eq <;> (try split at eq) <;> cases eq <;> cases h)
  · cases Commands.issue_ticket _ _ _ _ _ _ _ h
  · contradiction

private theorem retired_ran (f : Flow σ μ ε lim) (o : Owner) (c : Cmd μ ε) :
    ∃ r, r.command = c ∧
      Ran f {f with state := (retired f.state o c f.out).1,out := (retired f.state o c f.out).2} [(o,r)] := by
  have deny : Ran f {f with out := {f.out with
        records := f.out.records.push (o,⟨c,.denied (.notFound "retired command window")⟩)
        errors := f.out.errors.push (.notFound "retired command window")}}
      [(o,⟨c,.denied (.notFound "retired command window")⟩)] :=
    { Ran.refl f with
      records := ⟨_,by simp,.inl ⟨rfl,rfl⟩⟩
      authorized := by simp [Authentic]
      closed := fun _ => ⟨rfl,by simp [Authentic]⟩
      rest := rfl
      refused := fun h => by simpa using h.trans (List.sublist_append_left _ _) }
  cases c with
  | app e => exact ⟨⟨.app e,.app f.state.nextEffect e⟩,rfl,
      { Ran.refl f with
        records := ⟨_,by simp [retired],.inl ⟨rfl,rfl⟩⟩
        authorized := by simp [Authentic]
        closed := fun _ => ⟨rfl,by simp [Authentic]⟩
        rest := rfl }⟩
  | quit => exact ⟨⟨.quit,.quit⟩,rfl,
      { Ran.refl f with
        records := ⟨_,by simp [retired],.inl ⟨rfl,rfl⟩⟩
        stop := nofun
        authorized := by simp [Authentic]
        closed := fun _ => ⟨rfl,by simp [Authentic]⟩
        rest := rfl }⟩
  | _ => exact ⟨_,rfl,deny⟩

private theorem issueOne_ran (serialize : Bool) (f g : Flow σ μ ε lim) (o : Owner) (c : Cmd μ ε)
    (h : issueOne serialize f o c = some g) : ∃ r, r.command = c ∧ Ran f g [(o,r)] := by
  unfold issueOne at h
  dsimp only at h
  split at h
  · rename_i w found
    obtain ⟨here,live⟩ := Option.filter_eq_some_iff.mp found
    split at h
    · contradiction
    rename_i free
    split at h
    · cases h
      exact ⟨⟨c,.denied (.limitExceeded .clipboard (Commands.bytes c) lim.clipboard)⟩,rfl,{ Ran.refl f with
        records := ⟨_,by simp,.inl ⟨rfl,rfl⟩⟩
        authorized := by simp [Authentic]
        closed := fun _ => ⟨rfl,by simp [Authentic]⟩
        rest := rfl }⟩
    rename_i small
    split at h
    · contradiction
    rename_i all
    cases h
    have ran := commandWork_issued f.state w c
    rw [Commands.run_cons] at ran
    cases hi : Commands.issue w.host.route.activation w.host.route.session none
        {w.host.commands with nextTask := f.state.nextTask,nextEffect := f.state.nextEffect} c with
    | none => rw [hi] at ran; simp [ran] at all
    | some z =>
      obtain ⟨t,q⟩ := z
      rw [hi] at ran
      have recs : (commandWork f.state w c).issued.records = [⟨c,q⟩] := by rw [ran]; rfl
      have route : (commandWork f.state w c).state.host.route = w.host.route := rfl
      have errs := commandErrors_refused serialize c _ (commandWork_refused f.state w c)
      refine ⟨⟨c,q⟩,rfl,?_⟩
      rw [recs]
      simp only [List.foldl_cons,List.foldl_nil,place]
      constructor
      · dsimp only
        split
        · rename_i taken
          simp only [Bool.and_eq_true] at taken
          have cmd := accepted_command hi taken.2
          have empty : f.clipboard = none := by
            simpa [taken.1,cmd] using free
          exact ⟨[],by simp,.inr ⟨empty,[],_,[],rfl,rfl,rfl,taken.2⟩⟩
        · exact ⟨[(o,⟨c,q⟩)],by simp,.inl ⟨rfl,rfl⟩⟩
      · rfl
      · rfl
      · intro go
        exact (Bool.or_eq_false_iff.mp go).1
      · rfl
      · rfl
      · rfl
      · intro x
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i eq
          cases eq_of_beq eq
          rw [here]; rfl
        · rfl
      · intro x hx
        cases List.mem_singleton.mp hx
        exact .inl ⟨_,by simp only [State.liveRoute,live,↓reduceIte,here,Option.map_some],_,_,hi⟩
      · rfl
      · rfl
      · intro x
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i eq
          cases eq_of_beq eq
          rw [here]; rfl
        · rfl
      · intro x
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i eq
          cases eq_of_beq eq
          rw [here]; rfl
        · rfl
      · intro idle x v
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · intro eq
          cases eq
          exact drained (idle o w here)
        · exact idle x v
      · intro dead
        rw [dead] at live
        contradiction
      · split <;> rfl
      · intro sub
        split <;> simpa using sub.append errs
      · intro x
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i eq
          cases eq_of_beq eq
          rw [here]
          exact congrArg some (Runtime.update_host ..)
        · rfl
      · intro idle x
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i eq
          cases eq_of_beq eq
          rw [here]
          exact congrArg some (commandWork_renewal _ _ _ (idle o w here))
        · rfl
      · intro x
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i eq
          cases eq_of_beq eq
          rw [here]
          exact fun old => Runtime.update_dirty _ _ _ _ _ _ _ (.inl old)
        · exact id
      · intro old x held
        dsimp only at held
        split at held
        · rename_i taken
          cases held
          simp only [Bool.and_eq_true] at taken
          simpa [taken.1,accepted_command hi taken.2] using small
        · exact old x held
  · split at h
    · cases h
      exact ⟨⟨c,.denied (.notFound "retired clipboard window")⟩,rfl,{ Ran.refl f with
        records := ⟨_,by simp,.inl ⟨rfl,rfl⟩⟩
        authorized := by simp [Authentic]
        closed := fun _ => ⟨rfl,by simp [Authentic]⟩
        rest := rfl }⟩
    · cases h
      exact retired_ran f o c

namespace Restricted

/-- Proof-only trace of a flush. The original command is a witness, never
part of a denial in the host output. -/
abbrev Decision (μ ε : Type) := Owner × Cmd μ ε × Commands.Receipt μ ε

/-- A permitted command uses the ordinary runtime with its own owner.
An omitted grant replaces even a retired owner's command by one refusal. -/
def Classified (policy : Capability.Policy) (x : Decision μ ε) : Prop :=
  if Capability.command x.2.1 ∈ policy.grants then x.2.2.command = x.2.1
  else x.2.2 = denial (reason (Capability.command x.2.1))

/-- Only a permitted head blocked by the ordinary runtime may stay pending. -/
def Blocked (policy : Capability.Policy) (m : Machine σ μ ε ρ lim) (out : Output μ ε)
    (x : Owner × Cmd μ ε) : Prop :=
  Capability.command x.2 ∈ policy.grants ∧
    issueOne m.serializeClipboard ⟨m.state,m.clipboard,out⟩ x.1 x.2 = none

private theorem issue_ran (policy : Capability.Policy) (serialize : Bool)
    (f : Flow σ μ ε lim) (cs : List (Owner × Cmd μ ε)) :
    ∃ trace : List (Decision μ ε),
      trace.map (fun x => (x.1,x.2.1)) ++ (issue policy serialize f cs).2 = cs ∧
      (∀ x ∈ trace, Classified policy x) ∧
      Ran f (issue policy serialize f cs).1 (trace.map fun x => (x.1,x.2.2)) ∧
      ∀ x, (issue policy serialize f cs).2.head? = some x →
        Capability.command x.2 ∈ policy.grants ∧
          issueOne serialize (issue policy serialize f cs).1 x.1 x.2 = none := by
  induction cs generalizing f with
  | nil => exact ⟨[],rfl,by simp,.refl f,by simp [issue]⟩
  | cons x xs ih =>
    obtain ⟨o,c⟩ := x
    rw [issue]
    by_cases grant : Capability.command c ∈ policy.grants
    · simp only [Capability.Policy.check,ite_eq_left grant]
      cases h : issueOne serialize f o c with
      | none =>
        refine ⟨[],rfl,by simp,.refl f,?_⟩
        intro x eq
        cases eq
        exact ⟨grant,h⟩
      | some g =>
        obtain ⟨r,orig,one⟩ := issueOne_ran serialize f g o c h
        obtain ⟨trace,eq,checked,ran,stuck⟩ := ih g
        exact ⟨(o,c,r) :: trace,by simp only [List.map_cons,List.cons_append,eq],
          List.forall_mem_cons.mpr ⟨by simp [Classified,grant,orig],checked⟩,one.trans ran,stuck⟩
    · simp only [Capability.Policy.check,ite_eq_right grant]
      let cap := Capability.command c
      let g := {f with out := refuse f.out o cap}
      have one : Ran f g [(o,denial (reason cap))] :=
        { Ran.refl f with
          records := ⟨_,by simp [g,refuse],.inl ⟨rfl,rfl⟩⟩
          authorized := by simp [Authentic,denial]
          closed := fun _ => ⟨rfl,by simp [Authentic,denial]⟩
          rest := rfl }
      obtain ⟨trace,eq,checked,ran,stuck⟩ := ih g
      exact ⟨(o,c,denial (reason cap)) :: trace,congrArg (List.cons (o,c)) eq,
        List.forall_mem_cons.mpr ⟨by simp [Classified,grant,cap],checked⟩,one.trans ran,stuck⟩

/-- The actual restricted flush consumes the longest possible prefix. This
includes the pending suffix of an earlier turn, followed by all newly staged
commands, regardless of which messages or callbacks produced them. -/
theorem flush_order (policy : Capability.Policy) (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    let result := checkedFlush policy m out
    ∃ trace : List (Decision μ ε), ∃ rs,
      trace.map (fun x => (x.1,x.2.1)) ++ result.1.waiting = m.waiting ∧
      (∀ x ∈ trace, Classified policy x) ∧
      result.2.records.toList = out.records.toList ++ rs ∧
      Delivered m.clipboard (trace.map fun x => (x.1,x.2.2)) rs result.1.clipboard ∧
      (∀ x ∈ trace, Authentic (fun o => (m.state.windows[o]?).map (·.host.route)) (x.1,x.2.2)) ∧
      ∀ x, result.1.waiting.head? = some x → Blocked policy result.1 result.2 x := by
  obtain ⟨trace,eq,checked,ran,stuck⟩ :=
    issue_ran policy m.serializeClipboard ⟨m.state,m.clipboard,out⟩ m.waiting
  obtain ⟨rs,records,delivered⟩ := ran.records
  rw [checkedFlush_eq]
  refine ⟨trace,rs,?_,checked,records,delivered,?_,?_⟩
  · simpa [Machine.waiting] using eq
  · intro x hx
    exact ran.authentic _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  · intro x h
    apply stuck x
    simpa [Machine.waiting] using h

private theorem paste_records (xs : List (Owner × Nat)) (out : Output μ ε) :
    (xs.foldl (fun a x => refuse a x.1 .fieldPaste) out).records.toList =
      out.records.toList ++ xs.map (fun x => (x.1,denial (reason .fieldPaste))) := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih]; simp [refuse]

/-- A denied automatic paste never occupies a transfer slot, including
when an unrelated transfer is in flight. At a settled boundary retire the
queue, reporting one refusal per live ticket in order. -/
theorem ask_denied (policy : Capability.Policy) (m : Machine σ μ ε ρ lim) (out : Output μ ε)
    (no : Capability.fieldPaste ∉ policy.grants) :
    let result := checkedAsk policy m out
    result.1.clipboard = m.clipboard ∧
    if m.busy then result = (m,out) else
    if !m.waiting.isEmpty then
      result = ({m with pastes := m.pastes.filter (m.state.roster.live ·.1)},out) else
      result.1 = {m with pastes := []} ∧
      result.2.records.toList = out.records.toList ++
        (m.pastes.filter (m.state.roster.live ·.1)).map
          (fun x => (x.1,denial (reason .fieldPaste))) := by
  simp only [checkedAsk,Capability.Policy.check,ite_eq_right no]
  by_cases empty : m.pastes = []
  · cases m; simp_all
  · simp only [List.isEmpty_iff,empty,false_or,Bool.or_eq_true]
    split
    · exact ⟨rfl,rfl⟩
    split
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,paste_records _ _⟩

end Restricted

private theorem issueAll_ran (serialize : Bool) (f : Flow σ μ ε lim) (cs : List (Owner × Cmd μ ε)) :
    ∃ issued, issued.map (fun x => (x.1,x.2.command)) ++ (issueAll serialize f cs).2 = cs ∧
      Ran f (issueAll serialize f cs).1 issued ∧
      ∀ x, (issueAll serialize f cs).2.head? = some x →
        issueOne serialize (issueAll serialize f cs).1 x.1 x.2 = none := by
  induction cs generalizing f with
  | nil => exact ⟨[],rfl,.refl f,by simp [issueAll]⟩
  | cons x xs ih =>
    obtain ⟨o,c⟩ := x
    rw [issueAll]
    cases h : issueOne serialize f o c with
    | none => exact ⟨[],rfl,.refl f,fun x eq => by cases eq; exact h⟩
    | some g =>
      obtain ⟨r,rfl,one⟩ := issueOne_ran serialize f g o c h
      obtain ⟨issued,eq,all,blocked⟩ := ih g
      exact ⟨(o,r) :: issued,by simp only [List.map_cons,List.cons_append,eq],one.trans all,blocked⟩

/-- The model and the new commands that these messages of the application lead to. -/
def folded (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (model : σ) (processed : List (Owner × μ)) :
    Snapshot.Batch σ μ ε :=
  (mode.application (processed.map Prod.snd)).foldl (Snapshot.update p) ⟨model,[]⟩

private theorem capture_fold (p : Program σ μ ε ρ) (model : σ) (old : List (Cmd μ ε)) (xs : List μ) :
    (Snapshot.fold (capture p) (model,old) xs).model =
      ((xs.foldl (Snapshot.update p) ⟨model,[]⟩).model,
        (xs.foldl (Snapshot.update p) ⟨model,[]⟩).commands.reverse ++ old) := by
  have aux (b : Snapshot.Batch σ μ ε) (c : Snapshot.Batch (σ × List (Cmd μ ε)) μ ε)
      (h : c.model = (b.model,b.commands.reverse ++ old)) :
      (xs.foldl (Snapshot.update (capture p)) c).model =
        ((xs.foldl (Snapshot.update p) b).model,(xs.foldl (Snapshot.update p) b).commands.reverse ++ old) := by
    induction xs generalizing b c with
    | nil => exact h
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons]
      exact ih _ _ (by simp [Snapshot.update,capture,h])
  rw [Snapshot.fold_eq]
  exact aux _ _ rfl

-- Collecting the commands does not change what an input does to the session.
private theorem capture_input (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (w : WindowState μ lim)
    (e : HostInput μ ρ) :
    Runtime.receiveInput (capture p) {m.single w with model := (m.state.model,[])} e =
      Runtime.receiveInput p (m.single w) e := by
  cases e <;> rfl

private theorem drainInput_eq (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (tail : List (Owner × HostInput μ ρ)) (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim)
    (incoming : Host.Output μ lim) :
    let part := Host.drain incoming.state
    let work := Runtime.update mode (capture p)
      {m.single w with model := (m.state.model,incoming.writes.reverse)} {incoming with clips := []} [] e m.drive
    let batch := (mode.application part.messages).foldl (Snapshot.update p) ⟨m.state.model,[]⟩
    let next : WindowState μ lim := {work.state with model := ()}
    drainInput mode p {m with todo := tail} o e w incoming = ({m with
      state := {m.state with model := batch.model,windows := m.state.windows.insert o next,
                             serial := next.host.route.activation.issued}
      staged := (incoming.writes ++ batch.commands).reverse.map (o,·) ++ m.staged,weight := ⟨_,rfl⟩
      pastes := queuePaste o incoming.reads m.pastes
      todo := if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: tail
        else if !part.state.queue.items.isEmpty then (o,.pump) :: tail else tail
      changed := m.changed || !(mode.application part.messages).isEmpty},
      {processed := part.messages.map (o,·),events := incoming.events.map (o,·)
       errors := (incoming.errors ++ work.errors).toArray
       refused := (incoming.refused ++ work.refused).toArray}) := by
  intro part work batch next
  have model : work.state.model = (batch.model,batch.commands.reverse ++ incoming.writes.reverse) :=
    capture_fold p _ _ _
  have foldr (cs : List (Cmd μ ε)) (acc : List (Owner × Cmd μ ε)) :
      cs.foldr (fun c acc => (o,c) :: acc) acc = cs.map (o,·) ++ acc := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [ih]
  change absorb mode {m with todo := tail} o incoming work = _
  unfold absorb
  rw [model]
  have queue : (batch.commands.reverse ++ incoming.writes.reverse).foldr (fun c acc => (o,c) :: acc) m.staged =
      (incoming.writes ++ batch.commands).reverse.map (o,·) ++ m.staged := by
    rw [foldr,List.reverse_append]
  refine Prod.ext ?_ rfl
  dsimp only
  congr 1
  exact weight_heq queue _ _

private theorem drain_eq (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (tail : List (Owner × HostInput μ ρ)) (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) :
    let incoming := Runtime.receiveInput p (m.single w) e
    let part := Host.drain incoming.state
    let work := Runtime.update mode (capture p)
      {m.single w with model := (m.state.model,incoming.writes.reverse)} {incoming with clips := []} [] e m.drive
    let batch := (mode.application part.messages).foldl (Snapshot.update p) ⟨m.state.model,[]⟩
    let next : WindowState μ lim := {work.state with model := ()}
    drain mode p {m with todo := tail} o e w = ({m with
      state := {m.state with model := batch.model,windows := m.state.windows.insert o next,
                             serial := next.host.route.activation.issued}
      staged := (incoming.writes ++ batch.commands).reverse.map (o,·) ++ m.staged,weight := ⟨_,rfl⟩
      pastes := queuePaste o incoming.reads m.pastes
      todo := if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: tail
        else if !part.state.queue.items.isEmpty then (o,.pump) :: tail else tail
      changed := m.changed || !(mode.application part.messages).isEmpty},
      {processed := part.messages.map (o,·),events := incoming.events.map (o,·)
       errors := (incoming.errors ++ work.errors).toArray
       refused := (incoming.refused ++ work.refused).toArray}) := by
  unfold drain
  change drainInput mode p {m with todo := tail} o e w
    (Runtime.receiveInput (capture p) {m.single w with model := (m.state.model,[])} e) = _
  rw [capture_input]
  exact drainInput_eq ..

private structure Served (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m next : Machine σ μ ε ρ lim)
    (out : Output μ ε) : Prop where
  owner : ∃ o, (∀ x ∈ out.processed, x.1 = o) ∧ (∀ z, m.turn? = some z → z.1 = o) ∧
    next.waiting = m.waiting ++
      (m.fieldWrites p ++ (folded mode p m.state.model out.processed).commands).map (o,·)
  model : next.state.model = (folded mode p m.state.model out.processed).model
  budget : out.processed.length ≤ lim.msgsPerFrame
  same : ∃ weight, next = {m with
    state := {m.state with model := next.state.model,windows := next.state.windows,serial := next.state.serial}
    todo := next.todo,staged := next.staged,weight,changed := next.changed,pastes := next.pastes}
  pastes : next.pastes = m.asking p
  changed : next.changed = (m.changed || !(mode.application (out.processed.map Prod.snd)).isEmpty)
  only : out = {processed := out.processed,events := out.events,errors := out.errors,refused := out.refused}
  refused : out.refused.toList.Sublist out.errors.toList
  route : ∀ o, (next.state.windows[o]?).map (·.host.route) = m.judge p o
  kept : m.Kept → next.Kept

private theorem application_nil (mode : Runtime.Mode μ) : mode.application [] = [] := by
  cases mode <;> rfl

private theorem serve_spec (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Served mode p m (serve mode p m).1 (serve mode p m).2 := by
  unfold serve
  split
  · rename_i none
    exact {
      owner := ⟨⟨.main,0⟩,by simp,by simp [Machine.turn?,none],by
        simp [folded,application_nil,Machine.fieldWrites,Machine.turn?,none]⟩
      model := by simp [folded,application_nil]
      budget := Nat.zero_le _
      same := ⟨_,rfl⟩
      pastes := by simp [Machine.asking,Machine.turn?,none]
      changed := by simp [application_nil]
      only := rfl
      refused := List.nil_sublist _
      route := fun o => by simp [Machine.judge,none]
      kept := id }
  · rename_i o e tail head
    dsimp only
    split
    · rename_i w found
      have eq := drain_eq mode p m tail o e w
      dsimp only at eq
      rw [eq]
      have part := Host.drain_order (Runtime.receiveInput p (m.single w) e).state
      have tagged (xs : List μ) : (xs.map (o,·)).map Prod.snd = xs := by simp [Function.comp_def]
      constructor
      · have turn : m.turn? = some (o,e,w) := by simp [Machine.turn?,head,found]
        refine ⟨o,by simp,by rw [turn]; rintro _ ⟨⟩; rfl,?_⟩
        simp only [folded,tagged,Machine.fieldWrites,turn,Machine.waiting,List.reverse_append,List.map_reverse,
          List.reverse_reverse,List.append_assoc,List.map_append]
      · simp only [folded,tagged]
      · simpa using part.2
      · exact ⟨_,rfl⟩
      · simp only [Machine.asking,Machine.turn?,head,found,List.head?_cons,Option.bind_some,Option.map_some]
      · simp only [tagged]
      · rfl
      · exact (Runtime.receiveInput_refused p (m.single w) e).append
          ((List.sublist_append_right _ _).trans (Runtime.update_refused ..))
      · intro x
        simp only [Machine.judge,head,List.head?_cons]
        rw [Std.HashMap.getElem?_insert]
        by_cases h : o = x
        · subst h
          simp only [beq_self_eq_true,↓reduceIte,Option.map_some]
          rw [found]
          rfl
        · simp [h]
      · intro kept x v
        simp only [Std.HashMap.getElem?_insert]
        by_cases h : o = x
        · subst h
          simp only [beq_self_eq_true,↓reduceIte,Option.some.injEq]
          intro eq more
          subst eq
          have more : (Host.drain (Runtime.receiveInput p (m.single w) e).state).state.queue.items ≠ #[] := more
          split
          · exact ⟨_,List.mem_cons_self⟩
          · have : (!(Host.drain (Runtime.receiveInput p (m.single w) e).state).state.queue.items.isEmpty) = true := by
              simpa [Array.isEmpty_iff] using more
            rw [ite_eq_left this]
            exact ⟨_,List.mem_cons_self⟩
        · simp only [beq_iff_eq,h,↓reduceIte]
          intro there more
          obtain ⟨e',mem⟩ := kept x v there more
          rw [head] at mem
          have mem : (x,e') ∈ tail := by
            rcases List.mem_cons.mp mem with eq | mem
            · exact absurd (congrArg Prod.fst eq).symm h
            · exact mem
          refine ⟨e',?_⟩
          split
          · exact List.mem_cons_of_mem _ mem
          · split
            · exact List.mem_cons_of_mem _ mem
            · exact mem
    · rename_i missing
      exact {
        owner := ⟨o,by simp,by simp [Machine.turn?,head,missing],by
          simp [folded,application_nil,Machine.waiting,Machine.fieldWrites,Machine.turn?,head,missing]⟩
        model := by simp [folded,application_nil]
        budget := Nat.zero_le _
        same := ⟨_,rfl⟩
        pastes := by simp [Machine.asking,Machine.turn?,head,missing]
        changed := by simp [application_nil]
        only := rfl
        refused := List.nil_sublist _
        route := fun x => by
          simp only [Machine.judge,head,List.head?_cons]
          by_cases h : o = x
          · subst h; simp only [missing,Option.map_none]
          · simp [h]
        kept := fun kept x v there more => by
          obtain ⟨e',mem⟩ := kept x v there more
          rw [head] at mem
          rcases List.mem_cons.mp mem with eq | mem
          · have := congrArg Prod.fst eq
            simp only at this
            subst this
            simp only at there missing
            rw [missing] at there
            contradiction
          · exact ⟨e',mem⟩ }

/-- Restricted and ordinary budgets coincide on every unaffected input. -/
theorem Restricted.stage_eq (cfg : Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (ordinary : ∀ o e w, m.turn? = some (o,e,w) → deniedCut? cfg (m.single w) e = none) :
    stage cfg mode p m = serve mode p m := by
  unfold stage serve
  cases head : m.todo with
  | nil => rfl
  | cons entry tail =>
    obtain ⟨o,e⟩ := entry
    dsimp only
    cases found : m.state.windows[o]? with
    | none => rfl
    | some w =>
      have turn : m.turn? = some (o,e,w) := by simp [Machine.turn?,head,found]
      simp only [cutInput,ordinary _ _ _ turn,drain]
      rw [capture_input]
      rfl

/-- A grant for clipboard writes preserves ordinary staging for all inputs. -/
theorem Restricted.stage_granted (cfg : Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (allowed : Capability.clipboardWrite ∈ cfg.policy.grants) :
    stage cfg mode p m = serve mode p m :=
  stage_eq cfg mode p m fun _ _ _ _ => by simp [deniedCut?,allowed]

private theorem Restricted.stage_queue (cfg : Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let a := stage cfg mode p m
    a.2.records = #[] ∧ a.1.clipboard = m.clipboard ∧ a.1.pastes = m.asking p ∧
    (∃ o, (∀ x ∈ a.2.processed, x.1 = o) ∧ (∀ z, m.turn? = some z → z.1 = o) ∧
      a.1.waiting = m.waiting ++
        (m.fieldWrites p ++ (folded mode p m.state.model a.2.processed).commands).map (o,·)) := by
  by_cases ordinary : ∀ o e w, m.turn? = some (o,e,w) → deniedCut? cfg (m.single w) e = none
  · rw [stage_eq cfg mode p m ordinary]
    have h := serve_spec mode p m
    exact ⟨by rw [h.only],by rw [h.same.choose_spec],h.pastes,h.owner⟩
  unfold stage
  split
  · rename_i empty
    exact absurd (fun _ _ _ h => by simp [Machine.turn?,empty] at h) ordinary
  rename_i o e tail head
  split
  · rename_i w found
    have turn : m.turn? = some (o,e,w) := by simp [Machine.turn?,head,found]
    have clips := (cutInput_spec cfg p (m.single w) e).2.2
    have tagged (xs : List μ) : (xs.map (o,·)).map Prod.snd = xs := by simp [Function.comp_def]
    rw [drainInput_eq]
    refine ⟨rfl,rfl,?_,o,by simp,by rw [turn]; rintro _ ⟨⟩; rfl,?_⟩
    · simp only [Machine.asking,turn,Host.Output.reads,clips]
    · simp only [folded,tagged,Machine.fieldWrites,turn,Machine.waiting,List.reverse_append,List.map_reverse,
        List.reverse_reverse,List.append_assoc,List.map_append,Host.Output.writes,clips]
  · rename_i missing
    exact absurd (fun _ _ _ h => by simp [Machine.turn?,head,missing] at h) ordinary

/-- What the first part of a budget leaves to the commands. The model is the update function applied to the
messages of the input. Behind the commands that waited are those that the keys of a text field asked for, then those of the
program. No window is declared, no command is answered, and the slot is as before. A read that the host does not grant is
refused at once. -/
structure History.Took (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (part : Machine σ μ ε ρ lim × Output μ ε) : Prop where
  model : part.1.state.model = (folded mode p m.state.model part.2.processed).model
  waiting : ∃ new, part.1.waiting = m.waiting ++ new ∧
    new.map Prod.snd = m.fieldWrites p ++ (folded mode p m.state.model part.2.processed).commands ∧
    ∀ x ∈ new, ∀ z, m.turn? = some z → x.1 = z.1
  declared : part.1.state.declared = m.state.declared
  cfg : part.1.state.cfg = m.state.cfg
  slot : part.1.clipboard = m.clipboard
  refused : ∀ x ∈ part.2.records.toList, ∃ cap, (cap = .fieldPaste ∨ cap = .clipboardRead) ∧
    x.2 = Restricted.denial (Restricted.reason cap)

private theorem idle_took (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (none_ : m.turn? = none) (todo : List (Owner × HostInput μ ρ)) (errors : Array Error) :
    History.Took mode p m ({m with todo},{errors}) := by
  have quiet : folded mode p m.state.model ([] : List (Owner × μ)) = ⟨m.state.model,[]⟩ := by
    cases mode <;> rfl
  exact ⟨by rw [quiet],⟨[],(List.append_nil _).symm,by rw [quiet]; simp [Machine.fieldWrites,none_],by simp⟩,
    rfl,rfl,rfl,by simp⟩

private theorem drained_took (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (tail : List (Owner × HostInput μ ρ)) (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim)
    (turn : m.turn? = some (o,e,w)) (incoming : Host.Output μ lim)
    (writes : (incoming.writes : List (Cmd μ ε)) = (Runtime.receiveInput p (m.single w) e).writes) :
    History.Took mode p m (drainInput mode p {m with todo := tail} o e w incoming) := by
  have tagged (xs : List μ) : (xs.map (o,·)).map Prod.snd = xs := by simp [Function.comp_def]
  rw [drainInput_eq]
  refine ⟨?_,⟨(incoming.writes ++ ((mode.application (Host.drain incoming.state).messages).foldl (Snapshot.update p)
    ⟨m.state.model,[]⟩).commands).map (o,·),?_,?_,?_⟩,rfl,rfl,rfl,by simp⟩
  · simp only [folded,tagged]
  · simp only [Machine.waiting,List.reverse_append,List.map_reverse,List.reverse_reverse,List.append_assoc,
      List.map_append]
  · simp only [tagged,Machine.fieldWrites,turn,writes,folded,List.map_map,Function.comp_def,List.map_id_fun',id_eq]
  · intro x mem z eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rw [turn] at eq
    cases eq
    rfl

/-- The class-only first part is such a part. -/
theorem Restricted.stage_took (cfg : Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) : History.Took mode p m (Restricted.stage cfg mode p m) := by
  unfold Restricted.stage
  split
  · rename_i none_
    exact idle_took mode p m (by simp [Machine.turn?,none_]) m.todo #[]
  · rename_i o e tail full
    split
    · rename_i w found
      refine drained_took mode p m tail o e w (by simp [Machine.turn?,full,found]) _ ?_
      simp only [Host.Output.writes,(Restricted.cutInput_spec cfg p (m.single w) e).2.2]
    · rename_i missing
      exact idle_took mode p m (by simp [Machine.turn?,full,missing]) tail _

/-- Staging handles delayed, immediate and callback messages alike. No receipt
is issued here. A busy turn returns before dispatch, carrying the full queue. -/
theorem Restricted.stage_order (cfg : Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (s : Restricted.Session cfg σ μ ε ρ lim) :
    let m := s.machine
    let a := Restricted.stage cfg mode p m
    a.2.records = #[] ∧ a.1.clipboard = m.clipboard ∧ a.1.pastes = m.asking p ∧
    (∃ o, (∀ x ∈ a.2.processed, x.1 = o) ∧ (∀ z, m.turn? = some z → z.1 = o) ∧
      a.1.waiting = m.waiting ++
        (m.fieldWrites p ++ (folded mode p m.state.model a.2.processed).commands).map (o,·)) ∧
    (a.1.busy = true →
      (Restricted.resume p s mode).1.machine = a.1 ∧ (Restricted.resume p s mode).2.records = #[]) := by
  obtain ⟨empty,same,pastes,owner⟩ := stage_queue cfg mode p s.machine
  refine ⟨empty,same,pastes,owner,?_⟩
  intro busy
  simp only [Restricted.resume,Restricted.release,advanceWith,busy,↓reduceIte,finish,Restricted.checkedAsk]
  cases cfg.policy.check .fieldPaste <;> simp [ask,busy,empty]

-- The subscriptions of a window change only when it is drawn or closed.
private theorem serve_subs (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    (serve mode p m).1.state.subscriptions = m.state.subscriptions ∧
    ∀ o : Owner, ((serve mode p m).1.state.windows[o]?).map (·.subscriptions) =
      (m.state.windows[o]?).map (·.subscriptions) := by
  unfold serve
  split
  · exact ⟨rfl,fun _ => rfl⟩
  · rename_i o e tail head
    dsimp only
    split
    · rename_i w found
      rw [drain_eq mode p m tail o e w]
      refine ⟨rfl,fun x => ?_⟩
      dsimp only
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i eq
        cases eq_of_beq eq
        rw [found]
        simp only [Option.map_some,Runtime.update_subs,Machine.single]
      · rfl
    · exact ⟨rfl,fun _ => rfl⟩

/-- Between two publications every window keeps what it has installed. -/
private theorem Machine.Heard.same {p : Program σ μ ε ρ} {m next : Machine σ μ ε ρ lim} (h : m.Heard p)
    (all : next.state.subscriptions = m.state.subscriptions)
    (each : ∀ o : Owner, (next.state.windows[o]?).map (·.subscriptions) =
      (m.state.windows[o]?).map (·.subscriptions)) : next.Heard p := by
  refine ⟨all ▸ h.1,fun o w there => ?_⟩
  have := each o
  rw [there] at this
  obtain ⟨v,here,eq⟩ := Option.map_eq_some_iff.mp this.symm
  exact (show v.subscriptions = w.subscriptions from eq) ▸ h.2 o v here

/-! ### Publication -/

/-- The frame of a window comes from one publication of its own part of the declaration, and the
window now has the state of exactly that publication. -/
def Shown (mode : Runtime.Mode μ) (next : State σ μ lim) (frame : Frame) : Prop :=
  ∃ spec ∈ next.declared.windows, spec.key = frame.owner.key ∧
    ∃ (w : WindowState μ lim) (subs : List (Sub μ)),
      let post := Runtime.publishWindow mode w spec subs
      post.published = true ∧ next.windows[frame.owner]? = some post.state ∧
      frame = ⟨frame.owner,post.state.title,spec.options,post.ops,post.state.host.route.focus⟩

-- What a publication may change in the output.
private structure Noted (a b : Output μ ε) : Prop where
  rest : b = {a with removed := b.removed,added := b.added,cancelTasks := b.cancelTasks
                     frames := b.frames,errors := b.errors}
  errors : a.errors.toList.Sublist b.errors.toList

private theorem Noted.trans {a b c : Output μ ε} (h : Noted a b) (k : Noted b c) : Noted a c :=
  ⟨by rw [k.rest,h.rest],h.errors.trans k.errors⟩

private theorem notice_noted (a : Output μ ε) (o : Owner) (post : Runtime.Publication Unit μ lim) :
    Noted a (notice a o post) := ⟨rfl,by simp [notice]⟩

private def Posting.Kept (a : Posting μ ε ρ lim) : Prop :=
  ∀ (o : Owner) w, a.windows[o]? = some w → w.host.queue.items ≠ #[] → ∃ e, (o,e) ∈ a.todo

private theorem again_queue (o : Owner) (post : Runtime.Publication Unit μ lim)
    (more : post.state.host.queue.items ≠ #[]) : ∃ e, again (ρ := ρ) o post = some (o,e) := by
  unfold again
  split
  · exact ⟨_,rfl⟩
  · have : (!post.state.host.queue.items.isEmpty) = true := by simpa [Array.isEmpty_iff] using more
    rw [ite_eq_left this]
    exact ⟨_,rfl⟩

private theorem Posting.insert_kept (a : Posting μ ε ρ lim) (o : Owner)
    (post : Runtime.Publication Unit μ lim) (h : a.Kept) :
    ({a.add o post with windows := (a.add o post).windows.insert o post.state} : Posting μ ε ρ lim).Kept := by
  intro x w
  simp only [Posting.add,Std.HashMap.getElem?_insert]
  by_cases eq : o = x
  · subst eq
    simp only [beq_self_eq_true,↓reduceIte,Option.some.injEq]
    intro there more
    subst there
    obtain ⟨e,again⟩ := again_queue (ρ := ρ) o post more
    exact ⟨e,by simp [again]⟩
  · simp only [beq_iff_eq,eq,↓reduceIte]
    intro there more
    obtain ⟨e,mem⟩ := h x w there more
    exact ⟨e,List.mem_append_right _ mem⟩

private theorem Posting.add_kept (a : Posting μ ε ρ lim) (o : Owner)
    (post : Runtime.Publication Unit μ lim) (h : a.Kept) : (a.add o post).Kept := by
  intro x w there more
  obtain ⟨e,mem⟩ := h x w there more
  exact ⟨e,List.mem_append_right _ mem⟩

private theorem Posting.remove_spec (old : Std.HashMap Owner (WindowState μ lim))
    (a : Posting μ ε ρ lim) (o : Owner) (h : a.Kept) :
    (a.remove old o).Kept ∧ Noted a.out (a.remove old o).out ∧ (a.remove old o).out.frames = a.out.frames := by
  unfold Posting.remove
  split
  · exact ⟨h,⟨rfl,List.Sublist.refl _⟩,rfl⟩
  · dsimp only
    split
    · exact ⟨a.insert_kept o _ h,notice_noted ..,rfl⟩
    · exact ⟨a.add_kept o _ h,notice_noted ..,rfl⟩

private theorem Posting.show_eq (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (a : Posting μ ε ρ lim) (x : Slot μ × WindowState μ lim) :
    let post := repaint mode failed changed native x.1.window x.2
    (a.show mode failed changed native x).windows = a.windows.insert x.1.owner post.state ∧
    (a.show mode failed changed native x).todo = (again x.1.owner post).toList ++ a.todo ∧
    Noted a.out (a.show mode failed changed native x).out ∧
    (a.show mode failed changed native x).out.frames = if post.published then
      a.out.frames.push ⟨x.1.owner,post.state.title,x.1.window.options,post.ops,post.state.host.route.focus⟩
      else a.out.frames := by
  dsimp only [Posting.show]
  split
  · exact ⟨rfl,rfl,(notice_noted a.out _ _).trans ⟨rfl,List.Sublist.refl _⟩,rfl⟩
  · exact ⟨rfl,rfl,notice_noted a.out _ _,rfl⟩

private theorem Posting.show_kept (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (a : Posting μ ε ρ lim) (x : Slot μ × WindowState μ lim) (h : a.Kept) :
    (a.show mode failed changed native x).Kept := by
  obtain ⟨windows,todo,_⟩ := a.show_eq mode failed changed native x
  have := a.insert_kept x.1.owner (repaint mode failed changed native x.1.window x.2) h
  unfold Posting.Kept at *
  rw [windows,todo]
  exact this

private theorem remove_all (old : Std.HashMap Owner (WindowState μ lim)) (os : List Owner)
    (a : Posting μ ε ρ lim) (h : a.Kept) :
    (os.foldl (Posting.remove old) a).Kept ∧ Noted a.out (os.foldl (Posting.remove old) a).out ∧
    (os.foldl (Posting.remove old) a).out.frames = a.out.frames := by
  induction os generalizing a with
  | nil => exact ⟨h,⟨rfl,List.Sublist.refl _⟩,rfl⟩
  | cons o os ih =>
    obtain ⟨k,n,f⟩ := a.remove_spec old o h
    obtain ⟨k',n',f'⟩ := ih _ k
    exact ⟨k',n.trans n',f'.trans f⟩

private theorem Posting.remove_hears (p : Program σ μ ε ρ) (old : Std.HashMap Owner (WindowState μ lim))
    (os : List Owner) (a : Posting μ ε ρ lim)
    (h : ∀ (o : Owner) w, a.windows[o]? = some w → Hears p o.key w.subscriptions) :
    ∀ (o : Owner) w, (os.foldl (Posting.remove old) a).windows[o]? = some w → Hears p o.key w.subscriptions := by
  induction os generalizing a with
  | nil => exact h
  | cons x xs ih =>
    refine ih _ ?_
    intro o w
    unfold Posting.remove
    split
    · exact h o w
    · dsimp only
      split
      · dsimp only [Posting.add]
        rw [Std.HashMap.getElem?_insert]
        split
        · intro eq; cases eq; exact .inl rfl
        · exact h o w
      · exact h o w

private theorem repaint_subs (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (spec : WindowSpec μ) (w : WindowState μ lim) :
    let post := repaint mode failed changed native spec w
    if post.published then post.state.subscriptions = Sub.resolve (· == .main) (native spec.key)
    else post.state.subscriptions = w.subscriptions ∨ post.state.subscriptions = [] := by
  dsimp only [repaint]
  split
  · exact .inl rfl
  · split
    · exact Runtime.publishWindow_subs mode (History.offeredWindow changed w) spec (native spec.key)
    · exact .inl rfl

private theorem Posting.show_hears (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (failed changed : Bool)
    (subs : List (Sub μ)) (source : ∀ key, Hears p key (windowSubs key subs))
    (slots : List (Slot μ × WindowState μ lim)) (a : Posting μ ε ρ lim)
    (own : ∀ x ∈ slots, x.1.window.key = x.1.owner.key)
    (mine : ∀ x ∈ slots, Hears p x.1.owner.key x.2.subscriptions)
    (h : ∀ (o : Owner) w, a.windows[o]? = some w → Hears p o.key w.subscriptions) :
    ∀ (o : Owner) w, (slots.foldl (Posting.show mode failed changed (windowSubs · subs)) a).windows[o]? = some w →
      Hears p o.key w.subscriptions := by
  induction slots generalizing a with
  | nil => exact h
  | cons x xs ih =>
    refine ih _ (fun y mem => own y (List.mem_cons_of_mem _ mem))
      (fun y mem => mine y (List.mem_cons_of_mem _ mem)) ?_
    intro o w
    rw [(a.show_eq mode failed changed _ x).1,Std.HashMap.getElem?_insert]
    split
    · rename_i eq
      cases eq_of_beq eq
      intro eq
      cases eq
      have := repaint_subs mode failed changed (windowSubs · subs) x.1.window x.2
      dsimp only at this
      split at this
      · rw [this,Sub.resolve_plain _ (windowSubs_wrapped _ _),own x List.mem_cons_self]
        exact source _
      · rcases this with same | none
        · rw [same]; exact mine x List.mem_cons_self
        · exact .inl none
    · exact h o w

-- A frame with the slot, the state before the publication and the publication it comes from.
private def Drawn (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (windows : Std.HashMap Owner (WindowState μ lim)) (slots : List (Slot μ × WindowState μ lim))
    (frame : Frame) : Prop :=
  ∃ x ∈ slots, frame.owner = x.1.owner ∧
    let post := repaint mode failed changed native x.1.window x.2
    post.published = true ∧ windows[frame.owner]? = some post.state ∧
    frame = ⟨frame.owner,post.state.title,x.1.window.options,post.ops,post.state.host.route.focus⟩

private theorem show_all (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (slots seen : List (Slot μ × WindowState μ lim)) (a : Posting μ ε ρ lim) (h : a.Kept)
    (distinct : ((seen ++ slots).map (·.1.owner)).Nodup)
    (drawn : ∀ f ∈ a.out.frames, Drawn mode failed changed native a.windows seen f) :
    let b := slots.foldl (Posting.show mode failed changed native) a
    b.Kept ∧ Noted a.out b.out ∧ ∀ f ∈ b.out.frames, Drawn mode failed changed native b.windows (seen ++ slots) f := by
  induction slots generalizing a seen with
  | nil => exact ⟨h,⟨rfl,List.Sublist.refl _⟩,by simpa using drawn⟩
  | cons x xs ih =>
    obtain ⟨windows,_,noted,frames⟩ := a.show_eq mode failed changed native x
    have split : seen ++ x :: xs = (seen ++ [x]) ++ xs := by simp
    have one := ih (seen ++ [x]) (a.show mode failed changed native x)
      (a.show_kept mode failed changed native x h) (split ▸ distinct) ?_
    · dsimp only at one ⊢
      rw [List.foldl_cons,split]
      exact ⟨one.1,noted.trans one.2.1,one.2.2⟩
    · have old : ∀ f ∈ a.out.frames, Drawn mode failed changed native
          (a.show mode failed changed native x).windows (seen ++ [x]) f := by
        intro f mem
        obtain ⟨y,hy,own,pub,there,eq⟩ := drawn f mem
        refine ⟨y,List.mem_append_left _ hy,own,pub,?_,eq⟩
        have ne : x.1.owner ≠ f.owner := by
          rw [List.map_append,List.nodup_append] at distinct
          intro same
          exact distinct.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem List.mem_cons_self) (own ▸ same.symm)
        rw [windows,Std.HashMap.getElem?_insert]
        simp only [beq_iff_eq,ne,↓reduceIte]
        exact there
      intro f mem
      rw [frames] at mem
      split at mem
      · rename_i pub
        rcases Array.mem_push.mp mem with mem | rfl
        · exact old f mem
        · refine ⟨x,by simp,rfl,pub,?_,rfl⟩
          rw [windows,Std.HashMap.getElem?_insert]
          simp
      · exact old f mem

private theorem reconcile_slots (s : WindowRoster.State) (ws : WindowSet μ) (c : Changes) :
    ((WindowRoster.reconcile s ws c).slots.map Slot.owner).Nodup ∧
    ∀ slot ∈ (WindowRoster.reconcile s ws c).slots, slot.window ∈ ws.windows ∧ slot.window.key = slot.owner.key := by
  have key (r : WindowRoster.State) (k : WindowKey) (o : Owner) (h : r.owner? k = some o) : o.key = k := by
    unfold State.owner? at h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  constructor
  · have uniq := ws.unique
    simp only [WindowRoster.reconcile]
    generalize WindowRoster.advance s ws c = r
    rw [List.Nodup,List.pairwise_map,List.pairwise_filterMap]
    rw [List.Nodup,List.pairwise_map] at uniq
    refine uniq.imp ?_
    intro a b ne x hx y hy eq
    obtain ⟨oa,ha,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨ob,hb,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ne ((key r _ _ ha).symm.trans ((congrArg Owner.key eq).trans (key r _ _ hb)))
  · intro slot mem
    obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨hw,(key _ _ _ ho).symm⟩

private theorem reconcile_closed (s : WindowRoster.State) (ws : WindowSet μ) (c : Changes)
    (h : (WindowRoster.reconcile s ws c).state.owners.head? = none) (o : Owner) :
    (WindowRoster.reconcile s ws c).state.live o = false := by
  change (WindowRoster.advance s ws c).owners.head? = none at h
  change (WindowRoster.advance s ws c).live o = false
  have none := List.head?_eq_none_iff.mp h
  by_cases there : o.key ∈ (WindowRoster.advance s ws c).order
  · have : (⟨o.key,((s.owner? o.key).map Owner.birth).getD (s.generation+1)⟩ : Owner) ∈
        (WindowRoster.advance s ws c).owners :=
      List.mem_filterMap.mpr ⟨o.key,there,by rw [WindowRoster.advance_owner,ite_eq_left there]⟩
    rw [none] at this
    exact (List.not_mem_nil this).elim
  · simp [State.live,WindowRoster.advance_owner,there]

private theorem arrange_slots (s : State σ μ lim) (delta : Delta μ)
    (slots : Array (Slot μ × WindowState μ lim)) (h : arrange s delta = .ok slots) :
    slots.toList.map Prod.fst = delta.slots := by
  have aux {α β γ : Type} (f : α × β → Result (α × γ)) (keep : ∀ x y, f x = .ok y → y.1 = x.1)
      (xs : List (α × β)) (ys : List (α × γ)) (h : xs.mapM f = .ok ys) : ys.map Prod.fst = xs.map Prod.fst := by
    induction xs generalizing ys with
    | nil => cases h; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at h
      simp only [bind,Except.bind,pure,Except.pure] at h
      split at h <;> try contradiction
      rename_i y hy
      split at h <;> try contradiction
      rename_i zs hz
      cases h
      rw [List.map_cons,List.map_cons,keep _ _ hy,ih _ hz]
  unfold arrange at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i live eq
  cases h
  rw [List.toList_toArray,aux _ ?_ _ _ eq]
  · simp [Delta.attach,Function.comp_def]
  · intro x y ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl)

private theorem opening_host {cfg next : Runtime.Config μ lim} {w : WindowSpec μ}
    (ok : opening cfg w = .ok next) : next.host = cfg.host := by
  simp only [opening,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  · cases ok; rfl

private theorem arrange_all (s : State σ μ lim) (delta : Delta μ)
    (slots : Array (Slot μ × WindowState μ lim)) (h : arrange s delta = .ok slots)
    (P : Owner → WindowState μ lim → Prop) (new : ∀ (o : Owner) cfg, cfg.host = s.cfg.host →
      s.windows[o]? = none → P o (aged s.outdated (fresh cfg s.global.clock.now s.appearance)))
    (old : ∀ (o : Owner) w, s.windows[o]? = some w → P o w) : ∀ x ∈ slots.toList, P x.1.owner x.2 := by
  have aux {α β : Type} (f : α → Result β) (Q : β → Prop) (xs : List α) (ys : List β)
      (each : ∀ x ∈ xs, ∀ y, f x = .ok y → Q y) (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, Q y := by
    induction xs generalizing ys with
    | nil => cases h; simp
    | cons x xs ih =>
      rw [List.mapM_cons] at h
      simp only [bind,Except.bind,pure,Except.pure] at h
      split at h <;> try contradiction
      rename_i y hy
      split at h <;> try contradiction
      rename_i zs hz
      cases h
      exact List.forall_mem_cons.mpr ⟨each _ List.mem_cons_self _ hy,
        ih _ (fun x mem => each x (List.mem_cons_of_mem _ mem)) hz⟩
  unfold arrange at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i live eq
  cases h
  rw [List.toList_toArray]
  refine aux _ (fun x : Slot μ × WindowState μ lim => P x.1.owner x.2) _ _ ?_ eq
  intro x mem y ok
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp mem
  dsimp only at ok
  cases there : s.windows[slot.owner]? with
  | some w =>
    rw [there] at ok
    cases ok
    exact old _ _ there
  | none =>
    rw [there] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i opened
    cases ok
    exact new _ _ (opening_host opened) there

private theorem candidate_ok (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (ws : WindowSet μ)
    (d : Delta μ) (slots : Array (Slot μ × WindowState μ lim)) (h : candidate p m = .ok (ws,d,slots)) :
    (if m.changed && !m.state.stopping then
      p.windows m.state.model lim m.state.cfg.context.scale = .ok ws else ws = m.state.declared) ∧
    d = nextDelta m.state ws m.reopen ∧ arrange m.state d = .ok slots := by
  simp only [candidate,bind,Except.bind,pure,Except.pure] at h
  split at h
  · rename_i yes
    rw [ite_eq_left yes]
    split at h <;> try contradiction
    rename_i declared
    split at h <;> try contradiction
    rename_i arranged
    cases h
    exact ⟨declared,rfl,arranged⟩
  · rename_i no
    rw [ite_eq_right no]
    split at h <;> try contradiction
    rename_i arranged
    cases h
    exact ⟨rfl,rfl,arranged⟩

private theorem delta_slots (s : State σ μ lim) (ws : WindowSet μ) (reopen : List WindowKey)
    (same : s.stopping = true → ws = s.declared) :
    ((nextDelta s ws reopen).slots.map Slot.owner).Nodup ∧
    (∀ slot ∈ (nextDelta s ws reopen).slots, slot.window ∈ ws.windows ∧ slot.window.key = slot.owner.key) ∧
    ((nextDelta s ws reopen).state.owners.head? = none → ∀ o, (nextDelta s ws reopen).state.live o = false) := by
  have eq : (if s.stopping then s.declared else ws) = ws := by
    split
    · rename_i stop; exact (same stop).symm
    · rfl
  unfold nextDelta
  dsimp only
  rw [eq]
  exact ⟨(reconcile_slots _ _ _).1,(reconcile_slots _ _ _).2,reconcile_closed _ _ _⟩

private theorem decide_spec (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let r := decide p m
    (r.2.2.1.toList.map (·.1.owner)).Nodup ∧
    (∀ x ∈ r.2.2.1.toList, x.1.window ∈ r.1.windows ∧ x.1.window.key = x.1.owner.key) ∧
    (r.2.1.state.owners.head? = none → ∀ o, r.2.1.state.live o = false) ∧
    (if m.changed && !m.state.stopping && r.2.2.2.isNone then
      p.windows m.state.model lim m.state.cfg.context.scale = .ok r.1 else r.1 = m.state.declared) := by
  unfold decide
  cases h : candidate p m with
  | ok z =>
    obtain ⟨ws,d,slots⟩ := z
    obtain ⟨declared,rfl,arranged⟩ := candidate_ok p m ws d slots h
    have same := arrange_slots _ _ _ arranged
    have info := delta_slots m.state ws m.reopen (by
      intro stop
      simpa [stop] using declared)
    refine ⟨?_,?_,info.2.2,by simpa using declared⟩
    · have : slots.toList.map (·.1.owner) = (slots.toList.map Prod.fst).map Slot.owner := by simp
      dsimp only
      rw [this,same]
      exact info.1
    · intro x hx
      exact info.2.1 x.1 (same ▸ List.mem_map_of_mem hx)
  | error err =>
    have info := delta_slots m.state m.state.declared [] fun _ => rfl
    have sub (d : Delta μ) : List.Sublist (((d.attach m.state.windows).filterMap
        fun (x : Slot μ × Option (WindowState μ lim)) => Option.map (x.1,·) x.2).map Prod.fst) d.slots := by
      unfold Delta.attach
      induction d.slots with
      | nil => exact .slnil
      | cons x xs ih =>
        rw [List.map_cons,List.filterMap_cons]
        cases m.state.windows[x.owner]? with
        | none => exact ih.cons _
        | some w => exact ih.cons_cons _
    refine ⟨?_,?_,info.2.2,by simp⟩
    · have := ((sub (nextDelta m.state m.state.declared [])).map Slot.owner).nodup info.1
      simpa [Function.comp_def] using this
    · intro x hx
      exact info.2.1 x.1 ((sub _).subset (List.mem_map_of_mem (by simpa using hx)))

private theorem decide_all (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (P : Owner → WindowState μ lim → Prop) (new : ∀ (o : Owner) cfg, cfg.host = m.state.cfg.host →
      m.state.windows[o]? = none → P o (aged m.state.outdated (fresh cfg m.state.global.clock.now m.state.appearance)))
    (old : ∀ (o : Owner) w, m.state.windows[o]? = some w → P o w) :
    ∀ x ∈ (decide p m).2.2.1.toList, P x.1.owner x.2 := by
  unfold decide
  cases h : candidate p m with
  | ok z =>
    obtain ⟨ws,d,slots⟩ := z
    exact arrange_all _ _ _ (candidate_ok p m ws d slots h).2.2 P new old
  | error err =>
    intro x mem
    dsimp only at mem
    obtain ⟨y,hy,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨slot,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨w,there,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact old _ _ there

private theorem decide_slots (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (failed : (decide p m).2.2.2 = none)
    (x : Slot μ × WindowState μ lim) (mem : x ∈ (decide p m).2.2.1.toList) :
    (decide p m).2.1.slots.isEmpty = false := by
  unfold decide at *
  cases h : candidate p m with
  | error err => rw [h] at failed; contradiction
  | ok z =>
    obtain ⟨ws,d,slots⟩ := z
    rw [h] at mem
    have same := arrange_slots _ _ _ (candidate_ok p m ws d slots h).2.2
    dsimp only at mem ⊢
    rw [← same]
    simpa using List.ne_nil_of_mem mem

private theorem flush_spec (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    ∃ (issued : List (Owner × Commands.Receipt μ ε)) (f : Flow σ μ ε lim),
      Ran ⟨m.state,m.clipboard,out⟩ f issued ∧
      issued.map (fun x => (x.1,x.2.command)) ++ (flush m out).1.waiting = m.waiting ∧
      flush m out = ({m with state := f.state,clipboard := f.clipboard
                             pending := (flush m out).1.pending,staged := [],weight := ⟨_,rfl⟩},f.out) := by
  obtain ⟨issued,all,ran,_⟩ := issueAll_ran m.serializeClipboard ⟨m.state,m.clipboard,out⟩ m.waiting
  refine ⟨issued,_,ran,?_,?_⟩
  · rw [flush_eq]; simpa [Machine.waiting] using all
  · rw [flush_eq]

-- The part of a turn after the messages, for a machine without unfinished messages.
private structure Finished (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m next : Machine σ μ ε ρ lim)
    (a out : Output μ ε) : Prop where
  issued : ∃ issued rs : List (Owner × Commands.Receipt μ ε),
    issued.map (fun x => (x.1,x.2.command)) ++ next.waiting = m.waiting ∧
    out.records.toList = a.records.toList ++ rs ∧ Delivered m.clipboard issued rs next.clipboard ∧
    ∀ x ∈ issued, Authentic (fun o => (m.state.windows[o]?).map (·.host.route)) x
  pastes : next.pastes = m.pastes
  model : next.state.model = m.state.model
  cfg : next.state.cfg = m.state.cfg
  stop : next.state.stopping = false → m.state.stopping = false
  processed : out.processed = a.processed ∧ out.events = a.events
  refused : a.refused.toList.Sublist a.errors.toList → out.refused.toList.Sublist out.errors.toList
  kept : next.Kept
  frames : ∀ f ∈ out.frames, Shown mode next.state f
  heard : m.Heard p → next.Heard p
  hears : ∀ f ∈ out.frames, ∃ w, next.state.windows[f.owner]? = some w ∧
    w.subscriptions = windowSubs f.owner.key next.state.subscriptions
  latest : out.frames ≠ #[] → (m.changed && !m.state.stopping) = true →
    next.state.subscriptions = Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
  source : next.state.declared = m.state.declared ∨
    p.windows m.state.model lim m.state.cfg.context.scale = .ok next.state.declared
  declared : out.frames ≠ #[] →
    if m.changed && !m.state.stopping then
      p.windows m.state.model lim m.state.cfg.context.scale = .ok next.state.declared
    else next.state.declared = m.state.declared

private theorem repaint_shown {mode : Runtime.Mode μ} {failed changed : Bool} {native : WindowKey → List (Sub μ)}
    {spec : WindowSpec μ} {w : WindowState μ lim}
    (h : (repaint mode failed changed native spec w).published = true) :
    failed = false ∧ ∃ v, repaint mode failed changed native spec w = Runtime.publishWindow mode v spec (native spec.key) := by
  unfold repaint at *
  split at h
  · contradiction
  · rename_i fine
    split at h
    · rename_i draw
      rw [ite_eq_right fine,ite_eq_left draw]
      exact ⟨by simpa using fine,_,rfl⟩
    · contradiction

private theorem publish_spec (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (a : Output μ ε) (fresh : a.frames = #[]) :
    Finished mode p m (publish mode p m a).1 a (publish mode p m a).2 := by
  obtain ⟨distinct,specs,dead,declared⟩ := decide_spec p m
  have mine := fun h : m.Heard p => decide_all p m (fun o w => Hears p o.key w.subscriptions)
    (fun _ _ _ _ => .inl rfl) h.2
  have filled := decide_slots p m
  unfold publish publishWith
  generalize decide p m = r at *
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only at distinct specs dead declared mine filled ⊢
  generalize hs : (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
    if (m.changed && failed.isNone || !m.added.isEmpty) = true then
      Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
    else m.state.subscriptions) = subs
  generalize hb : (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) ||
    !m.added.isEmpty) = true then register m.state subs else (m.state,[])) = base
  have base_model : base.1.model = m.state.model ∧ base.1.cfg = m.state.cfg := by
    rw [← hb]; split <;> exact ⟨rfl,rfl⟩
  have base_subs : base.1.subscriptions = subs := by
    rw [← hb]
    split
    · rfl
    · rename_i still
      simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at still
      rw [← hs]
      simp [still.1.1,still.1.2,still.2]
  have kept_subs : m.Heard p → subs = [] ∨
      ∃ model, subs = Sub.resolve (fun _ => false) (p.subscriptions model) := by
    intro h
    rw [← hs]
    split
    · exact .inl rfl
    split
    · exact .inr ⟨_,rfl⟩
    · exact h.1
  obtain ⟨base,errs⟩ := base
  dsimp only at base_model base_subs ⊢
  generalize ho : ({a with
    removed := if m.added.isEmpty then delta.removed else []
    added := m.added.filter delta.state.live ++ delta.added
    errors := a.errors ++ (failed.toList ++ errs).toArray} : Output μ ε) = out
  have source : ws = m.state.declared ∨
      p.windows m.state.model lim m.state.cfg.context.scale = .ok ws := by
    split at declared
    · exact .inr declared
    · exact .inl declared
  have noted : Noted a out := by rw [← ho]; exact ⟨rfl,by simp⟩
  have none : out.frames = #[] := by rw [← ho]; exact fresh
  obtain ⟨k,n,f⟩ := remove_all (ρ := ρ) m.state.windows delta.removed {out} (by
    intro o w h
    simp at h)
  rw [← Array.foldl_toList]
  have windows : m.Heard p → _ := fun h => Posting.show_hears p mode failed.isSome
    (m.changed && failed.isNone) subs (fun key => by
      rcases kept_subs h with rfl | ⟨model,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨model,windowSubs_resolve _ _⟩) slots.toList _ (fun x mem => (specs x mem).2) (mine h)
      (Posting.remove_hears (ρ := ρ) p m.state.windows delta.removed {out} (by
        intro o w h
        simp at h))
  have shown := show_all mode failed.isSome (m.changed && failed.isNone) (windowSubs · subs) slots.toList []
    _ k (by simpa using distinct) (by rw [f,none]; simp)
  dsimp only at shown
  generalize slots.toList.foldl _ _ = done at *
  obtain ⟨kept,noted',drawn⟩ := shown
  have total := (noted.trans n).trans noted'
  have fine (x : Frame) (hx : x ∈ done.out.frames) : failed = Option.none := by
    obtain ⟨y,_,_,pub,_⟩ := drawn x hx
    simpa using (repaint_shown pub).1
  have decl : done.out.frames ≠ #[] →
      if m.changed && !m.state.stopping then
        p.windows m.state.model lim m.state.cfg.context.scale = .ok ws else ws = m.state.declared := by
    intro some
    obtain ⟨x,hx⟩ := Array.exists_mem_of_ne_empty _ some
    simpa [fine x hx] using declared
  have frames (st : State σ μ lim) (hd : st.declared = ws) (hw : st.windows = done.windows) :
      ∀ f ∈ done.out.frames, Shown mode st f := by
    intro f hf
    obtain ⟨y,hy,own,pub,there,eq⟩ := drawn f hf
    obtain ⟨_,v,same⟩ := repaint_shown pub
    obtain ⟨mem,key⟩ := specs y (by simpa using hy)
    refine ⟨y.1.window,hd ▸ mem,key.trans (congrArg Owner.key own.symm),v,windowSubs y.1.window.key subs,?_⟩
    dsimp only
    rw [← same,hw]
    exact ⟨pub,there,eq⟩
  have hears (st : State σ μ lim) (hu : st.subscriptions = subs) (hw : st.windows = done.windows) :
      ∀ f ∈ done.out.frames, ∃ w, st.windows[f.owner]? = some w ∧
        w.subscriptions = windowSubs f.owner.key st.subscriptions := by
    intro f hf
    obtain ⟨y,hy,own,pub,there,_⟩ := drawn f hf
    refine ⟨_,by rw [hw]; exact there,?_⟩
    have := repaint_subs mode failed.isSome (m.changed && failed.isNone) (windowSubs · subs) y.1.window y.2
    dsimp only at this
    rw [ite_eq_left pub] at this
    rw [this,Sub.resolve_plain _ (windowSubs_wrapped _ _),hu,(specs y (by simpa using hy)).2,own]
  have latest : done.out.frames ≠ #[] → (m.changed && !m.state.stopping) = true →
      subs = Sub.resolve (fun _ => false) (p.subscriptions m.state.model) := by
    intro some go
    obtain ⟨f,hf⟩ := Array.exists_mem_of_ne_empty _ some
    obtain ⟨y,hy,_⟩ := drawn f hf
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at go
    rw [← hs]
    simp [go.1,go.2,fine f hf,filled (fine f hf) y (by simpa using hy)]
  have refused : a.refused.toList.Sublist a.errors.toList →
      done.out.refused.toList.Sublist done.out.errors.toList := by
    intro h
    rw [show done.out.refused = a.refused from by rw [total.rest]]
    exact h.trans total.errors
  have plain (todo : List (Owner × HostInput μ ρ)) (more : ∀ x ∈ done.todo, x ∈ todo) (stopping : Bool)
      (stop : stopping = false → m.state.stopping = false) :
      Finished mode p m {m with
        state := {base with declared := ws,roster := delta.state,windows := done.windows,stopping}
        todo,changed := false,reopen := [],added := []} a done.out := {
    issued := ⟨[],[],rfl,by rw [total.rest]; simp,.inl ⟨rfl,rfl⟩,fun _ h => (List.not_mem_nil h).elim⟩
    pastes := rfl
    model := base_model.1
    cfg := base_model.2
    stop
    processed := by rw [total.rest]; exact ⟨rfl,rfl⟩
    refused
    kept := fun o w there queue => by
      obtain ⟨e,mem⟩ := kept o w there queue
      exact ⟨e,more _ mem⟩
    frames := frames _ rfl rfl
    heard := fun h => ⟨base_subs ▸ kept_subs h,windows h⟩
    hears := hears _ base_subs rfl
    latest := fun some go => base_subs.trans (latest some go)
    source
    declared := decl }
  split
  · split
    · exact plain _ (by simp) _ fun go => (Bool.or_eq_false_iff.mp go).1
    · rename_i rest
      have empty : done.todo = [] := by simpa [Machine.busy] using rest
      split
      · exact plain _ (by simp [empty]) _ fun go => (Bool.or_eq_false_iff.mp go).1
      · rename_i closed
        have dead := dead closed
        generalize hm : ({m with
          state := {base with declared := ws,roster := delta.state,windows := done.windows
                              stopping := m.state.stopping || delta.slots.isEmpty}
          todo := done.todo.reverse,changed := false,reopen := [],added := []} : Machine σ μ ε ρ lim) = n
        obtain ⟨issued,g,ran,all,eq⟩ := flush_spec n done.out
        have still := ran.closed (by rw [← hm]; exact dead)
        obtain ⟨rs,recs,deliver⟩ := ran.records
        rw [eq]
        exact {
          issued := ⟨issued,rs,by rw [← eq,all,← hm]; rfl,by rw [recs,total.rest],
            by rw [← hm] at deliver; exact deliver,fun x hx => still.2 x hx _⟩
          pastes := by rw [← hm]
          model := ran.model.trans (by rw [← hm]; exact base_model.1)
          cfg := ran.cfg.trans (by rw [← hm]; exact base_model.2)
          stop := fun go => by
            have := ran.stop go
            rw [← hm] at this
            exact (Bool.or_eq_false_iff.mp this).1
          processed := by rw [ran.rest,total.rest]; exact ⟨rfl,rfl⟩
          refused := fun h => ran.refused (refused h)
          kept := fun o w there queue => by
            dsimp only at there
            rw [still.1,← hm] at there
            obtain ⟨e,mem⟩ := kept o w there queue
            rw [empty] at mem
            exact (List.not_mem_nil mem).elim
          frames := by
            rw [ran.rest]
            exact frames _ (ran.declared.trans (by rw [← hm])) (still.1.trans (by rw [← hm]))
          heard := fun h => by
            have same : g.state.subscriptions = subs := ran.subs.trans (by rw [← hm]; exact base_subs)
            have own : g.state.windows = done.windows := still.1.trans (by rw [← hm])
            exact ⟨same ▸ kept_subs h,own ▸ windows h⟩
          hears := by
            rw [ran.rest]
            exact hears _ (ran.subs.trans (by rw [← hm]; exact base_subs)) (still.1.trans (by rw [← hm]))
          latest := by
            rw [ran.rest]
            exact fun some go => (ran.subs.trans (by rw [← hm]; exact base_subs)).trans (latest some go)
          source := by
            dsimp only
            rw [ran.declared,← hm]
            exact source
          declared := by
            rw [ran.rest]
            dsimp only
            rw [ran.declared,← hm]
            exact decl }
  · exact plain _ (by simp) _ fun go => (Bool.or_eq_false_iff.mp go).1

/-! ### The whole turn -/

/-- After this turn no message of the current input is left: no other window waits, and the budget
covered every queued message of the window whose turn it is. -/
def Machine.settles (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : Prop :=
  m.todo.tail = [] ∧ ∀ o e w, m.turn? = some (o,e,w) →
    (Runtime.receiveInput p (m.single w) e).take.2.settled = true

private theorem advance_eq (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    advance p m mode =
      let one := serve mode p m
      if one.1.busy then finish one.1 one.2 else
      let two := flush one.1 one.2
      if quiet two.1 then
        let last := finish two.1 two.2
        point last.1 last.2
      else
        let three := publish mode p two.1 two.2
        let last := finish three.1 three.2
        point last.1 last.2 := by
  unfold advance advanceWith
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem turn_some {m : Machine σ μ ε ρ lim} {o : Owner} {e : HostInput μ ρ} {w : WindowState μ lim}
    (h : m.turn? = some (o,e,w)) : m.todo = (o,e) :: m.todo.tail ∧ m.state.windows[o]? = some w := by
  unfold Machine.turn? at h
  cases hd : m.todo with
  | nil => simp [hd] at h
  | cons x xs =>
    obtain ⟨o',e'⟩ := x
    simp only [hd,List.head?_cons,Option.bind_some,Option.map_eq_some_iff,Prod.mk.injEq] at h
    obtain ⟨v,there,rfl,rfl,rfl⟩ := h
    exact ⟨rfl,there⟩

private theorem serve_some {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {m : Machine σ μ ε ρ lim}
    {o : Owner} {e : HostInput μ ρ} {w : WindowState μ lim} (h : m.turn? = some (o,e,w)) :
    let incoming := Runtime.receiveInput p (m.single w) e
    let part := Host.drain incoming.state
    (serve mode p m).2.processed = part.messages.map (o,·) ∧
    (serve mode p m).2.events = incoming.events.map (o,·) ∧
    (serve mode p m).1.todo = (if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: m.todo.tail
      else if !part.state.queue.items.isEmpty then (o,.pump) :: m.todo.tail else m.todo.tail) ∧
    ∃ v, (serve mode p m).1.state.windows[o]? = some v ∧ v.host.queue = part.state.queue ∧
      v.host.route = incoming.state.route := by
  obtain ⟨head,there⟩ := turn_some h
  have eq := drain_eq mode p m m.todo.tail o e w
  unfold serve
  rw [head]
  dsimp only
  rw [there]
  dsimp only at eq ⊢
  rw [eq]
  refine ⟨rfl,rfl,by rw [head]; rfl,_,Std.HashMap.getElem?_insert_self,rfl,rfl⟩

private theorem serve_busy (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    (serve mode p m).1.busy = false ↔ m.settles p := by
  cases ht : m.turn? with
  | some z =>
    obtain ⟨o,e,w⟩ := z
    obtain ⟨_,_,todo,_⟩ := serve_some (mode := mode) (p := p) ht
    simp only [Machine.busy,todo,Machine.settles,ht,Option.some.injEq,Prod.mk.injEq]
    have aux (P : Owner → HostInput μ ρ → WindowState μ lim → Prop) :
        (∀ o' e' w', o = o' ∧ e = e' ∧ w = w' → P o' e' w') ↔ P o e w :=
      ⟨fun h => h _ _ _ ⟨rfl,rfl,rfl⟩,by rintro h _ _ _ ⟨rfl,rfl,rfl⟩; exact h⟩
    rw [aux fun _ e w => (Runtime.receiveInput p (m.single w) e).take.2.settled = true]
    simp only [Host.Output.settled,Host.Output.take,Bool.and_eq_true]
    generalize (Runtime.receiveInput p (m.single w) e).retry.isEmpty = x
    generalize (Host.drain (Runtime.receiveInput p (m.single w) e).state).state.queue.items.isEmpty = y
    cases x <;> cases y <;> simp
  | none =>
    simp only [Machine.settles,ht,reduceCtorEq,false_implies,implies_true,and_true]
    unfold serve
    cases hd : m.todo with
    | nil => simp [Machine.busy,hd]
    | cons x xs =>
      obtain ⟨o,e⟩ := x
      have : m.state.windows[o]? = none := by
        cases hw : m.state.windows[o]? with
        | none => rfl
        | some w => simp [Machine.turn?,hd,hw] at ht
      simp [this,Machine.busy]

/-- Everything that the statements about one turn use. -/
structure Turn (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m next : Machine σ μ ε ρ lim)
    (out : Output μ ε) : Prop where
  /-- One window has the turn. The waiting commands are executed in order, then what the keys for copy
  and cut in its text field ask for, then the new commands of the program. At last come the pastes, if
  no command waits. -/
  commands : ∃ (o : Owner) (issued : List (Owner × Commands.Receipt μ ε)) (asked : List (Owner × Nat)),
    (∀ x ∈ out.processed, x.1 = o) ∧ (∀ z, m.turn? = some z → z.1 = o) ∧
    issued.map (fun x => (x.1,x.2.command)) ++ next.waiting =
      m.waiting ++ (m.fieldWrites p ++ (folded mode p m.state.model out.processed).commands).map (o,·) ∧
    Delivered m.clipboard (issued ++ asked.map fun x => (x.1,.paste x.2)) out.records.toList next.clipboard ∧
    (∀ x ∈ issued, Authentic (m.judge p) x) ∧
    (asked ++ next.pastes).Sublist (m.asking p) ∧ (asked ≠ [] → next.waiting = [])
  model : next.state.model = (folded mode p m.state.model out.processed).model
  cfg : next.state.cfg = m.state.cfg
  budget : out.processed.length ≤ lim.msgsPerFrame
  processed : out.processed = (serve mode p m).2.processed ∧ out.events = (serve mode p m).2.events
  refused : out.refused.toList.Sublist out.errors.toList
  kept : m.Kept → next.Kept
  frames : ∀ f ∈ out.frames, Shown mode next.state f
  source : next.state.declared = m.state.declared ∨
    p.windows next.state.model lim m.state.cfg.context.scale = .ok next.state.declared
  declared : out.frames ≠ #[] → next.state.stopping = false →
    if m.changed || !(mode.application (out.processed.map Prod.snd)).isEmpty then
      p.windows next.state.model lim next.state.cfg.context.scale = .ok next.state.declared
    else next.state.declared = m.state.declared
  unfinished : ¬m.settles p → out.records = #[] ∧ out.frames = #[] ∧ next = (serve mode p m).1
  plan : out.plan = Windows.plan next

private theorem idle_of_kept {m : Machine σ μ ε ρ lim} (kept : m.Kept) (rest : m.todo = []) (o : Owner)
    (w : WindowState μ lim) (there : m.state.windows[o]? = some w) : w.host.queue.items = #[] := by
  by_cases h : w.host.queue.items = #[]
  · exact h
  · obtain ⟨e,mem⟩ := kept o w there h
    rw [rest] at mem
    exact (List.not_mem_nil mem).elim

private theorem advance_turn (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Turn mode p m (advance p m mode).1 (advance p m mode).2 := by
  have served := serve_spec mode p m
  have busy := serve_busy mode p m
  rw [advance_eq]
  dsimp only
  generalize ha : (serve mode p m).2 = a at *
  generalize hn : (serve mode p m).1 = one at *
  obtain ⟨o,own,mine,waiting⟩ := served.owner
  have quietly : a.records = #[] ∧ a.frames = #[] := by rw [served.only]; exact ⟨rfl,rfl⟩
  have judge : (fun o => (one.state.windows[o]?).map (·.host.route)) = m.judge p := funext served.route
  have clip : one.clipboard = m.clipboard := by rw [served.same.choose_spec]
  have cfg : one.state.cfg = m.state.cfg := by rw [served.same.choose_spec]
  split
  · rename_i more
    exact {
      commands := ⟨o,[],[],own,mine,waiting,by
        show Delivered _ _ a.records.toList one.clipboard
        rw [quietly.1,clip]
        exact .inl ⟨rfl,rfl⟩,fun _ h => (List.not_mem_nil h).elim,
        served.pastes ▸ List.Sublist.refl _,fun h => absurd rfl h⟩
      model := served.model
      cfg
      budget := served.budget
      processed := by rw [ha]; exact ⟨rfl,rfl⟩
      refused := served.refused
      kept := served.kept
      frames := by
        show ∀ f ∈ a.frames, _
        rw [quietly.2]; simp
      source := .inl (by
        show one.state.declared = _
        rw [served.same.choose_spec])
      declared := fun h => absurd quietly.2 h
      unfinished := fun _ => ⟨quietly.1,quietly.2,hn.symm⟩
      plan := rfl }
  · rename_i rest
    have rest : one.busy = false := by simpa using rest
    have settled := busy.mp rest
    have empty : one.todo = [] := by simpa [Machine.busy] using rest
    obtain ⟨issued,f,ran,all,eq⟩ := flush_spec one a
    obtain ⟨rs,recs,deliver⟩ := ran.records
    dsimp only at recs deliver
    rw [quietly.1] at recs
    simp only [List.nil_append] at recs
    have kept : m.Kept → (flush one a).1.Kept := by
      intro h x w there queue
      rw [eq] at there
      exact absurd (ran.idle (idle_of_kept (served.kept h) empty) x w there) queue
    have route : (fun o => ((flush one a).1.state.windows[o]?).map (·.host.route)) = m.judge p := by
      rw [← judge,eq]; exact funext ran.route
    have auth := ran.authentic
    dsimp only at auth
    rw [judge] at auth
    have frames : (flush one a).2.frames = #[] := by rw [eq,ran.rest]; exact quietly.2
    have proc : (flush one a).2.processed = a.processed ∧ (flush one a).2.events = a.events := by
      rw [eq,ran.rest]; exact ⟨rfl,rfl⟩
    have refused : (flush one a).2.refused.toList.Sublist (flush one a).2.errors.toList := by
      rw [eq]; exact ran.refused served.refused
    have model : (flush one a).1.state.model = one.state.model := by rw [eq]; exact ran.model
    have decl : (flush one a).1.state.declared = m.state.declared := by
      rw [eq]; exact ran.declared.trans (by rw [served.same.choose_spec])
    have pastes : (flush one a).1.pastes = m.asking p := by rw [eq]; exact served.pastes
    have cfg2 : (flush one a).1.state.cfg = m.state.cfg := by rw [eq]; exact ran.cfg.trans cfg
    split
    · exact {
        commands := ⟨o,issued,[],by show ∀ x ∈ (flush one a).2.processed,_; rw [proc.1]; exact own,mine,
          by show _ ++ (flush one a).1.waiting = _ ++ (_ ++ (folded _ _ _ (flush one a).2.processed).commands).map _
             rw [all,proc.1,waiting],
          by show Delivered _ _ (flush one a).2.records.toList (flush one a).1.clipboard
             rw [eq,recs,← clip,List.map_nil,List.append_nil]; exact deliver,auth,
          (show (flush one a).1.pastes = _ from pastes) ▸ List.Sublist.refl _,fun h => absurd rfl h⟩
        model := by
          show (flush one a).1.state.model = (folded _ _ _ (flush one a).2.processed).model
          rw [model,proc.1,served.model]
        cfg := cfg2
        budget := by show (flush one a).2.processed.length ≤ _; rw [proc.1]; exact served.budget
        processed := by rw [ha]; exact proc
        refused
        kept
        frames := by show ∀ f ∈ (flush one a).2.frames,_; rw [frames]; simp
        source := .inl decl
        declared := fun h => absurd frames h
        unfinished := fun h => absurd settled h
        plan := rfl }
    · have done := publish_spec mode p (flush one a).1 (flush one a).2 frames
      obtain ⟨last,ts,left,recs',deliver',auth'⟩ := done.issued
      rw [route] at auth'
      rw [show (flush one a).1.clipboard = f.clipboard from by rw [eq]] at deliver'
      have both := deliver.trans deliver'
      have declared := done.declared
      have pastes := done.pastes.trans pastes
      generalize publish mode p (flush one a).1 (flush one a).2 = z at *
      have proc' : z.2.processed = a.processed := done.processed.1.trans proc.1
      exact {
        commands := ⟨o,issued ++ last,[],by show ∀ x ∈ z.2.processed,_; rw [proc']; exact own,mine,
          by show _ ++ z.1.waiting = _ ++ (_ ++ (folded _ _ _ z.2.processed).commands).map _
             rw [List.map_append,List.append_assoc,left,all,proc',waiting],
          by show Delivered _ _ z.2.records.toList z.1.clipboard
             rw [recs',eq,recs,← clip,List.map_nil,List.append_nil]; exact both,
          fun x hx => (List.mem_append.mp hx).elim (auth x) (auth' x),
          (show z.1.pastes = _ from pastes) ▸ List.Sublist.refl _,fun h => absurd rfl h⟩
        model := by
          show z.1.state.model = (folded _ _ _ z.2.processed).model
          rw [done.model,model,proc',served.model]
        cfg := done.cfg.trans cfg2
        budget := by show z.2.processed.length ≤ _; rw [proc']; exact served.budget
        processed := by rw [ha]; exact ⟨proc',done.processed.2.trans proc.2⟩
        refused := done.refused refused
        kept := fun _ => done.kept
        frames := done.frames
        source := by
          have h := done.source
          rw [decl,cfg2] at h
          show z.1.state.declared = _ ∨ p.windows z.1.state.model _ _ = _
          rw [done.model]
          exact h
        declared := fun some go => by
          have h := declared some
          have changed : (flush one a).1.changed = one.changed := by rw [eq]
          rw [done.stop go,changed,decl,served.changed,Bool.not_false,Bool.and_true,cfg2,model] at h
          show if m.changed || !(mode.application (z.2.processed.map Prod.snd)).isEmpty then
              p.windows z.1.state.model lim z.1.state.cfg.context.scale = .ok z.1.state.declared
            else z.1.state.declared = m.state.declared
          rw [proc',done.model,model,done.cfg,cfg2]
          exact h
        unfinished := fun h => absurd settled h
        plan := rfl }

-- What `ask` may change, and what it does change.
private theorem ask_spec (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    ∃ clipboard pastes rs, ∃ asked : List (Owner × Nat),
      ask m out = ({m with clipboard,pastes},{out with records := out.records ++ rs}) ∧
      Delivered m.clipboard (asked.map fun x => (x.1,.paste x.2)) rs.toList clipboard ∧
      (asked ++ pastes).Sublist m.pastes ∧ (asked ≠ [] → m.waiting = []) ∧ (m.busy = true → ask m out = (m,out)) := by
  unfold ask
  split
  · exact ⟨m.clipboard,m.pastes,#[],[],by simp,.inl ⟨rfl,rfl⟩,List.Sublist.refl _,fun h => absurd rfl h,fun _ => rfl⟩
  rename_i go
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at go
  have free (h : m.busy = true) : False := by rw [go.2] at h; cases h
  dsimp only
  have live : (m.pastes.filter (m.state.roster.live ·.1)).Sublist m.pastes := List.filter_sublist
  split
  · exact ⟨m.clipboard,_,#[],[],by simp,.inl ⟨rfl,rfl⟩,live,fun h => absurd rfl h,fun h => (free h).elim⟩
  rename_i idle
  replace idle : m.waiting = [] := by simpa using idle
  split
  · split
    · rename_i o ticket rest none eq
      rw [eq] at live
      exact ⟨_,rest,#[],[(o,ticket)],by simp,.inr ⟨none,[],_,[],rfl,rfl,rfl,rfl⟩,live,fun _ => idle,
        fun h => (free h).elim⟩
    · exact ⟨m.clipboard,_,#[],[],by simp,.inl ⟨rfl,rfl⟩,live,fun h => absurd rfl h,fun h => (free h).elim⟩
  · exact ⟨m.clipboard,[],_,m.pastes.filter (m.state.roster.live ·.1),rfl,.inl ⟨by simp,rfl⟩,
      by simp,fun _ => idle,fun h => (free h).elim⟩

/-- What `resume` does, for every machine and any number of windows. -/
theorem resume_turn (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Turn mode p m (resume p m mode).1 (resume p m mode).2 := by
  have turn := advance_turn mode p m
  have busy := serve_busy mode p m
  have spec := ask_spec (advance p m mode).1 (advance p m mode).2
  unfold resume
  dsimp only
  generalize (advance p m mode).1 = n,(advance p m mode).2 = a at *
  obtain ⟨clipboard,pastes,rs,asked,eq,delivered,less,rest,still⟩ := spec
  obtain ⟨o,issued,old,own,mine,all,first,auth,sub,last⟩ := turn.commands
  have unfinished (h : ¬m.settles p) : ask n a = (n,a) := still (by
    rw [(turn.unfinished h).2.2]
    simpa using (not_congr busy).mpr h)
  have both := first.trans delivered
  rw [List.append_assoc,← List.map_append] at both
  have done : Turn mode p m {n with clipboard,pastes} {a with records := a.records ++ rs} := {turn with
    commands := ⟨o,issued,old ++ asked,own,mine,all,by simpa using both,auth,
      List.append_assoc .. ▸ ((List.Sublist.refl old).append less).trans sub,fun some => by
        by_cases h : old = []
        · subst h; exact rest (by simpa using some)
        · exact last h⟩
    unfinished := fun h => by
      have same := eq.symm.trans (unfinished h)
      have := turn.unfinished h
      rw [(Prod.mk.inj same).1,(Prod.mk.inj same).2]
      exact this }
  rw [eq]
  exact done

-- What holds after a turn without the pastes holds after the whole turn, if it does not speak of them.
private theorem resume_same (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    ∃ clipboard pastes records, resume p m mode =
      ({(advance p m mode).1 with clipboard,pastes},{(advance p m mode).2 with records}) := by
  obtain ⟨c,q,_,_,eq,_⟩ := ask_spec (advance p m mode).1 (advance p m mode).2
  exact ⟨c,q,_,eq⟩

/-- What the windows hear after a turn. Each has only its own part of the program's subscriptions.
A window that was drawn has its part of the list that belongs to the final model. -/
theorem resume_heard (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let next := (resume p m mode).1
    let out := (resume p m mode).2
    (m.Heard p → next.Heard p) ∧
    (∀ f ∈ out.frames, ∃ w, next.state.windows[f.owner]? = some w ∧
      w.subscriptions = windowSubs f.owner.key next.state.subscriptions) ∧
    (out.frames ≠ #[] → next.state.stopping = false →
      (m.changed || !(mode.application (out.processed.map Prod.snd)).isEmpty) = true →
      next.state.subscriptions = Sub.resolve (fun _ => false) (p.subscriptions next.state.model)) := by
  obtain ⟨_,_,_,eq⟩ := resume_same mode p m
  rw [eq]
  have turn := (advance_turn mode p m).processed.1
  have served := serve_spec mode p m
  obtain ⟨all,each⟩ := serve_subs mode p m
  dsimp only
  rw [turn]
  show (m.Heard p → (advance p m mode).1.Heard p) ∧ _
  rw [advance_eq]
  dsimp only
  generalize (serve mode p m).2 = a at *
  generalize (serve mode p m).1 = one at *
  have none : a.frames = #[] := by rw [served.only]
  split
  · refine ⟨(·.same all each),?_,fun some => absurd none some⟩
    show ∀ f ∈ a.frames, _
    rw [none]; simp
  obtain ⟨_,f,ran,_,eq⟩ := flush_spec one a
  have frames : (flush one a).2.frames = #[] := by rw [eq,ran.rest]; exact none
  have heard (h : m.Heard p) : (flush one a).1.Heard p := (h.same all each).same
    (by rw [eq]; exact ran.subs) (by rw [eq]; exact ran.hears)
  split
  · refine ⟨heard,?_,fun some => absurd frames some⟩
    show ∀ f ∈ (flush one a).2.frames, _
    rw [frames]; simp
  · have done := publish_spec mode p (flush one a).1 (flush one a).2 frames
    refine ⟨fun h => done.heard (heard h),done.hears,fun some go changed => ?_⟩
    have := done.latest some (by
      rw [done.stop go,eq]
      simpa only [Bool.not_false,Bool.and_true,served.changed] using changed)
    rw [← done.model] at this
    exact this

/-- What the host learns about the mouse pointer in a turn: once the input is settled, exactly the
open windows whose shape differs from the one told last, each with its present shape. -/
theorem resume_pointers (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let next := (resume p m mode).1
    let out := (resume p m mode).2
    (m.settles p →
      (out.pointers.map Prod.fst).Sublist next.state.roster.owners ∧
      (∀ o x, (o,x) ∈ out.pointers ↔
        o ∈ next.state.roster.owners ∧ x = next.pointer o ∧ x ≠ m.told o) ∧
      ∀ o, next.told o = if o ∈ next.state.roster.owners then next.pointer o else .arrow) ∧
    (¬m.settles p → out.pointers = [] ∧ next.pointed = m.pointed) := by
  obtain ⟨_,_,_,eq⟩ := resume_same mode p m
  rw [eq]
  show let next := (advance p m mode).1
    let out := (advance p m mode).2
    (m.settles p →
      (out.pointers.map Prod.fst).Sublist next.state.roster.owners ∧
      (∀ o x, (o,x) ∈ out.pointers ↔
        o ∈ next.state.roster.owners ∧ x = next.pointer o ∧ x ≠ m.told o) ∧
      ∀ o, next.told o = if o ∈ next.state.roster.owners then next.pointer o else .arrow) ∧
    (¬m.settles p → out.pointers = [] ∧ next.pointed = m.pointed)
  have pointed (a : Machine σ μ ε ρ lim) (x : Output μ ε) (same : a.pointed = m.pointed) :
      let r := point a x
      (r.2.pointers.map Prod.fst).Sublist r.1.state.roster.owners ∧
      (∀ o x, (o,x) ∈ r.2.pointers ↔ o ∈ r.1.state.roster.owners ∧ x = r.1.pointer o ∧ x ≠ m.told o) ∧
      ∀ o, r.1.told o = if o ∈ r.1.state.roster.owners then r.1.pointer o else .arrow := by
    refine ⟨?_,?_,?_⟩
    · refine (List.filter_sublist.map Prod.fst).trans ?_
      rw [List.map_map]
      exact (List.map_id _).symm ▸ List.Sublist.refl _
    · intro o x
      simp only [point,List.mem_filter,List.mem_map,Prod.mk.injEq,bne_iff_ne,Machine.told,same]
      constructor
      · rintro ⟨⟨_,mem,rfl,rfl⟩,other⟩
        exact ⟨mem,rfl,other⟩
      · rintro ⟨mem,rfl,other⟩
        exact ⟨⟨o,mem,rfl,rfl⟩,other⟩
    · intro o
      show ((((a.state.roster.owners.map fun o => (o,a.pointer o)).filter (·.2 != .arrow)).lookup o).getD
        .arrow) = if o ∈ a.state.roster.owners then a.pointer o else .arrow
      induction a.state.roster.owners with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.map_cons,List.filter_cons,List.mem_cons]
        by_cases eq : o = y
        · subst eq
          by_cases still : a.pointer o = .arrow
          · simp only [still,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,true_or,ih]
            split <;> rfl
          · simp [still]
        · have ne : (o == y) = false := by simpa using eq
          split <;> simp only [List.lookup_cons,ne,ih,eq,false_or]
  have busy := serve_busy mode p m
  have served := (serve_spec mode p m)
  have same : (serve mode p m).1.pointed = m.pointed := by rw [served.same.choose_spec]
  have none : (serve mode p m).2.pointers = [] := by rw [served.only]
  dsimp only
  rw [advance_eq]
  dsimp only
  split
  · rename_i more
    exact ⟨fun h => (by rw [busy.mpr h] at more; cases more),fun _ => ⟨none,same⟩⟩
  · rename_i rest
    refine ⟨fun _ => ?_,fun h => absurd (busy.mp (by simpa using rest)) h⟩
    have flushed (a : Machine σ μ ε ρ lim) (x : Output μ ε) : (flush a x).1.pointed = a.pointed := rfl
    split
    · exact pointed _ _ ((flushed ..).trans same)
    · refine pointed _ _ (Eq.trans ?_ ((flushed _ (serve mode p m).2).trans same))
      unfold publish publishWith
      dsimp only
      repeat' split
      all_goals rfl

/-! ### Taking an input, starting and the plan -/

/-- What `accept` leaves alone. It changes neither the model nor the declared windows, forgets no
command and changes no window's routing state, so it cannot give anybody an activation. -/
structure Admitted (m t : Machine σ μ ε ρ lim) : Prop where
  model : t.state.model = m.state.model
  declared : t.state.declared = m.state.declared
  roster : t.state.roster = m.state.roster
  scale : t.state.cfg.context.scale = m.state.cfg.context.scale
  serial : t.state.serial = m.state.serial
  changed : t.changed = m.changed
  waiting : t.waiting = m.waiting
  serialization : t.serializeClipboard = m.serializeClipboard
  clipboard : t.clipboard = m.clipboard
  pastes : t.pastes = m.pastes
  host : ∀ o : Owner, (t.state.windows[o]?).map (·.host) = (m.state.windows[o]?).map (·.host)
  subs : t.state.subscriptions = m.state.subscriptions
  hears : ∀ o : Owner, (t.state.windows[o]?).map (·.subscriptions) =
    (m.state.windows[o]?).map (·.subscriptions)
  hosting : t.state.cfg.host = m.state.cfg.host
  hosts : ∀ o : Owner, (t.state.windows[o]?).map (·.cfg.host) =
    (m.state.windows[o]?).map (·.cfg.host)
  renewals : ∀ o : Owner, (t.state.windows[o]?).map (·.renewal) =
    (m.state.windows[o]?).map (·.renewal)
  trees : ∀ o : Owner, (t.state.windows[o]?).map (·.tree) =
    (m.state.windows[o]?).map (·.tree)
  scope : t.scope = m.scope

private theorem Admitted.refl (m : Machine σ μ ε ρ lim) : Admitted m m :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,rfl⟩

private theorem target_admitted {m t : Machine σ μ ε ρ lim} {o : Owner} {e : HostInput μ ρ}
    (h : target m o e = .ok t) : Admitted m t := by
  unfold target at h
  split at h
  · cases h; exact {Admitted.refl m with }
  · contradiction

private theorem assist_window {m : Machine σ μ ε ρ lim} {o : Owner} {a : Assist}
    {w : WindowState μ lim} {x : Lifecycle.Owner × A11y.Reply μ × Option Animation}
    (h : assistReply m o a = some (w,x)) : m.state.windows[o]? = some w := by
  unfold assistReply at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i v there
  split at h
  · contradiction
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := h
  exact there

private theorem assist_admitted (m : Machine σ μ ε ρ lim) (o : Owner) (a : Assist) :
    Admitted m (assist m o a) := by
  unfold assist
  split
  · exact .refl m
  · exact {Admitted.refl m with }
  · rename_i w _ id _ eq
    have there := assist_window eq
    exact {Admitted.refl m with
      host := fun x => by
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i same
          cases eq_of_beq same
          rw [there]; rfl
        · rfl
      hears := fun x => by
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i same
          cases eq_of_beq same
          rw [there]; rfl
        · rfl
      hosts := fun x => by
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i same
          cases eq_of_beq same
          rw [there]; rfl
        · rfl
      renewals := fun x => by
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i same
          cases eq_of_beq same
          rw [there]; rfl
        · rfl
      trees := fun x => by
        dsimp only
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i same
          cases eq_of_beq same
          rw [there]; rfl
        · rfl }

/-- An accepted input changes nothing but the list of turns, the shared clock and appearance, and
the wish to close or to move the focus. -/
theorem accept_admitted {m t : Machine σ μ ε ρ lim} {input : Input μ ρ} {errors : List Error}
    (h : accept m input = .ok (t,errors)) : Admitted m t := by
  simp only [accept,bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases input with
    | native o e =>
      dsimp only at h
      split at h <;> try contradiction
      rename_i ok
      have := target_admitted ok
      cases h
      exact {this with }
    | pasted =>
      dsimp only at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i ok
      cases h
      exact target_admitted ok
    | service | scale | taskDone | effectDone | acknowledge =>
      dsimp only at h
      split at h <;> try contradiction
      rename_i ok
      cases h
      exact target_admitted ok
    | assist => cases h; exact assist_admitted ..
    | reopen =>
      dsimp only at h
      split at h <;> try contradiction
      cases h
      exact {Admitted.refl m with }
    | _ => cases h; exact {Admitted.refl m with }
  · contradiction

/-- A request to open a window again waits without an input. -/
theorem accept_reopen {m t : Machine σ μ ε ρ lim} {input : Input μ ρ} {errors : List Error}
    (h : accept m input = .ok (t,errors)) : t.reopen = m.reopen ∨ t.todo = m.todo := by
  have aimed {m t : Machine σ μ ε ρ lim} {o : Owner} {e : HostInput μ ρ} (ok : target m o e = .ok t) : t.reopen = m.reopen := by
    unfold target at ok
    split at ok <;> cases ok
    rfl
  simp only [accept,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  cases input with
  | assist => cases h; unfold assist; split <;> exact .inl rfl
  | _ =>
    dsimp only at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; first | exact .inl rfl | exact .inr rfl | (have same := aimed ‹target m _ _ = .ok _›; exact .inl same))

/-- The errors of `accept` come first and change nothing else. -/
theorem Turn.report {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {m next : Machine σ μ ε ρ lim}
    {out : Output μ ε} (t : Turn mode p m next out) (errors : Array Error) :
    Turn mode p m next {out with errors := errors ++ out.errors} := {t with
  refused := t.refused.trans (by simp) }

/-- The input that `accept` hands unchanged to one window. All other inputs concern the application
or, for an assistive action, are first turned into a message. -/
def Input.addressed? : Input μ ρ → Option (Owner × HostInput μ ρ)
  | .native o e => some (o,.native e)
  | .service o msg => some (o,.retry [⟨msg,none,none⟩])
  | .taskDone o id msg => some (o,.taskDone id msg)
  | .effectDone o id response => some (o,.effectDone id response)
  | .acknowledge o id => some (o,.acknowledge id)
  | .pasted o ticket text => some (o,.pasted ticket text)
  | .scale o value => some (o,.scale value)
  | _ => none

private theorem target_ok {m t : Machine σ μ ε ρ lim} {o : Owner} {e : HostInput μ ρ}
    (h : target m o e = .ok t) : t = {m with todo := [(o,e)]} := by
  unfold target at h
  split at h
  · cases h; rfl
  · contradiction

/-- An addressed input gives exactly its window the turn, with the session it has. -/
theorem accept_addressed {m t : Machine σ μ ε ρ lim} {input : Input μ ρ} {errors : List Error}
    {o : Owner} {e : HostInput μ ρ} (h : accept m input = .ok (t,errors))
    (to : input.addressed? = some (o,e)) :
    t.todo = [(o,e)] ∧ t.state.windows = m.state.windows ∧ errors = [] := by
  simp only [accept,bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases input <;> simp only [Input.addressed?,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at to
    case' pasted =>
      dsimp only at h
      split at h <;> try contradiction
    all_goals
      obtain ⟨rfl,rfl⟩ := to
      try dsimp only at h
      split at h <;> try contradiction
      rename_i ok
      cases h
      rw [target_ok ok]
      exact ⟨rfl,rfl,rfl⟩
  · contradiction

/-- Even if a retired window still has a stored session, addressing it
cannot succeed. No addressed input changes the shared scheduler. -/
theorem accept_target {m t : Machine σ μ ε ρ lim} {input : Input μ ρ} {errors : List Error}
    {o : Owner} {e : HostInput μ ρ} (ok : accept m input = .ok (t,errors))
    (address : input.addressed? = some (o,e)) :
    m.state.roster.live o = true ∧ t.state.global = m.state.global := by
  simp only [accept,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases input <;> simp only [Input.addressed?,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at address
  case' pasted =>
    dsimp only at ok
    split at ok <;> try contradiction
  all_goals
    obtain ⟨rfl,rfl⟩ := address
    dsimp only [target] at ok
    split at ok <;> try contradiction
    rename_i call
    split at call <;> try contradiction
    rename_i live
    cases call
    cases ok
    exact ⟨live,rfl⟩

/-- An assistive action is ignored or is bound to the current owner, node,
description and supported operation. It can queue just the returned message
or mark the current window for a focus change. Neither creates native input. -/
theorem accept_assist {m t : Machine σ μ ε ρ lim} {o : Owner} {a : Assist} {errors : List Error}
    (ok : accept m (.assist o a) = .ok (t,errors)) :
    errors = [] ∧ (t = m ∨
      m.state.stopping = false ∧ m.state.roster.live o = true ∧
      ∃ w root node reply animation,
        let token := Lifecycle.Owner.mk a.expected.id a.birth
        m.state.windows[o]? = some w ∧ w.closing = false ∧ w.closed = false ∧
        w.host.route.root = some root ∧
        (Lifecycle.owner? w.host.route.session token.id == some token) = true ∧
        (A11y.nodes root).find? (·.id == token.id) = some node ∧
        (A11y.describe w.host.route.focus w.accessibilityPolicy node == a.expected) = true ∧
        (A11y.performTransaction root token.id a.request w.accessibilityPolicy).toOption =
          some (reply,animation) ∧
        t = match reply with
        | .message msg => {m with todo := [(o,.retry [⟨msg,some token,animation⟩])]}
        | .focus id =>
          {m with state.windows := m.state.windows.insert o {w with focus := some id,dirty := true}}) := by
  simp only [accept,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨rfl,?_⟩
  unfold assist
  cases result : assistReply m o a with
  | none => exact .inl rfl
  | some r =>
    obtain ⟨w,token,reply,animation⟩ := r
    simp only [assistReply] at result
    split at result <;> try contradiction
    rename_i active
    split at result <;> try contradiction
    rename_i original there
    split at result <;> try contradiction
    rename_i open'
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at active open'
    simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at result
    obtain ⟨root,view,_,birth,node,find,_,expected,⟨response,anim⟩,performed,rfl,rfl,rfl,rfl⟩ := result
    refine .inr ⟨active.1,by simpa using active.2,_,root,node,response,anim,there,open'.1,open'.2,view,
      ?_,find,?_,performed,?_⟩
    · simpa [guard] using birth
    · simpa [guard] using expected
    · cases response <;> rfl

/-- A turn processes messages of the window that it is given to, and of no other. -/
theorem resume_owner (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) {m : Machine σ μ ε ρ lim}
    {o : Owner} {e : HostInput μ ρ} {rest : List (Owner × HostInput μ ρ)}
    (turn : m.todo = (o,e) :: rest) : ∀ x ∈ (resume p m mode).2.processed, x.1 = o := by
  rw [(resume_turn mode p m).processed.1]
  unfold serve
  rw [turn]
  dsimp only
  split
  · simp only [drain,drainInput,absorb]
    intro x mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · exact fun _ mem => (List.not_mem_nil mem).elim

/-- `step` refuses an input during a continuation. Otherwise it is `accept` and one turn. -/
theorem step_ok {p : Program σ μ ε ρ} {m next : Machine σ μ ε ρ lim} {input : Input μ ρ}
    {mode : Runtime.Mode μ} {out : Output μ ε} (h : step p m input mode = .ok (next,out)) :
    m.busy = false ∧ ∃ t errors, accept m input = .ok (t,errors) ∧ next = (resume p t mode).1 ∧
      out = {(resume p t mode).2 with errors := errors.toArray ++ (resume p t mode).2.errors} := by
  simp only [step,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  rename_i free
  split at h
  · contradiction
  rename_i z ok
  obtain ⟨t,errors⟩ := z
  cases h
  exact ⟨by simpa using free,t,errors,ok,rfl,rfl⟩

/-- Admission between turns forgets no message. -/
theorem Admitted.kept {m t : Machine σ μ ε ρ lim} (a : Admitted m t) (rest : m.busy = false)
    (kept : m.Kept) : t.Kept := by
  intro o w there more
  have := a.host o
  rw [there] at this
  obtain ⟨v,here,eq⟩ := Option.map_eq_some_iff.mp this.symm
  have := idle_of_kept kept (by simpa [Machine.busy] using rest) o v here
  rw [eq] at this
  exact absurd this more

private theorem openAll_fresh (cfg : Runtime.Config μ lim) (slots : List (Slot μ))
    (a b : Std.HashMap Owner (WindowState μ lim)) (ok : openAll cfg slots a = .ok b)
    (P : WindowState μ lim → Prop) (new : ∀ cfg', cfg'.host = cfg.host → P (fresh cfg' 0 {}))
    (old : ∀ (o : Owner) w, a[o]? = some w → P w) : ∀ (o : Owner) w, b[o]? = some w → P w := by
  induction slots generalizing a with
  | nil => cases ok; exact old
  | cons slot rest ih =>
    simp only [openAll,bind,Except.bind] at ok
    split at ok
    · contradiction
    · rename_i opened
      refine ih _ ok ?_
      intro o w
      rw [Std.HashMap.getElem?_insert]
      split
      · intro eq; cases eq; exact new _ (opening_host opened)
      · exact old o w

/-- `start` is one turn of a machine that has the program's initial model and commands, no message
and no activation in any window. -/
theorem start_ok {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ}
    {serialize : Bool} {next : Machine σ μ ε ρ lim} {out : Output μ ε}
    (h : start p cfg mode serialize = .ok (next,out)) :
    ∃ (t : Machine σ μ ε ρ lim) (first : Owner), (next,out) = resume p t mode ∧ t.todo = [] ∧
      t.state.model = p.init.1 ∧ t.waiting = p.init.2.map (first,·) ∧ t.clipboard = none ∧ t.pastes = [] ∧ t.Kept ∧
      p.windows p.init.1 lim t.state.cfg.context.scale = .ok t.state.declared ∧
      ∀ (o : Owner) w, t.state.windows[o]? = some w → ∀ token,
        w.host.route.activation.accepts lim token = false := by
  simp only [start,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  rename_i ws declared
  split at h
  · rename_i first _
    split at h
    · contradiction
    rename_i windows opened
    refine ⟨_,first,(Except.ok.inj h).symm,rfl,rfl,by simp [Machine.waiting],rfl,rfl,?_,declared,?_⟩
    · intro o w there more
      exact absurd (openAll_fresh cfg _ _ _ opened (·.host.queue.items = #[]) (fun _ _ => rfl)
        (by simp) o w there) more
    · exact openAll_fresh cfg _ _ _ opened (∀ token, ·.host.route.activation.accepts lim token = false)
        (fun _ _ _ => rfl) (by simp)
  · contradiction

/-- Each window has only its own part of the program's subscriptions from the start on, and whatever
the host does between turns. -/
theorem heard_kept (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) :
    (∀ (cfg : Runtime.Config μ lim) serialize (next : Machine σ μ ε ρ lim) out,
      start p cfg mode serialize = .ok (next,out) → next.Heard p) ∧
    ∀ m : Machine σ μ ε ρ lim, m.Heard p →
      (resume p m mode).1.Heard p ∧
      (∀ input next out, step p m input mode = .ok (next,out) → next.Heard p) ∧
      (∀ o msg next, m.completeClipboard o msg = .ok next → next.Heard p) ∧
      (∀ o d next, m.fileDrop o d = some next → next.Heard p) := by
  refine ⟨fun cfg serialize next out ok => ?_,fun m h =>
    ⟨(resume_heard mode p m).1 h,fun input next out ok => ?_,fun o msg next ok => ?_,fun o d next ok => ?_⟩⟩
  · simp only [start,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    split at ok
    · split at ok
      · contradiction
      rename_i windows opened
      have := congrArg Prod.fst (Except.ok.inj ok)
      dsimp only at this
      rw [← this]
      refine (resume_heard mode p _).1 ⟨.inl rfl,fun o w there => .inl ?_⟩
      exact openAll_fresh cfg _ _ _ opened (·.subscriptions = []) (fun _ _ => rfl) (by simp) o w there
    · contradiction
  · obtain ⟨_,t,errors,accepted,rfl,_⟩ := step_ok ok
    have admitted := accept_admitted accepted
    exact (resume_heard mode p t).1 (h.same admitted.subs admitted.hears)
  · simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    split at ok
    · split at ok
      · rw [target_ok ok]; exact h
      · cases ok; exact h
    · cases ok; exact h
  · have := (m.fileDrop_queued next o d ok).1
    exact h.same (by rw [this]) (by rw [this]; exact fun _ => rfl)

private theorem merged (xs : List Owner) (f : Owner → Option Scheduler.Plan) (base : Scheduler.Plan) :
    let all := xs.foldl (fun acc o => match f o with | some x => merge acc x | none => acc) base
    all.frame = (base.frame || xs.any fun o => (f o).any (·.frame)) ∧
    (base.wakeAt = none → (∀ o ∈ xs, ∀ x, f o = some x → x.wakeAt = none) → all.wakeAt = none) := by
  induction xs generalizing base with
  | nil => exact ⟨by simp,fun h _ => h⟩
  | cons o xs ih =>
    rw [List.foldl_cons]
    cases h : f o with
    | none =>
      obtain ⟨a,b⟩ := ih base
      exact ⟨by simpa [h] using a,fun none rest => b none fun o ho => rest o (List.mem_cons_of_mem _ ho)⟩
    | some x =>
      obtain ⟨a,b⟩ := ih (merge base x)
      refine ⟨by simpa [h,merge,Bool.or_assoc] using a,fun none rest => b ?_ fun o ho => rest o (List.mem_cons_of_mem _ ho)⟩
      simp [merge,none,rest o List.mem_cons_self x h]

/-- Whether one window has something to draw: a change, a message or a running animation. -/
def drawing (w : WindowState μ lim) : Bool :=
  w.dirty || !w.host.queue.items.isEmpty || Host.animation w.subscriptions ||
    Scheduler.running w.animation.clock (w.animation.allDeadlines w.transitions)

private theorem host_plan (cfg : Host.Config μ lim) (subs : List (Sub μ)) (h : Host.State μ lim) :
    (Host.plan cfg subs h false false).frame = (!h.queue.items.isEmpty || Host.animation subs) ∧
    ((Host.plan cfg subs h false false).frame = false → h.commands.timers.deadline = none →
      Route.deadline h.route = none → (Host.plan cfg subs h false false).wakeAt = none) := by
  have frame : (Host.plan cfg subs h false false).frame = (!h.queue.items.isEmpty || Host.animation subs) := by
    unfold Host.plan
    split <;> simp [Scheduler.plan]
  refine ⟨frame,fun quiet timer gesture => ?_⟩
  rw [frame,Bool.or_eq_false_iff] at quiet
  rw [Host.idle cfg subs h quiet.2 (by simpa using quiet.1) timer gesture]

/-- When the application wants a frame, and when it wants no wake at all. -/
theorem plan_demand (m : Machine σ μ ε ρ lim) :
    (plan m).frame = (m.busy || !m.state.stopping &&
      (!m.state.global.queue.items.isEmpty || Host.animation m.state.subscriptions ||
        m.state.roster.owners.any fun o => (m.state.windows[o]?).any drawing)) ∧
    ((plan m).frame = false → m.state.global.commands.timers.deadline = none →
      Route.deadline m.state.global.route = none →
      (∀ o ∈ m.state.roster.owners, ∀ w, m.state.windows[o]? = some w →
        w.host.commands.timers.deadline = none ∧ Route.deadline w.host.route = none) →
      (plan m).wakeAt = none) := by
  unfold plan
  dsimp only
  split
  · rename_i busy; simp [busy]
  rename_i free
  split
  · rename_i stop; simp [free,stop]
  rename_i go
  have fold (base : Scheduler.Plan) : m.state.roster.owners.foldl (fun acc o =>
      match m.state.windows[o]? with
      | some w => merge acc (Runtime.schedule w [])
      | none => acc) base = m.state.roster.owners.foldl (fun acc o =>
      match (m.state.windows[o]?).map (Runtime.schedule · []) with
      | some x => merge acc x
      | none => acc) base := by
    congr 1
    funext acc o
    cases m.state.windows[o]? <;> rfl
  rw [fold]
  obtain ⟨frame,wake⟩ := merged m.state.roster.owners (fun o : Owner => (m.state.windows[o]?).map (Runtime.schedule · []))
    (Host.plan m.state.cfg.host m.state.subscriptions m.state.global false false)
  have base := host_plan m.state.cfg.host m.state.subscriptions m.state.global
  have each : (fun o : Owner => ((m.state.windows[o]?).map (Runtime.schedule · [])).any (·.frame)) =
      fun o : Owner => (m.state.windows[o]?).any drawing := by
    funext o
    cases m.state.windows[o]? with
    | none => rfl
    | some w => simpa [drawing] using (Runtime.schedule_demand w []).1
  rw [each,base.1] at frame
  refine ⟨by rw [frame]; simp [free,go],fun quiet timer gesture windows => ?_⟩
  rw [frame,Bool.or_eq_false_iff] at quiet
  refine wake (base.2 (by rw [base.1]; exact quiet.1) timer gesture) ?_
  intro o ho x hx
  obtain ⟨w,there,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨a,b⟩ := windows o ho w there
  refine (Runtime.schedule_demand w []).2 ?_ a b
  have := List.any_eq_false.mp quiet.2 o ho
  rw [there] at this
  rw [(Runtime.schedule_demand w []).1]
  simpa [drawing] using this

/-- A clipboard answer forgets no message and no command. -/
theorem completeClipboard_ok {m t : Machine σ μ ε ρ lim} {o : Owner} {msg : Option μ}
    (h : m.completeClipboard o msg = .ok t) :
    m.busy = false ∧ t.state = m.state ∧ t.waiting = m.waiting ∧ t.clipboard = none := by
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  rename_i ok
  refine ⟨by simp only [Bool.or_eq_true,not_or] at ok; simpa using ok.1,?_⟩
  split at h
  · split at h
    · rw [target_ok h]
      exact ⟨rfl,rfl,rfl⟩
    · cases h; exact ⟨rfl,rfl,rfl⟩
  · cases h; exact ⟨rfl,rfl,rfl⟩

/-- The pastes of the fields keep waiting. -/
theorem completeClipboard_pastes {m t : Machine σ μ ε ρ lim} {o : Owner} {msg : Option μ}
    (h : m.completeClipboard o msg = .ok t) : t.pastes = m.pastes := by
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h
  · split at h
    · rw [target_ok h]
    · cases h; rfl
  · cases h; rfl

/-- A clipboard answer is no message of the program yet. -/
theorem completeClipboard_changed {m t : Machine σ μ ε ρ lim} {o : Owner} {msg : Option μ}
    (h : m.completeClipboard o msg = .ok t) : t.changed = m.changed := by
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  split at h
  · split at h
    · rw [target_ok h]
    · cases h; rfl
  · cases h; rfl

/-- Nor is the text that a field gets. -/
theorem completePaste_changed {m t : Machine σ μ ε ρ lim} {o : Owner} {text : Option String}
    (h : m.completePaste o text = .ok t) : t.changed = m.changed := by
  unfold Machine.completePaste at h
  cases found : m.clipboard.bind (·.2.request.ticket?) with
  | none => simp [found,throw,throwThe,MonadExceptOf.throw] at h
  | some ticket =>
    simp only [found,bind,Except.bind,pure,Except.pure] at h
    split at h
    · contradiction
    rename_i u ok
    have first := completeClipboard_changed ok
    split at h
    · split at h
      · rw [target_ok h]; exact first
      · cases h; exact first
    · cases h; exact first

/-- The answer to a paste forgets nothing either. It gives the text to the window that asked, with the
ticket of its request, or it only frees the slot. -/
theorem completePaste_ok {m t : Machine σ μ ε ρ lim} {o : Owner} {text : Option String}
    (h : m.completePaste o text = .ok t) :
    m.busy = false ∧ t.state = m.state ∧ t.waiting = m.waiting ∧ t.pastes = m.pastes ∧ t.clipboard = none ∧
    ∃ r ticket, m.clipboard = some (o,r) ∧ r.request.ticket? = some ticket ∧
      (t.todo = [] ∨ ∃ s, text = some s ∧ t.todo = [(o,.pasted ticket s)]) := by
  unfold Machine.completePaste at h
  cases found : m.clipboard.bind (·.2.request.ticket?) with
  | none => simp [found,throw,throwThe,MonadExceptOf.throw] at h
  | some ticket =>
    obtain ⟨⟨x,r⟩,slot,ask⟩ := Option.bind_eq_some_iff.mp found
    simp only [found,bind,Except.bind,Machine.completeClipboard,pure,Except.pure] at h
    by_cases ok : m.busy = true ∨ (m.clipboard.any fun r => r.1 == o) = false
    · rcases ok with ok | ok <;> simp [ok,throw,throwThe,MonadExceptOf.throw] at h
    · simp only [not_or,Bool.not_eq_true,Bool.not_eq_false] at ok
      have own : x = o := by simpa [slot] using ok.2
      subst own
      have idle : m.todo = [] := by simpa [Machine.busy] using ok.1
      simp only [ok.1,ok.2,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte] at h
      refine ⟨ok.1,?_⟩
      split at h
      · split at h
        · rw [target_ok h]
          exact ⟨rfl,rfl,rfl,rfl,r,ticket,slot,ask,.inr ⟨_,rfl,rfl⟩⟩
        · cases h; exact ⟨rfl,rfl,rfl,rfl,r,ticket,slot,ask,.inl idle⟩
      · cases h; exact ⟨rfl,rfl,rfl,rfl,r,ticket,slot,ask,.inl idle⟩

/-- A whole run of one application, with all messages that its update function received and all
receipts that its host received, in order: those in the outputs and those in the clipboard slot. -/
inductive Run (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    Machine σ μ ε ρ lim → List (Owner × μ) → List (Owner × Commands.Receipt μ ε) →
    List (Owner × Commands.Receipt μ ε) → Prop where
  /-- The first turn. -/
  | start {cfg serialize m out} : start p cfg mode serialize = .ok (m,out) →
      Run p mode m out.processed out.records.toList m.clipboard.toList
  /-- A new input. -/
  | step {m next input out seen records slots} : Run p mode m seen records slots →
      step p m input mode = .ok (next,out) →
      Run p mode next (seen ++ out.processed) (records ++ out.records.toList)
        (slots ++ if m.clipboard.isNone then next.clipboard.toList else [])
  /-- The rest of an input. -/
  | resume {m seen records slots} : Run p mode m seen records slots →
      Run p mode (resume p m mode).1 (seen ++ (resume p m mode).2.processed)
        (records ++ (resume p m mode).2.records.toList)
        (slots ++ if m.clipboard.isNone then (resume p m mode).1.clipboard.toList else [])
  /-- What the host does between turns: empty the clipboard slot, hand over a paste or a drop,
  choose who starts frames. It cannot touch the model, the declared windows or the waiting
  commands. -/
  | host {m next seen records slots} : Run p mode m seen records slots →
      next.state.model = m.state.model → next.state.declared = m.state.declared →
      next.state.cfg.context.scale = m.state.cfg.context.scale → next.waiting = m.waiting →
      (next.clipboard = m.clipboard ∨ next.clipboard = none) → Run p mode next seen records slots

private theorem foldl_batch (p : Program σ μ ε ρ) (xs : List μ) (b : Snapshot.Batch σ μ ε) :
    xs.foldl (Snapshot.update p) b =
      ⟨(xs.foldl (Snapshot.update p) ⟨b.model,[]⟩).model,
        b.commands ++ (xs.foldl (Snapshot.update p) ⟨b.model,[]⟩).commands⟩ := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,ih (Snapshot.update p ⟨b.model,[]⟩ x)]
    simp [Snapshot.update]

/-- Two parts of a run fold like the whole. -/
theorem folded_append (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (model : σ)
    (xs ys : List (Owner × μ)) :
    folded mode p model (xs ++ ys) =
      ⟨(folded mode p (folded mode p model xs).model ys).model,
        (folded mode p model xs).commands ++ (folded mode p (folded mode p model xs).model ys).commands⟩ := by
  have app : mode.application ((xs ++ ys).map Prod.snd) =
      mode.application (xs.map Prod.snd) ++ mode.application (ys.map Prod.snd) := by
    cases mode <;> simp [Runtime.Mode.application,Snapshot.application]
  unfold folded
  rw [app,List.foldl_append,foldl_batch]

-- One turn in terms of the whole run.
private theorem turn_run {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {t next : Machine σ μ ε ρ lim}
    {out : Output μ ε} (turn : Turn mode p t next out) :
    next.state.model = (folded mode p t.state.model out.processed).model ∧
    ∃ issued : List (Owner × Commands.Receipt μ ε),
      (issued.filter (·.2.request.ticket?.isNone)).map (·.2.command) ++ next.waiting.map Prod.snd =
        t.waiting.map Prod.snd ++ (t.fieldWrites p ++ (folded mode p t.state.model out.processed).commands) ∧
      out.records.toList.Sublist issued ∧
      (if t.clipboard.isNone then next.clipboard.toList else []).Sublist issued ∧
      issued.length = out.records.toList.length +
        (if t.clipboard.isNone then next.clipboard.toList else []).length := by
  obtain ⟨o,issued,asked,_,_,all,delivered,auth,_⟩ := turn.commands
  refine ⟨turn.model,issued ++ asked.map fun x => (x.1,.paste x.2),?_,?_⟩
  · have := congrArg (List.map Prod.snd) all
    have none (xs : List (Owner × Nat)) : xs.filter (fun _ => false) = [] := by induction xs <;> simp_all
    rw [List.filter_append,List.filter_eq_self.mpr fun x mem => by rw [(auth x mem).commanded]; rfl]
    simpa [List.filter_map,Function.comp_def,Commands.Receipt.paste,Commands.Request.ticket?,none] using this
  · rcases delivered with ⟨eq,same⟩ | ⟨free,x,r,y,same,eq,taken,_⟩
    · rw [eq,same]
      cases t.clipboard <;> simp
    · rw [same,eq,free,taken]
      simp
      omega

/-- They are clipboard writes and nothing else. -/
theorem fieldWrites_only (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (c : Cmd μ ε)
    (h : c ∈ m.fieldWrites p) : ∃ token text, c = .clipboardWrite token text := by
  unfold Machine.fieldWrites at h
  split at h
  · exact Host.Output.writes_only _ c h
  · cases h

/-- All commands of a run in one list. Those of the program are marked `false` and are `own`, in order.
The others are what the keys for copy and cut in a text field asked for: clipboard writes only. -/
def Mixed (all : List (Bool × Cmd μ ε)) (own : List (Cmd μ ε)) : Prop :=
  (all.filter (!·.1)).map Prod.snd = own ∧
  ∀ x ∈ all, x.1 = true → ∃ token text, x.2 = .clipboardWrite token text

/-- One more input: what the keys of a text field ask for in it, then what the program says. -/
theorem Mixed.add {all : List (Bool × Cmd μ ε)} {own : List (Cmd μ ε)} (h : Mixed all own)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (new : List (Cmd μ ε)) :
    Mixed (all ++ ((m.fieldWrites p).map (true,·) ++ new.map (false,·))) (own ++ new) := by
  constructor
  · have none (xs : List (Cmd μ ε)) : xs.filter (fun _ => false) = [] := by induction xs <;> simp_all
    have all' (xs : List (Cmd μ ε)) : xs.filter (fun _ => true) = xs := by induction xs <;> simp_all
    simp [List.filter_map,Function.comp_def,h.1,none,all']
  · intro x mem field
    rcases List.mem_append.mp mem with mem | mem
    · exact h.2 x mem field
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨c,here,rfl⟩ := List.mem_map.mp mem
        exact fieldWrites_only p m c here
      · obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
        cases field

/-- By induction over the run, nothing is lost, repeated or reordered. Pastes into a text field are among
the receipts too, but they are no commands. -/
theorem Run.exact {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {m : Machine σ μ ε ρ lim}
    {seen : List (Owner × μ)} {records slots : List (Owner × Commands.Receipt μ ε)}
    (run : Run p mode m seen records slots) :
    m.state.model = (folded mode p p.init.1 seen).model ∧
    ∃ (issued : List (Owner × Commands.Receipt μ ε)) (every : List (Bool × Cmd μ ε)),
      (issued.filter (·.2.request.ticket?.isNone)).map (·.2.command) ++ m.waiting.map Prod.snd =
        every.map Prod.snd ∧ Mixed every (p.init.2 ++ (folded mode p p.init.1 seen).commands) ∧
      records.Sublist issued ∧ slots.Sublist issued ∧ issued.length = records.length + slots.length := by
  have extend {m t next : Machine σ μ ε ρ lim} {out : Output μ ε} {seen records slots}
      (turn : Turn mode p t next out) (model : t.state.model = m.state.model)
      (waiting : t.waiting = m.waiting) (clip : t.clipboard = m.clipboard)
      (ih : m.state.model = (folded mode p p.init.1 seen).model ∧
        ∃ (issued : List (Owner × Commands.Receipt μ ε)) (every : List (Bool × Cmd μ ε)),
          (issued.filter (·.2.request.ticket?.isNone)).map (·.2.command) ++ m.waiting.map Prod.snd =
            every.map Prod.snd ∧ Mixed every (p.init.2 ++ (folded mode p p.init.1 seen).commands) ∧
          records.Sublist issued ∧ slots.Sublist issued ∧ issued.length = records.length + slots.length) :
      next.state.model = (folded mode p p.init.1 (seen ++ out.processed)).model ∧
        ∃ (issued : List (Owner × Commands.Receipt μ ε)) (every : List (Bool × Cmd μ ε)),
          (issued.filter (·.2.request.ticket?.isNone)).map (·.2.command) ++ next.waiting.map Prod.snd =
            every.map Prod.snd ∧ Mixed every (p.init.2 ++ (folded mode p p.init.1 (seen ++ out.processed)).commands) ∧
          (records ++ out.records.toList).Sublist issued ∧
          (slots ++ if m.clipboard.isNone then next.clipboard.toList else []).Sublist issued ∧
          issued.length = (records ++ out.records.toList).length +
            (slots ++ if m.clipboard.isNone then next.clipboard.toList else []).length := by
    obtain ⟨before,old,every,all,mixed,a,b,c⟩ := ih
    obtain ⟨after,new,all',a',b',c'⟩ := turn_run turn
    rw [model,before] at after all'
    rw [waiting] at all'
    rw [clip] at b' c'
    rw [folded_append]
    refine ⟨after,old ++ new,_,?_,(List.append_assoc ..) ▸ mixed.add p t _,a.append a',b.append b',?_⟩
    · rw [List.filter_append,List.map_append,List.append_assoc,all',← List.append_assoc,all]
      simp [Function.comp_def]
    · simp only [List.length_append,c,c']
      omega
  induction run with
  | start ok =>
    obtain ⟨t,first,eq,_,model,waiting,clip,_,_⟩ := start_ok ok
    have turn := resume_turn mode p t
    rw [← eq] at turn
    obtain ⟨after,new,all,a,b,c⟩ := turn_run turn
    rw [model] at after all
    rw [waiting] at all
    simp only [clip,Option.isNone_none,↓reduceIte] at b c
    have mixed : Mixed (p.init.2.map (false,·)) p.init.2 := by
      constructor
      · simp [List.filter_map,Function.comp_def]
      · intro x mem field
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        cases field
    exact ⟨after,new,_,by simpa [Function.comp_def] using all,mixed.add p t _,a,b,c⟩
  | step _ ok ih =>
    obtain ⟨_,t,errors,accepted,rfl,rfl⟩ := step_ok ok
    have admitted := accept_admitted accepted
    exact extend ((resume_turn mode p t).report errors.toArray) admitted.model admitted.waiting admitted.clipboard ih
  | resume _ ih => exact extend (resume_turn mode p _) rfl rfl rfl ih
  | host _ model _ _ waiting _ ih =>
    rw [model,waiting]
    exact ih

/-- The messages of the current input that are still to be processed: queued ones, and those that
found the queue full. -/
def Machine.load (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : Nat :=
  match m.turn? with
  | some (_,e,w) =>
    let incoming := Runtime.receiveInput p (m.single w) e
    incoming.state.queue.items.size + incoming.retry.length
  | none => 0

/-- The two inputs with which a turn is continued. They bring no new message. -/
def continues : HostInput μ ρ → Bool
  | .retry _ | .pump => true
  | _ => false

/-- One budget of a window that has the turn, and what stays for its next turn. -/
theorem resume_budget (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) (turn : m.turn? = some (o,e,w)) :
    let incoming := Runtime.receiveInput p (m.single w) e
    let part := Host.drain incoming.state
    let next := (resume p m mode).1
    let out := (resume p m mode).2
    out.processed = part.messages.map (o,·) ∧ out.events = incoming.events.map (o,·) ∧
    (¬m.settles p → next.busy = true ∧
      next.todo = (if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: m.todo.tail
        else if !part.state.queue.items.isEmpty then (o,.pump) :: m.todo.tail else m.todo.tail) ∧
      ∃ v, next.state.windows[o]? = some v ∧ v.host.queue = part.state.queue) := by
  have all := resume_turn mode p m
  obtain ⟨processed,events,todo,v,there,queue,_⟩ := serve_some (mode := mode) (p := p) turn
  refine ⟨all.processed.1.trans processed,all.processed.2.trans events,fun more => ?_⟩
  obtain ⟨_,_,eq⟩ := all.unfinished more
  have busy := (not_congr (serve_busy mode p m)).mpr more
  rw [eq]
  exact ⟨by simpa using busy,todo,v,there,queue⟩

/-- A continued input either ends or has fewer messages left. -/
theorem resume_progress (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) (turn : m.turn? = some (o,e,w))
    (more : continues e = true) (capacity : 0 < lim.eventQueue) (budget : 0 < lim.msgsPerFrame)
    (rest : ¬m.settles p) :
    let next := (resume p m mode).1
    next.todo = m.todo.tail ∨
    (∃ e' v, next.turn? = some (o,e',v) ∧ continues e' = true ∧ next.todo = (o,e') :: m.todo.tail) ∧
      next.load p < m.load p := by
  intro next
  obtain ⟨_,_,left⟩ := resume_budget mode p m o e w turn
  obtain ⟨_,todo,v,there,queue⟩ := left rest
  change next.todo = _ at todo
  change next.state.windows[o]? = _ at there
  have load : m.load p = (Runtime.receiveInput p (m.single w) e).state.queue.items.size +
      (Runtime.receiveInput p (m.single w) e).retry.length := by simp only [Machine.load,turn]
  have full : (Runtime.receiveInput p (m.single w) e).retry ≠ [] →
      (Runtime.receiveInput p (m.single w) e).state.queue.items.size = lim.eventQueue := by
    cases e <;> simp only [continues,Bool.false_eq_true] at more
    · exact (Host.partition _ _).2
    · intro h; exact absurd rfl h
  generalize Runtime.receiveInput p (m.single w) e = incoming at *
  have ord := congrArg List.length (Host.drain_order incoming.state).1
  have count : (Host.drain incoming.state).items.size =
      min lim.msgsPerFrame incoming.state.queue.items.size :=
    (incoming.state.queue.drain_spec lim.msgsPerFrame).1
  simp only [List.length_append,Array.length_toList] at ord
  -- What the next turn offers is exactly what this one left.
  have offer (xs : List (Host.Pending μ)) (h : next.todo = (o,.retry xs) :: m.todo.tail) :
      next.load p = (Host.drain incoming.state).state.queue.items.size + xs.length := by
    have : next.turn? = some (o,.retry xs,v) := by simp [Machine.turn?,h,there]
    simp only [Machine.load,this]
    have := congrArg List.length (Host.offer_order (next.single v).dispatchHost xs)
    simp only [List.length_append,Array.length_toList] at this
    rw [← queue]
    exact this
  split at todo
  · rename_i some
    have some : incoming.retry ≠ [] := by simpa using some
    have := full some
    refine .inr ⟨⟨_,v,by simp [Machine.turn?,todo,there],rfl,todo⟩,?_⟩
    rw [offer _ todo,load]
    omega
  · split at todo
    · rename_i some
      have nz : (Host.drain incoming.state).state.queue.items.size ≠ 0 := by
        simpa [Array.isEmpty] using some
      have turn' : next.turn? = Option.some (o,.pump,v) := by simp [Machine.turn?,todo,there]
      refine .inr ⟨⟨_,v,turn',rfl,todo⟩,?_⟩
      have : next.load p = (Host.drain incoming.state).state.queue.items.size := by
        simp only [Machine.load,turn']
        rw [← queue]
        rfl
      rw [this,load]
      omega
    · exact .inl todo

/-- The declared windows are always those of one value that the model had, now or earlier. -/
theorem Run.source {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {m : Machine σ μ ε ρ lim}
    {seen : List (Owner × μ)} {records slots : List (Owner × Commands.Receipt μ ε)}
    (run : Run p mode m seen records slots) :
    ∃ past, past <+: seen ∧
      p.windows (folded mode p p.init.1 past).model lim m.state.cfg.context.scale = .ok m.state.declared := by
  have extend {m t next : Machine σ μ ε ρ lim} {out : Output μ ε} {seen records slots}
      (run : Run p mode next (seen ++ out.processed) records slots) (turn : Turn mode p t next out)
      (declared : t.state.declared = m.state.declared)
      (scale : t.state.cfg.context.scale = m.state.cfg.context.scale)
      (ih : ∃ past, past <+: seen ∧ p.windows (folded mode p p.init.1 past).model lim
        m.state.cfg.context.scale = .ok m.state.declared) :
      ∃ past, past <+: seen ++ out.processed ∧ p.windows (folded mode p p.init.1 past).model lim
        next.state.cfg.context.scale = .ok next.state.declared := by
    rw [turn.cfg,scale]
    rcases turn.source with same | new
    · obtain ⟨past,before,ok⟩ := ih
      exact ⟨past,before.trans (List.prefix_append _ _),by rw [same,declared]; exact ok⟩
    · rw [run.exact.1,scale] at new
      exact ⟨_,List.prefix_refl _,new⟩
  induction run with
  | @start cfg serialize m out ok =>
    have all := (Run.start (p := p) (mode := mode) ok).exact.1
    obtain ⟨t,_,eq,_,_,_,_,_,_,declared,_⟩ := start_ok ok
    have turn := resume_turn mode p t
    rw [← eq] at turn
    rw [turn.cfg]
    rcases turn.source with same | new
    · exact ⟨[],List.nil_prefix,by rw [same]; simpa [folded,application_nil] using declared⟩
    · rw [all] at new
      exact ⟨_,List.prefix_refl _,new⟩
  | step before ok ih =>
    have run := before.step ok
    obtain ⟨_,t,errors,accepted,rfl,rfl⟩ := step_ok ok
    have admitted := accept_admitted accepted
    exact extend run ((resume_turn mode p t).report errors.toArray) admitted.declared admitted.scale ih
  | resume before ih => exact extend before.resume (resume_turn mode p _) rfl rfl ih
  | host _ _ declared scale _ _ ih =>
    rw [declared,scale]
    exact ih

namespace Restricted

variable {cfg : Profile} {P : Commands.Receipt μ ε → Prop}

/-- The three sources of restricted decisions, before or after redaction. -/
structure Rules (cfg : Profile) (lim : Limits) (P : Commands.Receipt μ ε → Prop) : Prop where
  denied : ∀ e, P (denial e)
  paste : Capability.fieldPaste ∈ cfg.policy.grants → ∀ ticket, P (.paste ticket)
  issued : ∀ judge (x : Owner × Commands.Receipt μ ε), Authentic (lim := lim) judge x →
    Capability.command x.2.command ∈ cfg.policy.grants → P x.2

/-- Both paths a decision can take out of dispatch. -/
def Carries (P : Commands.Receipt μ ε → Prop) (m : Machine σ μ ε ρ lim) (a : Output μ ε) : Prop :=
  (∀ x ∈ m.clipboard, P x.2) ∧ ∀ x ∈ a.records.toList, P x.2

private theorem delivered_all {s t : Option (Owner × Commands.Receipt μ ε)} {rs xs : List _}
    (old : ∀ x ∈ s, P x.2) (made : ∀ x ∈ xs, P (x : Owner × Commands.Receipt μ ε).2)
    (d : Delivered s xs rs t) : (∀ x ∈ t, P x.2) ∧ ∀ x ∈ rs, P x.2 := by
  rcases d with ⟨rfl,rfl⟩ | ⟨_,before,r,after,rfl,rfl,rfl,_⟩
  · exact ⟨old,made⟩
  · constructor
    · intro x hx
      cases Option.some.inj (Option.mem_def.mp hx)
      exact made _ (by simp)
    · intro x hx
      exact made _ (by simp only [List.mem_append,List.mem_cons]; exact
        (List.mem_append.mp hx).imp_right Or.inr)

/-- The ordinary and last-close restricted flush preserve both paths. -/
theorem flush_carries (rules : Rules cfg lim P) (m : Machine σ μ ε ρ lim) (a : Output μ ε)
    (old : Carries P m a) :
    let b := checkedFlush cfg.policy m a
    Carries P b.1 b.2 := by
  obtain ⟨trace,rs,_,checked,records,d,auth,_⟩ := flush_order cfg.policy m a
  obtain ⟨slot,added⟩ := delivered_all old.1 (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have c := checked y hy
    unfold Classified at c
    split at c
    · rename_i h
      exact rules.issued _ _ (auth y hy) (by dsimp only; rw [c]; exact h)
    · dsimp only
      rw [c]
      exact rules.denied _) d
  refine ⟨slot,fun x hx => ?_⟩
  rw [records] at hx
  exact (List.mem_append.mp hx).elim (old.2 x) (added x)

private theorem fold_records {α : Type} (f : Posting μ ε ρ lim → α → Posting μ ε ρ lim)
    (same : ∀ a x, (f a x).out.records = a.out.records) (xs : List α) (a : Posting μ ε ρ lim) :
    (xs.foldl f a).out.records = a.out.records := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (same _ _)

private theorem publish_carries (rules : Rules cfg lim P) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (old : Carries P m a) :
    let b := publishWith (checkedFlush cfg.policy) mode p m a
    Carries P b.1 b.2 := by
  unfold publishWith
  generalize decide p m = r
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only
  generalize (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
    if (m.changed && failed.isNone || !m.added.isEmpty) = true then
      Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
    else m.state.subscriptions) = subs
  generalize (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) ||
    !m.added.isEmpty) = true then register m.state subs else (m.state,[])) = base
  obtain ⟨base,errs⟩ := base
  dsimp only
  generalize ho : ({a with
    removed := if m.added.isEmpty then delta.removed else []
    added := m.added.filter delta.state.live ++ delta.added
    errors := a.errors ++ (failed.toList ++ errs).toArray} : Output μ ε) = out
  rw [← Array.foldl_toList]
  generalize hd : slots.toList.foldl _ _ = done
  have records : done.out.records = a.records := by
    rw [← hd,fold_records _ (by intro b x; unfold Posting.show; dsimp only; split <;> rfl),
      fold_records _ (by intro b x; unfold Posting.remove; split; · rfl
                         dsimp only; split <;> rfl),← ho]
  have keep : ∀ x ∈ done.out.records.toList, P x.2 := records.symm ▸ old.2
  repeat' split
  all_goals first | exact ⟨old.1,keep⟩ | exact flush_carries rules _ _ ⟨old.1,keep⟩

private theorem flow_carries (rules : Rules cfg lim P) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (a : Machine σ μ ε ρ lim × Output μ ε) (old : Carries P a.1 a.2) :
    let b := advanceWith (checkedFlush cfg.policy) p mode a
    Carries P b.1 b.2 := by
  unfold advanceWith
  dsimp only
  split
  · exact old
  have h := flush_carries rules _ _ old
  dsimp only at h
  generalize checkedFlush cfg.policy a.1 a.2 = b at *
  split
  · exact h
  · exact publish_carries rules mode p _ _ h

private theorem advance_carries (rules : Rules cfg lim P) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) (slot : ∀ x ∈ m.clipboard, P x.2) :
    let b := advanceWith (checkedFlush cfg.policy) p mode (stage cfg mode p m)
    Carries P b.1 b.2 := by
  obtain ⟨empty,same,_⟩ := stage_order cfg mode p ⟨m⟩
  dsimp only at empty same
  exact flow_carries rules p mode _ ⟨by rw [same]; exact slot,by simp [empty]⟩

private theorem ask_carries (rules : Rules cfg lim P) (m : Machine σ μ ε ρ lim)
    (a : Output μ ε) (old : Carries P m a) :
    let b := checkedAsk cfg.policy m a
    Carries P b.1 b.2 := by
  by_cases yes : Capability.fieldPaste ∈ cfg.policy.grants
  · obtain ⟨slot,pastes,rs,asked,eq,d,_⟩ := ask_spec m a
    obtain ⟨pending,added⟩ := delivered_all old.1 (by
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact rules.paste yes _) d
    simp only [checkedAsk,Capability.Policy.check,yes,↓reduceIte,eq]
    refine ⟨pending,fun x hx => ?_⟩
    simp only [Array.toList_append,List.mem_append] at hx
    exact hx.elim (old.2 x) (added x)
  · obtain ⟨same,h⟩ := ask_denied cfg.policy m a yes
    dsimp only
    split at h
    · rw [h]; exact old
    split at h
    · rw [h]; exact ⟨old.1,old.2⟩
    refine ⟨by rw [same]; exact old.1,fun x hx => ?_⟩
    rw [h.2] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact old.2 x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact rules.denied _

/-- Every restricted budget, including a retry and any final publication. -/
theorem resume_carries (rules : Rules cfg lim P) (p : Program σ μ ε ρ)
    (s : Session cfg σ μ ε ρ lim) (mode : Runtime.Mode μ)
    (slot : ∀ x ∈ s.machine.clipboard, P x.2) :
    let b := Restricted.resume p s mode
    Carries P b.1.machine b.2 ∧ (b.2.cancelTasks.isEmpty = false →
      Capability.task ∈ cfg.policy.grants) := by
  have h := ask_carries rules _ _ (advance_carries rules p s.machine mode slot)
  unfold Restricted.resume
  dsimp only at h ⊢
  generalize checkedAsk _ _ _ = b at *
  have cancels : (release cfg b.2).cancelTasks.isEmpty = false →
      Capability.task ∈ cfg.policy.grants := by
    simp only [release]
    split
    · exact fun _ => by assumption
    · intro bad; contradiction
  refine ⟨⟨h.1,fun x hx => ?_⟩,cancels⟩
  simp only [release,Array.toList_map] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  unfold redact
  split
  · exact rules.denied _
  · exact h.2 _ hy

/-- The backend adapter is the same budget on the supplied machine. -/
theorem resumeMachine_session (cfg : Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    ∃ s : Session cfg σ μ ε ρ lim, s.machine = m ∧
      resumeMachine cfg p m mode =
        ((Restricted.resume p s mode).1.machine,(Restricted.resume p s mode).2) :=
  ⟨⟨m⟩,rfl,rfl⟩

/-- Startup executes a restricted budget with an initially empty slot. -/
theorem start_resume {p : Program σ μ ε ρ} {config : Runtime.Config μ lim} {mode : Runtime.Mode μ}
    {serialize : Bool} {next : Session cfg σ μ ε ρ lim} {out : Output μ ε}
    (ok : Restricted.start cfg p config mode serialize = .ok (next,out)) :
    ∃ s : Session cfg σ μ ε ρ lim, s.machine.clipboard = none ∧
      (next,out) = Restricted.resume p s mode := by
  simp only [Restricted.start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | exact ⟨_,rfl,(Except.ok.inj ok).symm⟩

end Restricted

/-- The backend input adapter admits an input without changing the slot,
runs a restricted continuation, and only prepends admission diagnostics. -/
theorem Restricted.stepMachine_resume {cfg : Restricted.Profile} {p : Program σ μ ε ρ}
    {m next : Machine σ μ ε ρ lim} {input : Input μ ρ} {mode : Runtime.Mode μ}
    {out : Output μ ε} (ok : Restricted.stepMachine cfg p m input mode = .ok (next,out)) :
    ∃ t errors a, accept m input = .ok (t,errors) ∧ t.clipboard = m.clipboard ∧
      Restricted.resumeMachine cfg p t mode = (next,a) ∧
      out = {a with errors := errors.toArray ++ a.errors} := by
  simp only [Restricted.stepMachine,Restricted.step,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i stepOk
  split at stepOk <;> try contradiction
  split at stepOk <;> try contradiction
  split at stepOk <;> try contradiction
  rename_i accepted
  cases stepOk
  cases ok
  exact ⟨_,_,_,accepted,(accept_admitted accepted).clipboard,rfl,rfl⟩

namespace History

/-- The command function used at both drain sites, including the last
close. The restricted caller retains its original policy throughout. -/
def flushCommands (profile : Option Restricted.Profile) :
    Machine σ μ ε ρ lim → Output μ ε → Machine σ μ ε ρ lim × Output μ ε :=
  match profile with
  | none => flush
  | some cfg => Restricted.checkedFlush cfg.policy

/-- Ordinary commands keep their identity. Restricted refusals keep the source
in the proof trace while releasing a payload-free denial. -/
def classified (profile : Option Restricted.Profile) (x : Restricted.Decision μ ε) : Prop :=
  match profile with
  | none => x.2.2.command = x.2.1
  | some cfg => Restricted.Classified cfg.policy x

/-- The exact remaining head could not execute against the resulting state.
A restricted refusal is consumed, never left as a blocked command. -/
def blocked (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim)
    (out : Output μ ε) (x : Owner × Cmd μ ε) : Prop :=
  match profile with
  | none => issueOne m.serializeClipboard ⟨m.state,m.clipboard,out⟩ x.1 x.2 = none
  | some cfg => Restricted.Blocked cfg.policy m out x

/-- The source, ordered decisions and unchanged history of a command drain
before any publication. The original receipt is observed before redaction.
A newly occupied transfer slot accounts for exactly one accepted decision. -/
structure Issued (profile : Option Restricted.Profile) (m next : Machine σ μ ε ρ lim)
    (before after : Output μ ε) : Prop where
  serial : next.state.serial = m.state.serial
  roster : next.state.roster = m.state.roster
  global : next.state.global = m.state.global
  clocks : ∀ o : Owner, (next.state.windows[o]?).map (·.host.clock) =
    (m.state.windows[o]?).map (·.host.clock)
  routes : ∀ o : Owner, (next.state.windows[o]?).map (·.host.route) =
    (m.state.windows[o]?).map (·.host.route)
  events : after.events = before.events
  processed : after.processed = before.processed
  closed : (∀ o, m.state.roster.live o = false) → next.state.windows = m.state.windows
  decisions : ∃ trace : List (Restricted.Decision μ ε), ∃ rs,
    trace.map (fun x => (x.1,x.2.1)) ++ next.waiting = m.waiting ∧
    after.records.toList = before.records.toList ++ rs ∧
    Delivered m.clipboard (trace.map fun x => (x.1,x.2.2)) rs next.clipboard ∧
    ∀ x ∈ trace, classified profile x ∧ Authentic m.state.liveRoute (x.1,x.2.2)
  suffix : ∀ x, next.waiting.head? = some x → blocked profile next after x
  cfg : next.state.cfg = m.state.cfg
  hosts : ∀ o : Owner, (next.state.windows[o]?).map (·.cfg.host) =
    (m.state.windows[o]?).map (·.cfg.host)
  slot : SlotFits lim m.clipboard → SlotFits lim next.clipboard
  declared : next.state.declared = m.state.declared
  idle : (∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.queue.items = #[]) →
    ∀ (o : Owner) w, next.state.windows[o]? = some w → w.host.queue.items = #[]
  renewals : (∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.queue.items = #[]) →
    ∀ o : Owner, (next.state.windows[o]?).map (·.renewal) = (m.state.windows[o]?).map (·.renewal)
  wants : ∀ o : Owner, (m.state.windows[o]?).any (·.dirty) = true → (next.state.windows[o]?).any (·.dirty) = true
  changed : next.changed = m.changed
  model : next.state.model = m.state.model

/-- Every successful issue, blocked suffix, policy refusal, retired command
and slot placement preserves the per-owner routes, clocks and global allocator.
This applies without an idle or live-roster hypothesis. -/
theorem issue_history (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    let b := flushCommands profile m a
    Issued profile m b.1 a b.2 := by
  cases profile with
  | none =>
    dsimp only [flushCommands]
    rw [flush_eq]
    obtain ⟨issued,order,ran,stuck⟩ :=
      issueAll_ran m.serializeClipboard ⟨m.state,m.clipboard,a⟩ m.waiting
    obtain ⟨rs,records,delivered⟩ := ran.records
    have events := congrArg Output.events ran.rest
    have processed := congrArg Output.processed ran.rest
    refine ⟨ran.serial,ran.roster,ran.global,ran.clock,ran.route,
      events,processed,fun dead => (ran.closed dead).1,?_,?_,ran.cfg,ran.hosts,ran.slot,ran.declared,ran.idle,ran.renewals,ran.wants,rfl,ran.model⟩
    · refine ⟨issued.map (fun x => (x.1,x.2.command,x.2)),rs,?_,records,?_,?_⟩
      · simpa [Function.comp_def,Machine.waiting] using order
      · rw [List.map_map]
        change Delivered _ (issued.map id) _ _
        rw [List.map_id]
        exact delivered
      · intro x mem
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
        exact ⟨rfl,ran.authorized r hr⟩
    · intro x h
      apply stuck x
      simpa [Machine.waiting] using h
  | some cfg =>
    dsimp only [flushCommands]
    rw [Restricted.checkedFlush_eq]
    obtain ⟨trace,order,checked,ran,stuck⟩ :=
      Restricted.issue_ran cfg.policy m.serializeClipboard ⟨m.state,m.clipboard,a⟩ m.waiting
    obtain ⟨rs,records,delivered⟩ := ran.records
    have events := congrArg Output.events ran.rest
    have processed := congrArg Output.processed ran.rest
    refine ⟨ran.serial,ran.roster,ran.global,ran.clock,ran.route,
      events,processed,fun dead => (ran.closed dead).1,⟨trace,rs,?_,records,delivered,?_⟩,?_,
      ran.cfg,ran.hosts,ran.slot,ran.declared,ran.idle,ran.renewals,ran.wants,rfl,ran.model⟩
    · simpa [Machine.waiting] using order
    · intro x mem
      exact ⟨checked x mem,ran.authorized _ (List.mem_map.mpr ⟨x,mem,rfl⟩)⟩
    · intro x h
      apply stuck x
      simpa [Machine.waiting] using h

/-- Why a command waits: its window lives, and either the clipboard slot is taken or the table of its own
kind in that window is full. -/
def Held (m : Machine σ μ ε ρ lim) (x : Owner × Cmd μ ε) : Prop :=
  ∃ w, m.state.windows[x.1]? = some w ∧ m.state.roster.live x.1 = true ∧
    ((m.serializeClipboard = true ∧ m.clipboard.isSome = true ∧ Clipboard.command x.2 = true) ∨
      Commands.Full w.host.route.activation.now w.host.commands x.2)

private theorem issueOne_held (m : Machine σ μ ε ρ lim) (a : Output μ ε) (x : Owner × Cmd μ ε)
    (stuck : issueOne m.serializeClipboard ⟨m.state,m.clipboard,a⟩ x.1 x.2 = none) : Held m x := by
  unfold issueOne at stuck
  dsimp only at stuck
  split at stuck
  · rename_i w found
    obtain ⟨there,live⟩ := Option.filter_eq_some_iff.mp found
    refine ⟨w,there,live,?_⟩
    split at stuck
    · rename_i taken
      simp only [Bool.and_eq_true] at taken
      exact .inl ⟨taken.1.1,taken.1.2,taken.2⟩
    split at stuck
    · contradiction
    · split at stuck
      · rename_i left
        rw [commandWork_issued] at left
        have full := Commands.run_full (by simpa using left)
        right
        cases c : x.2 <;> rw [c] at full <;> exact full
      · contradiction
  · split at stuck <;> contradiction

/-- A command that waits has such a reason, under either kind of runtime. -/
theorem blocked_held {profile : Option Restricted.Profile} {m : Machine σ μ ε ρ lim} {a : Output μ ε}
    {x : Owner × Cmd μ ε} (stuck : blocked profile m a x) : Held m x := by
  cases profile with
  | none => exact issueOne_held m a x stuck
  | some cfg => exact issueOne_held m a x stuck.2

/-- Every attempt makes progress. What waits afterwards is a suffix of what waited before, its first
command has a reason to wait in the new state, and it is shorter unless the first command was held. -/
theorem flush_progress (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    let next := (flushCommands profile m a).1
    next.waiting <:+ m.waiting ∧
    (∀ x, next.waiting.head? = some x → Held next x) ∧
    ∀ x, m.waiting.head? = some x → ¬ Held m x → next.waiting.length < m.waiting.length := by
  have all := issue_history profile m a
  obtain ⟨trace,_,order,_⟩ := all.decisions
  refine ⟨⟨_,order⟩,fun x h => blocked_held (all.suffix x h),fun x head free => ?_⟩
  have goes : issueOne m.serializeClipboard ⟨m.state,m.clipboard,a⟩ x.1 x.2 ≠ none :=
    fun stuck => free (issueOne_held m a x stuck)
  obtain ⟨rest,cons⟩ : ∃ rest, m.waiting = x :: rest := by
    cases eq : m.waiting with
    | nil => rw [eq] at head; contradiction
    | cons y rest => rw [eq] at head; cases head; exact ⟨rest,rfl⟩
  have shorter : (flushCommands profile m a).1.waiting <:+ rest := by
    cases profile with
    | none =>
      dsimp only [flushCommands]
      rw [flush_eq,cons]
      cases one : issueOne m.serializeClipboard ⟨m.state,m.clipboard,a⟩ x.1 x.2 with
      | none => exact absurd one goes
      | some f =>
        obtain ⟨issued,order,_⟩ := issueAll_ran m.serializeClipboard f rest
        exact ⟨issued.map fun x => (x.1,x.2.command),by simpa [issueAll,one,Machine.waiting] using order⟩
    | some cfg =>
      dsimp only [flushCommands]
      rw [Restricted.checkedFlush_eq,cons]
      by_cases grant : Capability.command x.2 ∈ cfg.policy.grants
      · cases one : issueOne m.serializeClipboard ⟨m.state,m.clipboard,a⟩ x.1 x.2 with
        | none => exact absurd one goes
        | some f =>
          obtain ⟨trace,order,_⟩ := Restricted.issue_ran cfg.policy m.serializeClipboard f rest
          exact ⟨trace.map fun x => (x.1,x.2.1),by
            simpa [Restricted.issue,Capability.Policy.check,grant,one,Machine.waiting] using order⟩
      · obtain ⟨trace,order,_⟩ := Restricted.issue_ran cfg.policy m.serializeClipboard
          {(⟨m.state,m.clipboard,a⟩ : Flow σ μ ε lim) with
            out := Restricted.refuse a x.1 (Capability.command x.2)} rest
        exact ⟨trace.map fun x => (x.1,x.2.1),by
          simpa [Restricted.issue,Capability.Policy.check,grant,Machine.waiting] using order⟩
  have := shorter.length_le
  rw [cons,List.length_cons]
  omega

/-- The actual publication decision after the first flush. A last close
can invoke the same command function a second time. -/
def publication (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :=
  if quiet m then (m,a) else publishWith (flushCommands profile) mode p m a

/-- The state that determines the output schedule. A busy message drain
skips both command issue and publication. -/
def beforeOutput (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (portion : Machine σ μ ε ρ lim × Output μ ε) :=
  if portion.1.busy then portion else
    let b := flushCommands profile portion.1 portion.2
    publication profile mode p b.1 b.2

/-- Complete the supplied staging result with the selected runtime's
actual command, publication, scheduling, paste and output functions. -/
def afterStage (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (portion : Machine σ μ ε ρ lim × Output μ ε) :=
  let (m,a) := advanceWith (flushCommands profile) p mode portion
  match profile with
  | none => ask m a
  | some cfg =>
    let (next,out) := Restricted.checkedAsk cfg.policy m a
    (next,Restricted.release cfg out)

/-- Keep the complete ordered owner and receipt pair, not just the
token. The command and accepted operation include the original payload. -/
def isPrivileged (x : Owner × Commands.Receipt μ ε) : Bool :=
  x.2.request matches .privileged ..

/-- The exact accepted privileged receipts in the public report. -/
def privilegedRecords (out : Output μ ε) : List (Owner × Commands.Receipt μ ε) :=
  out.records.toList.filter isPrivileged

/-- An accepted request remains unchanged, even when neighboring denied
commands are redacted. The map preserves repeated equal occurrences. -/
theorem release_privileged (cfg : Restricted.Profile) (out : Output μ ε) :
    privilegedRecords (Restricted.release cfg out) = privilegedRecords out := by
  simp only [privilegedRecords,Restricted.release,Array.toList_map]
  induction out.records.toList with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filter_cons,ih]
    cases req : x.2.request <;> simp [Restricted.redact,isPrivileged,req,Restricted.denial]

private theorem ask_privileged (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    privilegedRecords (ask m out).2 = privilegedRecords out := by
  unfold ask
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · split <;> rfl
  · simp [privilegedRecords,List.filter_map,Function.comp_def,isPrivileged,Commands.Receipt.paste]

/-- Pointer changes, wakeup and exit scheduling, field ticket selection
and public refusal handling never change a ledger or schedule a new input.
Only an actual field ticket can newly occupy the transfer slot here. -/
structure Scheduled (before after : Machine σ μ ε ρ lim × Output μ ε) : Prop where
  state : after.1.state = before.1.state
  todo : after.1.todo = before.1.todo
  waiting : after.1.waiting = before.1.waiting
  events : after.2.events = before.2.events
  processed : after.2.processed = before.2.processed
  clipboard : after.1.clipboard = before.1.clipboard ∨
    (before.1.clipboard = none ∧ ∃ o ticket, (o,ticket) ∈ before.1.pastes ∧
      after.1.clipboard = some (o,.paste ticket))
  privileged : privilegedRecords after.2 = privilegedRecords before.2
  changed : after.1.changed = before.1.changed
  reopen : after.1.reopen = before.1.reopen

/-- An empty slot may acquire a field ticket here. A privileged clipboard
write is neither created nor lost during scheduling. -/
theorem Scheduled.privileged_slot {before after : Machine σ μ ε ρ lim × Output μ ε}
    (h : Scheduled before after) :
    after.1.clipboard.filter isPrivileged = before.1.clipboard.filter isPrivileged := by
  rcases h.clipboard with eq | ⟨free,_,_,_,slot⟩
  · rw [eq]
  · rw [slot,free]; rfl

private theorem ordinaryAsk (m : Machine σ μ ε ρ lim) (out : Output μ ε) :
    Scheduled (m,out) (ask m out) := by
  have exactRecords := ask_privileged m out
  obtain ⟨clip,pastes,rs,tickets,eq,delivered,less,_⟩ := ask_spec m out
  rw [eq] at exactRecords ⊢
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,exactRecords,rfl,rfl⟩
  rcases delivered with ⟨_,same⟩ | ⟨free,pre,x,post,issued,_,stored,_⟩
  · exact .inl same
  have mem : x ∈ tickets.map (fun y => (y.1,Commands.Receipt.paste (ε := ε) y.2)) := by
    rw [issued]; simp
  obtain ⟨⟨o,ticket⟩,there,rfl⟩ := List.mem_map.mp mem
  exact .inr ⟨free,o,ticket,less.subset (List.mem_append_left _ there),stored⟩

private theorem checkedAsk (cfg : Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    Scheduled (m,a) (Restricted.checkedAsk cfg.policy m a) := by
  have keep (cap : Capability) (live : List (Owner × Nat)) (out : Output μ ε) :
      let final := live.foldl (fun v x => Restricted.refuse v x.1 cap) out
      final.events = out.events ∧ final.processed = out.processed ∧
        privilegedRecords final = privilegedRecords out := by
    induction live generalizing out with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨events,processed,records⟩ := ih (Restricted.refuse out x.1 cap)
      refine ⟨events,processed,records.trans ?_⟩
      simp [privilegedRecords,Restricted.refuse,isPrivileged,Restricted.denial]
  simp only [Restricted.checkedAsk,Capability.Policy.check]
  split
  · exact ordinaryAsk _ _
  · split
    · exact ⟨rfl,rfl,rfl,rfl,rfl,.inl rfl,rfl,rfl,rfl⟩
    split
    · exact ⟨rfl,rfl,rfl,rfl,rfl,.inl rfl,rfl,rfl,rfl⟩
    · rename_i cap _ _ _
      have same := keep cap (m.pastes.filter (m.state.roster.live ·.1)) a
      exact ⟨rfl,rfl,rfl,same.1,same.2.1,.inl rfl,same.2.2,rfl,rfl⟩

private theorem checkedAsk_processed (cfg : Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (Restricted.checkedAsk cfg.policy m a).2.processed = a.processed := (checkedAsk cfg m a).processed

/-- Both output paths preserve the entire application state and actual
event history after publication, including early returns while busy. -/
theorem output_history (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (portion : Machine σ μ ε ρ lim × Output μ ε) :
    Scheduled (beforeOutput profile mode p portion) (afterStage profile mode p portion) := by
  let b := advanceWith (flushCommands profile) p mode portion
  have schedule : Scheduled (beforeOutput profile mode p portion) b ∧
      b.1.pastes = (beforeOutput profile mode p portion).1.pastes ∧
      b.1.clipboard = (beforeOutput profile mode p portion).1.clipboard := by
    simp only [b,advanceWith,beforeOutput,publication]
    split <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,.inl rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  have last : Scheduled b (afterStage profile mode p portion) := by
    cases profile with
    | none => exact ordinaryAsk _ _
    | some cfg =>
      have h := checkedAsk cfg b.1 b.2
      exact ⟨h.state,h.todo,h.waiting,h.events,h.processed,h.clipboard,
        (release_privileged cfg _).trans h.privileged,h.changed,h.reopen⟩
  obtain ⟨first,pastes,slot⟩ := schedule
  exact ⟨last.state.trans first.state,last.todo.trans first.todo,last.waiting.trans first.waiting,
    last.events.trans first.events,last.processed.trans first.processed,
    by rw [← slot,← pastes]; exact last.clipboard,
    last.privileged.trans first.privileged,last.changed.trans first.changed,
    last.reopen.trans first.reopen⟩

/-- No event of the display waits for its turn. What a budget leaves for the next one is the rest of the
messages, never the event itself. -/
def Calm (m : Machine σ μ ε ρ lim) : Prop := ∀ x ∈ m.todo, ∀ raw, x.2 ≠ .native raw

private theorem again_calm (o : Owner) (post : Runtime.Publication Unit μ lim) :
    ∀ x ∈ (again (ρ := ρ) o post).toList, ∀ raw, x.2 ≠ .native raw := by
  unfold again
  repeat' split
  all_goals simp

private theorem drainInput_calm (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) (incoming : Host.Output μ lim) (calm : Calm m) :
    Calm (drainInput mode p m o e w incoming).1 := by
  unfold Calm drainInput absorb
  dsimp only
  intro x mem
  split at mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact fun _ no => nomatch no
    · exact calm x mem
  split at mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact fun _ no => nomatch no
    · exact calm x mem
  · exact calm x mem

/-- The first part of a budget takes the event at the head of the queue and leaves none. -/
theorem serve_calm (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (rest : Calm {m with todo := m.todo.tail}) : Calm (serve mode p m).1 := by
  unfold serve
  split
  · rename_i none_
    intro x mem; rw [none_] at mem; cases mem
  · rename_i o e tail full
    rw [full] at rest
    dsimp only
    split
    · exact drainInput_calm _ _ _ _ _ _ _ rest
    · exact rest

/-- The same for the restricted runtime. -/
theorem stage_calm (cfg : Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (rest : Calm {m with todo := m.todo.tail}) :
    Calm (Restricted.stage cfg mode p m).1 := by
  unfold Restricted.stage
  split
  · rename_i none_
    intro x mem; rw [none_] at mem; cases mem
  · rename_i o e tail full
    rw [full] at rest
    split
    · exact drainInput_calm _ _ _ _ _ _ _ rest
    · exact rest

private theorem flush_todo (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (flushCommands profile m a).1.todo = m.todo := by cases profile <;> rfl

private theorem publication_calm (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (calm : Calm m) :
    Calm (publication profile mode p m a).1 := by
  unfold publication
  split
  · exact calm
  let P : Posting μ ε ρ lim → Prop := fun a => ∀ x ∈ a.todo, ∀ raw, x.2 ≠ .native raw
  have add (a : Posting μ ε ρ lim) (o post) (h : P a) : P (a.add o post) := by
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact again_calm o post x mem
    · exact h x mem
  have remove (old) (a : Posting μ ε ρ lim) (o) (h : P a) : P (a.remove old o) := by
    unfold Posting.remove
    split
    · exact h
    · dsimp only
      split <;> exact add _ _ _ h
  have show_ (failed changed native) (a : Posting μ ε ρ lim) (x) (h : P a) :
      P (a.show mode failed changed native x) := by
    unfold Posting.show
    dsimp only
    split <;> exact add _ _ _ h
  have gone (old) (xs : List Owner) (a : Posting μ ε ρ lim) (h : P a) :
      P (xs.foldl (Posting.remove old) a) := by
    induction xs generalizing a with
    | nil => exact h
    | cons x xs ih => exact ih _ (remove _ _ _ h)
  have done (failed changed native) (xs : Array (Slot μ × WindowState μ lim)) (a : Posting μ ε ρ lim) (h : P a) :
      P (xs.foldl (Posting.show mode failed changed native) a) := by
    rw [← Array.foldl_toList]
    generalize xs.toList = xs
    induction xs generalizing a with
    | nil => exact h
    | cons x xs ih => exact ih _ (show_ _ _ _ _ _ h)
  unfold publishWith
  dsimp only
  have all {failed changed native old xs ys} {out : Output μ ε} :=
    done failed changed native xs _ (gone old ys {out} (by intro x mem; cases mem))
  repeat' split
  all_goals first
    | exact fun x mem => all x (List.mem_reverse.mp mem)
    | (intro x mem; cases List.mem_singleton.mp mem; exact fun _ no => nomatch no)
    | (intro x mem; rw [flush_todo] at mem; exact all x (List.mem_reverse.mp mem))

/-- Nor does the rest of a budget leave one. -/
theorem afterStage_calm (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (portion : Machine σ μ ε ρ lim × Output μ ε) (calm : Calm portion.1) :
    Calm (afterStage profile mode p portion).1 := by
  unfold Calm
  rw [(output_history profile mode p portion).todo]
  unfold beforeOutput
  split
  · exact calm
  · exact publication_calm _ _ _ _ _ (by unfold Calm; rw [flush_todo]; exact calm)

/-- The reply to a command is a message. -/
theorem complete_calm {m t : Machine σ μ ε ρ lim} {o : Owner} {msg : Option μ}
    (ok : m.completeClipboard o msg = .ok t) (calm : Calm m) : Calm t := by
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · split at ok
    · rw [target_ok ok]
      intro x mem; cases List.mem_singleton.mp mem; exact fun _ no => nomatch no
    · cases ok; exact calm
  · cases ok; exact calm


theorem slot_live (s : WindowRoster.State) (ws : WindowSet μ) (c : Changes)
    (slot : Slot μ) (mem : slot ∈ (WindowRoster.reconcile s ws c).slots) :
    (WindowRoster.reconcile s ws c).state.live slot.owner = true := by
  have key := ((reconcile_slots s ws c).2 slot mem).2
  obtain ⟨w,_,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp eq
  simp only [WindowRoster.State.live,beq_iff_eq]
  rw [← key]
  exact ho

/-- The exact roster and slots used by publication, including the
fallback when a declaration or a new size fails validation. -/
def selection (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) := decide p m

/-- A retained slot has an exact prior lookup. Construction of a new
window requires that the lookup failed and the whole candidate succeeded. -/
structure Selected (s : State σ μ lim) (d : Delta μ)
    (slots : Array (Slot μ × WindowState μ lim)) (failure : Option Error) : Prop where
  source : ∃ ws : WindowSet μ, ∃ changes, d = WindowRoster.reconcile s.roster ws changes
  complete : failure = none → slots.toList.map Prod.fst = d.slots
  retained : ∀ slot ∈ d.slots, ∀ w, s.windows[slot.owner]? = some w →
    slot ∈ slots.toList.map Prod.fst
  live : ∀ x ∈ slots.toList, d.state.live x.1.owner = true
  lookup : ∀ x ∈ slots.toList, s.windows[x.1.owner]? = some x.2 ∨
    (failure = none ∧ s.windows[x.1.owner]? = none ∧ x.2.host.clock.now = s.global.clock.now ∧
      x.2.host.route.activation = Activation.State.initial.tick lim s.global.clock.now)

/-- Both branches of the actual publication decision supply the exact
prior lookup or a new ledger initialized at the application clock. -/
theorem decide_owners (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let r := selection p m
    Selected m.state r.2.1 r.2.2.1 r.2.2.2 := by
  unfold selection decide
  cases h : candidate p m with
  | ok z =>
    obtain ⟨ws,d,slots⟩ := z
    obtain ⟨_,rfl,arranged⟩ := candidate_ok p m ws d slots h
    have same := arrange_slots _ _ _ arranged
    refine ⟨⟨_,_,rfl⟩,fun _ => same,?_,?_,?_⟩
    · intro slot mem _ _
      exact same.symm ▸ mem
    · intro x hx
      have mem := List.mem_map_of_mem (f := Prod.fst) hx
      dsimp only at mem
      rw [same] at mem
      exact slot_live _ _ _ _ mem
    · exact arrange_all _ _ _ arranged
        (fun o w => m.state.windows[o]? = some w ∨
          ((none : Option Error) = none ∧ m.state.windows[o]? = none ∧
           w.host.clock.now = m.state.global.clock.now ∧
           w.host.route.activation = Activation.State.initial.tick lim m.state.global.clock.now))
        (fun _ _ _ miss => .inr ⟨rfl,miss,rfl,rfl⟩) (fun _ _ hit => .inl hit)
  | error err =>
    refine ⟨⟨_,_,rfl⟩,nofun,?_,?_,?_⟩
    · intro slot mem w stored
      dsimp only
      refine List.mem_map.mpr ⟨(slot,w),List.mem_filterMap.mpr
        ⟨(slot,m.state.windows[slot.owner]?),List.mem_map_of_mem mem,?_⟩,rfl⟩
      dsimp only
      rw [stored]
      rfl
    all_goals
      intro x mem
      dsimp only at mem
      obtain ⟨y,hy,eq⟩ := List.mem_filterMap.mp mem
      obtain ⟨slot,inSlots,rfl⟩ := List.mem_map.mp hy
      obtain ⟨w,there,rfl⟩ := Option.map_eq_some_iff.mp eq
    · exact slot_live _ _ _ _ inSlots
    · exact .inl there

private theorem open_domain (cfg : Runtime.Config μ lim) (slots : List (Slot μ))
    (a b : Std.HashMap Owner (WindowState μ lim)) (ok : openAll cfg slots a = .ok b)
    (o : Owner) : (∃ w, b[o]? = some w) ↔ (∃ w, a[o]? = some w) ∨ o ∈ slots.map Slot.owner := by
  induction slots generalizing a with
  | nil => cases ok; simp
  | cons slot rest ih =>
    simp only [openAll,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rw [ih _ ok,Std.HashMap.getElem?_insert]
    by_cases eq : slot.owner = o
    · simp [eq]
    · simp [eq,Ne.symm eq]

/-- The initialized machine before its first budget and publication. -/
structure Opened (m : Machine σ μ ε ρ lim) : Prop where
  todo : m.todo = []
  serial : m.state.serial = 0
  now : m.state.global.clock.now = 0
  roster : m.state.roster = (WindowRoster.reconcile empty m.state.declared).state
  domain : ∀ o : Owner, (∃ w, m.state.windows[o]? = some w) ↔
    o ∈ (WindowRoster.reconcile empty m.state.declared).slots.map Slot.owner
  fresh : ∀ (o : Owner) w, m.state.windows[o]? = some w →
    m.state.roster.live o = true ∧ w.host.clock.now = 0 ∧
    w.host.route.activation = Activation.State.initial.tick lim 0

private theorem opened (cfg : Runtime.Config μ lim) (ws : WindowSet μ)
    (windows : Std.HashMap Owner (WindowState μ lim))
    (ok : openAll cfg (WindowRoster.reconcile empty ws).slots ∅ = .ok windows)
    (model : σ) (serialize : Bool) (pending : List (Owner × Cmd μ ε)) :
    Opened (ρ := ρ) {
      state := {cfg,model,declared := ws,roster := (WindowRoster.reconcile empty ws).state,windows}
      serializeClipboard := serialize,added := (WindowRoster.reconcile empty ws).added,pending} := by
  have domain (o : Owner) : (∃ w, windows[o]? = some w) ↔
      o ∈ (WindowRoster.reconcile empty ws).slots.map Slot.owner := by
    rw [open_domain _ _ _ _ ok]; simp
  refine ⟨rfl,rfl,rfl,rfl,domain,?_⟩
  intro o w hit
  obtain ⟨slot,mem,rfl⟩ := List.mem_map.mp ((domain o).mp ⟨w,hit⟩)
  exact ⟨slot_live empty ws {} slot mem,openAll_fresh _ _ _ _ ok
    (fun v => v.host.clock.now = 0 ∧ v.host.route.activation = Activation.State.initial.tick lim 0)
    (fun _ _ => ⟨rfl,rfl⟩) (by simp) _ w hit⟩

/-- The production initialization up to the first budget, including
the first owner's queued commands. Both call sites below are related to
this projection, including every unsuccessful launch. -/
def seed (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serializeClipboard : Bool) :
    Result (Machine σ μ ε ρ lim) := do
  let (model,commands) := p.init
  let declared ← p.windows model lim cfg.context.scale
  let d := WindowRoster.reconcile empty declared
  let some first := d.added.head? | throw (.invalidArgument "empty window roster")
  let windows ← openAll cfg d.slots ∅
  let state : State σ μ lim := {cfg,model,declared,roster := d.state,windows}
  return {state,serializeClipboard,added := d.added,pending := commands.map (first,·)}

/-- Successful initialization establishes the exact storage domain and
empty ledgers before any command runs. -/
theorem seed_opened {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) : Opened m := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  exact opened _ _ _ success _ _ _

/-- Ordinary startup consists of initialization followed by the real first turn. -/
theorem start_seed (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (serialize : Bool) :
    start p cfg mode serialize = (seed p cfg serialize).map (fun m => resume p m mode) := by
  simp only [start,seed,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals rfl

/-- The restricted startup consumes exactly the same initialized state. -/
theorem restricted_seed (policy : Restricted.Profile) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool) :
    Restricted.start policy p cfg mode serialize =
      (seed p cfg serialize).map (fun m => Restricted.resume (cfg := policy) p ⟨m⟩ mode) := by
  simp only [Restricted.start,seed,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals rfl

/-- Recover the actual initialized machine on a successful ordinary launch. -/
theorem start_opened {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ}
    {serialize : Bool} {result : Machine σ μ ε ρ lim × Output μ ε}
    (h : start p cfg mode serialize = .ok result) :
    ∃ m, Opened m ∧ result = resume p m mode := by
  simp only [start,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i windows ok
  exact ⟨_,opened _ _ _ ok _ _ _,(Except.ok.inj h).symm⟩

/-- The restricted launch has the same initial ledger and owner assignment. -/
theorem restricted_opened {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ}
    {profile : Restricted.Profile} {serialize : Bool}
    {result : Restricted.Session profile σ μ ε ρ lim × Output μ ε}
    (h : Restricted.start profile p cfg mode serialize = .ok result) :
    ∃ m, Opened m ∧ result = Restricted.resume (cfg := profile) p ⟨m⟩ mode := by
  simp only [Restricted.start,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i windows ok
  exact ⟨_,opened _ _ _ ok _ _ _,(Except.ok.inj h).symm⟩

/-- A quiet return changes nothing. Every reconciliation installs the
selected roster while preserving the global serial and clock sample, even
if the final close causes a second command drain. -/
theorem publication_owners (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    let n := (publication profile mode p m a).1
    n.state.serial = m.state.serial ∧ n.state.global.clock.now = m.state.global.clock.now ∧
    (n = m ∨ n.state.roster = (selection p m).2.1.state) := by
  simp only [publication,selection]
  split
  · exact ⟨rfl,rfl,.inl rfl⟩
  unfold publishWith
  generalize decide p m = r
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only
  generalize (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
    if (m.changed && failed.isNone || !m.added.isEmpty) = true then
      Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
    else m.state.subscriptions) = subs
  generalize hb : (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) ||
    !m.added.isEmpty) = true then register m.state subs else (m.state,[])) = base
  have keep : base.1.serial = m.state.serial ∧ base.1.global.clock.now = m.state.global.clock.now := by
    rw [← hb]
    split
    · simp only [register]
      split <;> constructor <;> trivial
    · exact ⟨rfl,rfl⟩
  obtain ⟨base,errs⟩ := base
  dsimp only at keep ⊢
  generalize Array.foldl _ _ _ = done
  split
  · split
    · exact ⟨keep.1,keep.2,.inr rfl⟩
    · split
      · exact ⟨keep.1,keep.2,.inr rfl⟩
      · generalize hm : ({m with
          state := {base with declared := ws,roster := delta.state,windows := done.windows
                              stopping := m.state.stopping || delta.slots.isEmpty}
          todo := done.todo.reverse,changed := false,reopen := [],added := []} : Machine σ μ ε ρ lim) = n
        have ran := issue_history profile n done.out
        exact ⟨ran.serial.trans (by rw [← hm]; exact keep.1),by rw [ran.global,← hm]; exact keep.2,
          .inr (ran.roster.trans (by rw [← hm]))⟩
  · exact ⟨keep.1,keep.2,.inr rfl⟩

/-- The window left behind by shutdown when a retry or queued departure
still needs service. This is a stored state, never a new live slot. -/
def departure? (old : Std.HashMap Owner (WindowState μ lim)) (o : Owner) :
    Option (WindowState μ lim) := do
  let w ← old[o]?
  let post := Runtime.shutdown w
  if (again (ρ := Unit) o post).isSome then some post.state else none

private theorem again_some (o : Owner) (post : Runtime.Publication Unit μ lim) :
    (again (ρ := ρ) o post).isSome =
      (!post.retry.isEmpty || !post.state.host.queue.items.isEmpty) := by
  simp only [again]
  split
  · rename_i retry; simp [retry]
  · rename_i quiet; split <;> simp_all

/-- A departure retains exactly the closing owner's ledger and clock.
The existence of the stored state requires concrete work to service. -/
theorem departure_ledger (old : Std.HashMap Owner (WindowState μ lim)) (o : Owner)
    (next : WindowState μ lim) (hit : departure? old o = some next) :
    ∃ w, old[o]? = some w ∧ next = (Runtime.shutdown w).state ∧
      (!(Runtime.shutdown w).retry.isEmpty || !next.host.queue.items.isEmpty) = true ∧
      next.host.clock.now = w.host.clock.now ∧
      next.host.route.activation = w.host.route.activation := by
  cases found : old[o]? with
  | none => simp [departure?,found] at hit
  | some w =>
    simp only [departure?,found,bind,Option.bind,again_some] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨w,rfl,rfl,by assumption,Runtime.shutdown_activation w⟩

/-- The actual per-slot publication. Failure to validate the whole
declaration uses keepView, distinct from a failed individual paint. -/
def paint (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (x : Slot μ × WindowState μ lim) :=
  repaint mode failed changed native x.1.window x.2

/-- The sample is consumed only on a successful paint. Its value comes
from the selected window, even when the application clock has moved on. -/
theorem paint_ledger (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (x : Slot μ × WindowState μ lim) :
    let post := paint mode failed changed native x
    (failed = true → post.published = false) ∧
    post.state.host.clock.now = x.2.host.clock.now ∧
    post.state.host.route.activation = if post.published then
      x.2.host.route.activation.tick lim x.2.host.clock.now else x.2.host.route.activation := by
  simp only [paint,repaint]
  split
  · exact ⟨fun _ => rfl,rfl,rfl⟩
  · rename_i good
    refine ⟨fun bad => (good bad).elim,?_⟩
    split
    · exact Runtime.publishWindow_activation mode
        (offeredWindow changed x.2) x.1.window (native x.1.window.key)
    · exact ⟨rfl,rfl⟩

end History

-- Exact pointwise equations for folding the production postings. The
-- accumulator may already contain a window with the queried address.
private theorem Posting.remove_lookup (old : Std.HashMap Owner (WindowState μ lim))
    (a : Posting μ ε ρ lim) (o q : Owner) :
    (a.remove old o).windows[q]? =
      if o = q then History.departure? old o <|> a.windows[q]? else a.windows[q]? := by
  cases found : old[o]? with
  | none => simp [Posting.remove,History.departure?,found]
  | some w =>
    simp only [Posting.remove,History.departure?,found,bind,Option.bind,History.again_some]
    split
    · rw [Std.HashMap.getElem?_insert]
      simp only [Posting.add,beq_iff_eq]
      split <;> rfl
    · split <;> rfl

private theorem Posting.show_lookup (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (a : Posting μ ε ρ lim)
    (x : Slot μ × WindowState μ lim) (q : Owner) :
    (a.show mode failed changed native x).windows[q]? =
      if x.1.owner = q then some (History.paint mode failed changed native x).state else a.windows[q]? := by
  rw [(a.show_eq mode failed changed native x).1,Std.HashMap.getElem?_insert]
  simp only [beq_iff_eq,History.paint]

private theorem Posting.removed_lookup (old : Std.HashMap Owner (WindowState μ lim))
    (os : List Owner) (a : Posting μ ε ρ lim) (q : Owner) :
    (os.foldl (Posting.remove old) a).windows[q]? =
      if q ∈ os then History.departure? old q <|> a.windows[q]? else a.windows[q]? := by
  induction os generalizing a with
  | nil => simp
  | cons o os ih =>
    rw [List.foldl_cons,ih,Posting.remove_lookup]
    by_cases same : o = q
    · subst o
      cases History.departure? old q <;> by_cases mem : q ∈ os <;> simp [mem]
    · simp [same,Ne.symm same]

private theorem Posting.shown_lookup (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (xs : List (Slot μ × WindowState μ lim))
    (a : Posting μ ε ρ lim) (q : Owner) :
    (xs.foldl (Posting.show mode failed changed native) a).windows[q]? =
      match xs.reverse.find? (·.1.owner == q) with
      | some x => some (History.paint mode failed changed native x).state
      | none => a.windows[q]? := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.find?_append]
    cases xs.reverse.find? (·.1.owner == q) with
    | some y => rfl
    | none =>
      rw [Posting.show_lookup]
      by_cases same : x.1.owner = q <;> simp [same]

private theorem Posting.shown_noted (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (xs : List (Slot μ × WindowState μ lim))
    (a : Posting μ ε ρ lim) :
    Noted a.out (xs.foldl (Posting.show mode failed changed native) a).out := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,List.Sublist.refl _⟩
  | cons x xs ih => exact (a.show_eq mode failed changed native x).2.2.1.trans (ih _)

namespace History

/-- The last slot writing a particular full owner. Reconciliation already
enforces uniqueness. Looking from the end also describes arbitrary folds. -/
def paintedSlot? (slots : Array (Slot μ × WindowState μ lim)) (o : Owner) :=
  slots.toList.reverse.find? (·.1.owner == o)

/-- An actual selected slot, with its exact key and birth generation. -/
theorem paintedSlot_mem {slots : Array (Slot μ × WindowState μ lim)} {o : Owner}
    {x : Slot μ × WindowState μ lim} (hit : paintedSlot? slots o = some x) :
    x ∈ slots.toList ∧ x.1.owner = o :=
  ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some hit),by simpa using List.find?_some hit⟩

/-- The window map and output of the two production folds before the
last-close command decision. The callback response type is explicit. -/
def posted (ρ : Type) (s : State σ μ lim) (d : Delta μ)
    (slots : Array (Slot μ × WindowState μ lim)) (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (out : Output μ ε) :=
  let gone : Posting μ ε ρ lim := d.removed.foldl (Posting.remove s.windows) {out}
  let done := slots.foldl (Posting.show mode failed changed native) gone
  (done.windows,done.out)

/-- Exact lookup even if there was no prior state or no callback work.
The removal fold starts from an empty accumulator, not the old map. -/
theorem posted_lookup (ρ : Type) (s : State σ μ lim) (d : Delta μ)
    (slots : Array (Slot μ × WindowState μ lim)) (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (out : Output μ ε) (o : Owner) :
    (posted ρ s d slots mode failed changed native out).1[o]? =
      match paintedSlot? slots o with
      | some x => some (paint mode failed changed native x).state
      | none => if o ∈ d.removed then departure? s.windows o else none := by
  simp only [posted,paintedSlot?,← Array.foldl_toList,Posting.shown_lookup,Posting.removed_lookup]
  cases departure? s.windows o <;> simp

/-- Neither fold contributes a command receipt, input event or processed
message. The resulting frame and cancellation arrays may change. -/
theorem posted_output (ρ : Type) (s : State σ μ lim) (d : Delta μ)
    (slots : Array (Slot μ × WindowState μ lim)) (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (out : Output μ ε) :
    let result := (posted ρ s d slots mode failed changed native out).2
    result.records = out.records ∧ result.events = out.events ∧ result.processed = out.processed := by
  have gone := (remove_all (ρ := ρ) s.windows d.removed {out} (by simp [Posting.Kept])).2.1
  have noted := gone.trans (Posting.shown_noted mode failed changed native slots.toList _)
  simp only [posted,← Array.foldl_toList]
  rw [noted.rest]
  exact ⟨rfl,rfl,rfl⟩

/-- Whether the actual publication path returns immediately. -/
def publicationIdle (m : Machine σ μ ε ρ lim) := quiet m

/-- Then the program has declared nothing new, and no open window has to be drawn. -/
theorem publicationIdle_calm {m : Machine σ μ ε ρ lim} (idle : publicationIdle m = true) :
    m.changed = false ∧ ∀ (o : Owner) w, m.state.roster.live o = true → m.state.windows[o]? = some w → w.dirty = false := by
  simp only [publicationIdle,quiet,Bool.and_eq_true,Bool.not_eq_true'] at idle
  refine ⟨idle.1.1.1.1.2,fun o w live stored => ?_⟩
  have none_ := List.any_eq_false.mp idle.1.1.1.1.1 o (State.live_mem live)
  rw [stored] at none_
  simp only [Option.any_some,Bool.or_eq_true,not_or,Bool.not_eq_true] at none_
  exact none_.1.1.1

/-- Nor was it asked to open a window again. -/
theorem publicationIdle_reopen {m : Machine σ μ ε ρ lim} (idle : publicationIdle m = true) : m.reopen = [] := by
  simp only [publicationIdle,quiet,Bool.and_eq_true] at idle
  exact List.isEmpty_iff.mp idle.1.2

/-- Subscriptions supplied to repaint on the selected branch, including
shutdown and failed validation. -/
def publicationSubs (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (delta : Delta μ) (failure : Option Error) : List (Sub μ) :=
  if m.state.stopping || delta.slots.isEmpty then [] else
  if m.changed && failure.isNone || !m.added.isEmpty then
    Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
  else m.state.subscriptions

/-- A last-close drain may append decisions after repaint. Keep the
actual intermediate machine and records for subsequent authorization
checks. No live generation can supply a token in that branch. -/
structure PublicationOutput (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim)
    (a : Output μ ε) (result : Machine σ μ ε ρ lim × Output μ ε) : Prop where
  events : result.2.events = a.events
  processed : result.2.processed = a.processed
  drain : (result.2.records = a.records ∧ result.1.clipboard = m.clipboard ∧ result.1.waiting = m.waiting) ∨
    ∃ n b, b.records = a.records ∧ n.clipboard = m.clipboard ∧ n.waiting = m.waiting ∧
      (∀ o, n.state.roster.live o = false) ∧ result = flushCommands profile n b

/-- The folds run exactly when publication is not quiet. The command
drain on last close can update tasks and effects but cannot overwrite
any stored departure. No liveness or well-formedness premise is needed. -/
theorem publication_map (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    let result := publication profile mode p m a
    let r := selection p m
    PublicationOutput profile m a result ∧
    if publicationIdle m then result = (m,a) else
      result.1.state.roster = r.2.1.state ∧
      ∃ out : Output μ ε, result.1.state.windows =
        (posted ρ m.state r.2.1 r.2.2.1 mode r.2.2.2.isSome (m.changed && r.2.2.2.isNone)
          (windowSubs · (publicationSubs p m r.2.1 r.2.2.2)) out).1 := by
  have closed := (decide_spec p m).2.2.1
  simp only [publication,publicationIdle,selection]
  split
  · exact ⟨⟨rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩,rfl⟩
  unfold publishWith publicationSubs
  generalize decide p m = r at *
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only at closed ⊢
  generalize (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
    if (m.changed && failed.isNone || !m.added.isEmpty) = true then
      Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
    else m.state.subscriptions) = subs
  generalize (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) ||
    !m.added.isEmpty) = true then register m.state subs else (m.state,[])) = base
  obtain ⟨base,errs⟩ := base
  dsimp only
  generalize ho : ({a with
    removed := if m.added.isEmpty then delta.removed else []
    added := m.added.filter delta.state.live ++ delta.added
    errors := a.errors ++ (failed.toList ++ errs).toArray} : Output μ ε) = out
  have stable := posted_output ρ m.state delta slots mode failed.isSome
    (m.changed && failed.isNone) (windowSubs · subs) out
  unfold posted at stable ⊢
  dsimp only at stable ⊢
  generalize hd : Array.foldl _ _ _ = done at *
  have events : done.out.events = a.events := stable.2.1.trans (by rw [← ho])
  have processed : done.out.processed = a.processed := stable.2.2.trans (by rw [← ho])
  have records : done.out.records = a.records := stable.1.trans (by rw [← ho])
  split
  · split
    · exact ⟨⟨events,processed,.inl ⟨records,rfl,rfl⟩⟩,rfl,out,by rw [← hd]⟩
    · split
      · exact ⟨⟨events,processed,.inl ⟨records,rfl,rfl⟩⟩,rfl,out,by rw [← hd]⟩
      · rename_i empty
        generalize hm : ({m with
          state := {base with declared := ws,roster := delta.state,windows := done.windows
                              stopping := m.state.stopping || delta.slots.isEmpty}
          todo := done.todo.reverse,changed := false,reopen := [],added := []} : Machine σ μ ε ρ lim) = n
        have dead : ∀ o, n.state.roster.live o = false := by rw [← hm]; exact closed empty
        have ran := issue_history profile n done.out
        exact ⟨⟨ran.events.trans events,ran.processed.trans processed,
          .inr ⟨n,done.out,records,by rw [← hm],by rw [← hm]; rfl,dead,rfl⟩⟩,
          ran.roster.trans (by rw [← hm]),out,(ran.closed dead).trans (by rw [← hm,← hd])⟩
  · exact ⟨⟨events,processed,.inl ⟨records,rfl,rfl⟩⟩,rfl,out,by rw [← hd]⟩

/-! ## Clipboard reply channel fixed at launch -/

/-- A serialized machine never accepts the separate direct reply input,
even when its slot is free and the field still remembers a ticket. -/
theorem serialized_reject (m : Machine σ μ ε ρ lim) (o : Owner) (ticket : Nat) (text : String)
    (fixed : m.serializeClipboard = true) :
    ∃ why, accept m (.pasted o ticket text) = .error why := by
  simp only [accept,fixed,↓reduceIte]
  split <;> exact ⟨_,rfl⟩

/-- A direct host still addresses the same live window and ticket. -/
theorem direct_accept (m : Machine σ μ ε ρ lim) (o : Owner) (ticket : Nat) (text : String)
    (direct : m.serializeClipboard = false) (open_ : m.state.roster.owners ≠ [])
    (live : m.state.roster.live o = true) :
    accept m (.pasted o ticket text) = .ok ({m with todo := [(o,.pasted ticket text)]},[]) := by
  cases owners : m.state.roster.owners with
  | nil => contradiction
  | cons => simp [accept,direct,owners,target,live,bind,Except.bind,pure,Except.pure]

/-- A host update releasing an occupied clipboard slot preserves the
serialization switch, whether or not it queues a message. -/
theorem clipboard_serialization {m t : Machine σ μ ε ρ lim} {o : Owner} {msg : Option μ}
    (h : m.completeClipboard o msg = .ok t) :
    t.serializeClipboard = m.serializeClipboard := by
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h
  · split at h
    · rw [target_ok h]
    · cases h; rfl
  · cases h; rfl

/-- Authorized field delivery and cancellation keep the same channel. -/
theorem paste_serialization {m t : Machine σ μ ε ρ lim} {o : Owner} {text : Option String}
    (h : m.completePaste o text = .ok t) :
    t.serializeClipboard = m.serializeClipboard := by
  simp only [Machine.completePaste,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i done
  have keep := clipboard_serialization done
  repeat' split at h
  all_goals first | (rw [target_ok h]; exact keep) | cases h; exact keep

/-- Successful field text enters the ordinary budget only at its live
owner, always taking the ticket from the occupied slot. -/
theorem field_slot (m : Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε)
    (ticket : Nat) (text : String) (idle : m.busy = false)
    (slot : m.clipboard = some (o,r)) (field : r.request = .fieldPaste ticket) :
    m.completePaste o (some text) =
      if m.state.roster.live o = true ∧ m.state.stopping = false then
        .ok {m with clipboard := none,todo := [(o,.pasted ticket text)]}
      else .ok {m with clipboard := none} := by
  cases live : m.state.roster.live o <;> cases stop : m.state.stopping <;>
    simp [Machine.completePaste,Machine.completeClipboard,slot,field,Commands.Request.ticket?,
      target,idle,live,stop,bind,Except.bind,pure,Except.pure]

private theorem publication_serialization (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (publishWith (flushCommands profile) mode p m a).1.serializeClipboard = m.serializeClipboard := by
  unfold publishWith
  dsimp only
  generalize Array.foldl _ _ _ = done
  generalize (if (_ : Bool) = true then register m.state _ else (m.state,[])) = base
  split
  · split
    · rfl
    split
    · rfl
    · cases profile <;> rfl
  · rfl

private theorem after_serialization (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (portion : Machine σ μ ε ρ lim × Output μ ε) :
    (afterStage profile mode p portion).1.serializeClipboard = portion.1.serializeClipboard := by
  let b := advanceWith (flushCommands profile) p mode portion
  have first : b.1.serializeClipboard = portion.1.serializeClipboard := by
    simp only [b,advanceWith]
    split
    · rfl
    split
    · cases profile <;> rfl
    · exact (publication_serialization profile p mode _ _).trans (by cases profile <;> rfl)
  have last : (afterStage profile mode p portion).1.serializeClipboard = b.1.serializeClipboard := by
    generalize hb : advanceWith (flushCommands profile) p mode portion = y at *
    unfold afterStage
    unfold b
    rw [hb]
    cases profile <;> simp only [Restricted.checkedAsk,ask]
    all_goals repeat' split
    all_goals rfl
  exact last.trans first

/-- Both budgets keep the launch channel through retries, publication,
the final command drain and automatic field reads. -/
theorem resume_serialization (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    (resume p m mode).1.serializeClipboard = m.serializeClipboard ∧
    ∀ profile, (Restricted.resumeMachine profile p m mode).1.serializeClipboard = m.serializeClipboard := by
  constructor
  · apply (after_serialization none p mode (serve mode p m)).trans
    unfold serve
    split
    · rfl
    dsimp only
    split
    all_goals rfl
  · intro profile
    apply (after_serialization (some profile) p mode (Restricted.stage profile mode p m)).trans
    unfold Restricted.stage
    repeat' split
    all_goals rfl


/-! ### The clipboard scope -/

private theorem publication_scope (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (publishWith (flushCommands profile) mode p m a).1.scope = m.scope := by
  unfold publishWith
  dsimp only
  generalize Array.foldl _ _ _ = done
  generalize (if (_ : Bool) = true then register m.state _ else (m.state,[])) = base
  split
  · split
    · rfl
    split
    · rfl
    · cases profile <;> rfl
  · rfl

private theorem after_scope (profile : Option Restricted.Profile)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (portion : Machine σ μ ε ρ lim × Output μ ε) :
    (afterStage profile mode p portion).1.scope = portion.1.scope := by
  let b := advanceWith (flushCommands profile) p mode portion
  have first : b.1.scope = portion.1.scope := by
    simp only [b,advanceWith]
    split
    · rfl
    split
    · cases profile <;> rfl
    · exact (publication_scope profile p mode _ _).trans (by cases profile <;> rfl)
  have last : (afterStage profile mode p portion).1.scope = b.1.scope := by
    generalize hb : advanceWith (flushCommands profile) p mode portion = y at *
    unfold afterStage
    unfold b
    rw [hb]
    cases profile <;> simp only [Restricted.checkedAsk,ask]
    all_goals repeat' split
    all_goals rfl
  exact last.trans first

/-- Neither the ordinary nor the class-only budget touches the clipboard scope of a machine. -/
theorem resume_scope (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    (resume p m mode).1.scope = m.scope ∧
    ∀ profile, (Restricted.resumeMachine profile p m mode).1.scope = m.scope := by
  constructor
  · apply (after_scope none p mode (serve mode p m)).trans
    unfold serve
    split
    · rfl
    dsimp only
    split
    all_goals rfl
  · intro profile
    apply (after_scope (some profile) p mode (Restricted.stage profile mode p m)).trans
    unfold Restricted.stage
    repeat' split
    all_goals rfl

/-- A completion, a drop or an admitted input does not touch it either. -/
theorem host_scope {m t : Machine σ μ ε ρ lim} :
    (∀ o msg, m.completeClipboard o msg = .ok t → t.scope = m.scope) ∧
    (∀ o text, m.completePaste o text = .ok t → t.scope = m.scope) ∧
    (∀ o d, m.fileDrop o d = some t → t.scope = m.scope) ∧
    ∀ i errors, accept m i = .ok (t,errors) → t.scope = m.scope := by
  have clip {t : Machine σ μ ε ρ lim} (o : Owner) (msg : Option μ)
      (h : m.completeClipboard o msg = .ok t) : t.scope = m.scope := by
    simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    split at h
    · split at h
      · rw [target_ok h]
      · cases h; rfl
    · cases h; rfl
  refine ⟨clip,fun o text h => ?_,fun o d h => ?_,fun _ _ h => (accept_admitted h).scope⟩
  · simp only [Machine.completePaste,bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i done
    have keep := clip _ _ done
    repeat' split at h
    all_goals first | (rw [target_ok h]; exact keep) | cases h; exact keep
  · simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at h
    obtain ⟨_,_,_,_,eq⟩ := h
    cases eq
    rfl

/-- An ordinary or class-only launch opens no clipboard scope. -/
theorem seed_scope {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) : m.scope = none := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-! ### The pastes that wait -/

/-- The paste of a field waits with this ticket, in the queue of the window or in the transfer slot. -/
def Waits (m : Machine σ μ ε ρ lim) (o : Owner) (ticket : Nat) : Prop :=
  (o,ticket) ∈ m.pastes ∨ ∃ r, m.clipboard = some (o,r) ∧ r.request = .fieldPaste ticket

private theorem flush_waits (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim)
    (a : Output μ ε) (o : Owner) (ticket : Nat) (h : Waits (flushCommands profile m a).1 o ticket) :
    Waits m o ticket := by
  rcases h with queued | ⟨r,full,ask⟩
  · exact .inl (by cases profile <;> exact queued)
  · obtain ⟨_,_,_,_,delivered,real⟩ := (issue_history profile m a).decisions
    rcases delivered with ⟨_,same⟩ | ⟨_,before,x,after,all,_,taken,_⟩
    · exact .inr ⟨r,same.symm.trans full,ask⟩
    -- No command asks for the paste of a field.
    · cases Option.some.inj (taken.symm.trans full)
      obtain ⟨y,mem,eq⟩ := List.mem_map.mp (show (o,r) ∈ List.map _ _ by rw [all]; simp)
      have auth := (real y mem).2
      rw [show (y.1,y.2.2) = (o,r) from eq] at auth
      rcases auth with ⟨_,_,_,_,made⟩ | ⟨_,_,_,op⟩ | ⟨_,op⟩ | ⟨_,op⟩
      · have none := Commands.issue_ticket _ _ _ _ _ _ _ made
        rw [show (o,r).2.request = _ from ask] at none
        contradiction
      all_goals rw [show (o,r).2.request = _ from ask] at op; contradiction

private theorem publish_waits (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (o : Owner) (ticket : Nat)
    (h : Waits (publishWith (flushCommands profile) mode p m a).1 o ticket) : Waits m o ticket := by
  unfold publishWith at h
  dsimp only at h
  generalize Array.foldl _ _ _ = done at h
  generalize (if (_ : Bool) = true then register m.state _ else (m.state,[])) = base at h
  split at h
  · split at h
    · exact h
    split at h
    · exact h
    · have before := flush_waits profile _ _ o ticket h
      exact before
  · exact h

private theorem ask_waits (m : Machine σ μ ε ρ lim) (a : Output μ ε) (o : Owner) (ticket : Nat)
    (h : Waits (ask m a).1 o ticket) : Waits m o ticket := by
  obtain ⟨clip,pastes,rs,asked,eq,delivered,less,_⟩ := ask_spec m a
  rw [eq] at h
  rcases h with queued | ⟨r,full,request⟩
  · exact .inl (less.subset (List.mem_append_right _ queued))
  · rcases delivered with ⟨_,same⟩ | ⟨_,before,x,after,all,_,taken,_⟩
    · exact .inr ⟨r,same.symm.trans full,request⟩
    · cases Option.some.inj (taken.symm.trans full)
      obtain ⟨⟨_,t⟩,mem,hit⟩ := List.mem_map.mp (show (o,r) ∈ List.map _ _ by rw [all]; simp)
      cases hit
      cases request
      exact .inl (less.subset (List.mem_append_left _ mem))

/-- The commands, the publication and the choice of the next paste never ask for one. -/
theorem after_waits (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (part : Machine σ μ ε ρ lim × Output μ ε) (o : Owner) (ticket : Nat)
    (h : Waits (afterStage profile mode p part).1 o ticket) : Waits part.1 o ticket := by
  have first (h : Waits (advanceWith (flushCommands profile) p mode part).1 o ticket) :
      Waits part.1 o ticket := by
    unfold advanceWith at h
    dsimp only at h
    split at h
    · exact h
    refine flush_waits profile part.1 part.2 o ticket ?_
    generalize flushCommands profile part.1 part.2 = b at h ⊢
    split at h
    · exact h
    · exact publish_waits profile p mode b.1 b.2 o ticket h
  refine first ?_
  unfold afterStage at h
  dsimp only at h
  generalize advanceWith (flushCommands profile) p mode part = b at h ⊢
  cases profile with
  | none => exact ask_waits _ _ o ticket h
  | some cfg =>
    simp only [Restricted.checkedAsk] at h
    split at h
    · exact ask_waits _ _ o ticket h
    · split at h
      · exact h
      split at h
      · exact h.imp (fun mem => List.filter_sublist.subset mem) id
      · rcases h with queued | full
        · exact nomatch queued
        · exact .inr full

private theorem asking_waits (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (ticket : Nat)
    {n : Machine σ μ ε ρ lim} (slot : n.clipboard = m.clipboard) (pastes : n.pastes = m.asking p)
    (h : Waits n o ticket) : Waits m o ticket ∨ ∃ i w, m.turn? = some (o,i,w) ∧
      ticket ∈ (Runtime.receiveInput p (m.single w) i).reads := by
  rcases h with queued | full
  · rw [pastes] at queued
    unfold Machine.asking at queued
    split at queued
    · rename_i q i w turn
      unfold queuePaste at queued
      split at queued
      · exact .inl (.inl queued)
      · rename_i t last
        rcases List.mem_append.mp queued with old | new
        · exact .inl (.inl (List.mem_filter.mp old).1)
        · cases List.mem_singleton.mp new
          exact .inr ⟨i,w,turn,List.mem_of_getLast? last⟩
    · exact .inl (.inl queued)
  · rw [slot] at full
    exact .inl (.inr full)

private theorem asking_apart (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (h : (m.pastes.map (·.1)).Nodup) : ((m.asking p).map (·.1)).Nodup := by
  unfold Machine.asking
  split
  · unfold queuePaste
    split
    · exact h
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨h.sublist (List.filter_sublist.map _),by simp,?_⟩
      intro a old b new
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp old
      have other := (List.mem_filter.mp mem).2
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at new
      subst new
      simpa using other
  · exact h

private theorem publish_pastes (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (publishWith (flushCommands profile) mode p m a).1.pastes = m.pastes := by
  unfold publishWith
  dsimp only
  generalize Array.foldl _ _ _ = done
  generalize (if (_ : Bool) = true then register m.state _ else (m.state,[])) = base
  split
  · split
    · rfl
    split
    · rfl
    · cases profile <;> rfl
  · rfl

private theorem ask_slot (m : Machine σ μ ε ρ lim) (a : Output μ ε) (h : SlotFits lim m.clipboard) :
    SlotFits lim (ask m a).1.clipboard := by
  unfold ask
  split
  · exact h
  dsimp only
  split
  · exact h
  split
  · split
    · intro x held
      cases held
      exact Nat.zero_le _
    · exact h
  · exact h

private theorem publish_slot (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (h : SlotFits lim m.clipboard) :
    SlotFits lim (publishWith (flushCommands profile) mode p m a).1.clipboard := by
  unfold publishWith
  dsimp only
  generalize Array.foldl _ _ _ = done
  generalize (if (_ : Bool) = true then register m.state _ else (m.state,[])) = base
  split
  · split
    · exact h
    split
    · exact h
    · exact (issue_history profile _ _).slot h
  · exact h

private theorem after_slot (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (part : Machine σ μ ε ρ lim × Output μ ε) (h : SlotFits lim part.1.clipboard) :
    SlotFits lim (afterStage profile mode p part).1.clipboard := by
  have kept : SlotFits lim (advanceWith (flushCommands profile) p mode part).1.clipboard := by
    have flush := (issue_history profile part.1 part.2).slot h
    unfold advanceWith
    dsimp only
    split
    · exact h
    split
    · exact flush
    · exact publish_slot _ _ _ _ _ flush
  unfold afterStage
  dsimp only
  generalize advanceWith (flushCommands profile) p mode part = b at kept ⊢
  cases profile with
  | none => exact ask_slot b.1 b.2 kept
  | some cfg =>
    simp only [Restricted.checkedAsk]
    split
    · exact ask_slot b.1 b.2 kept
    split
    · exact kept
    split <;> exact kept

private theorem stage_slotted (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) :
    (match (generalizing := false) profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m).1.clipboard = m.clipboard := by
  cases profile with
  | none => have same := (serve_spec mode p m).same.choose_spec; rw [same]
  | some cfg => exact (Restricted.stage_queue cfg mode p m).2.1

/-- The transfer slot after a budget: what was there, a command within the limit, or a paste. -/
theorem budget_slot (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (h : SlotFits lim m.clipboard) :
    SlotFits lim (afterStage profile mode p (match (generalizing := false) profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m)).1.clipboard :=
  after_slot profile p mode _ (stage_slotted profile p mode m ▸ h)

private theorem ask_pastes (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (ask m a).1.pastes.Sublist m.pastes ∧
    ((ask m a).1.busy = false → ∀ x ∈ (ask m a).1.pastes, (ask m a).1.state.roster.live x.1 = true) := by
  have live : (m.pastes.filter (m.state.roster.live ·.1)).Sublist m.pastes := List.filter_sublist
  have open_ : ∀ x ∈ m.pastes.filter (m.state.roster.live ·.1), m.state.roster.live x.1 = true :=
    fun _ mem => (List.mem_filter.mp mem).2
  unfold ask
  split
  · rename_i stop
    refine ⟨List.Sublist.refl _,fun idle x mem => ?_⟩
    rw [Bool.or_eq_true,List.isEmpty_iff] at stop
    rcases stop with none | busy
    · rw [none] at mem; cases mem
    · rw [idle] at busy; cases busy
  dsimp only
  split
  · exact ⟨live,fun _ => open_⟩
  split
  · split
    · rename_i eq
      rw [eq] at live open_
      exact ⟨(List.sublist_cons_self ..).trans live,fun _ x mem => open_ x (List.mem_cons_of_mem _ mem)⟩
    · exact ⟨live,fun _ => open_⟩
  · exact ⟨List.nil_sublist _,fun _ _ mem => nomatch mem⟩

private theorem after_pastes (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (part : Machine σ μ ε ρ lim × Output μ ε) (apart : (part.1.pastes.map (·.1)).Nodup) :
    let next := (afterStage profile mode p part).1
    (next.pastes.map (·.1)).Nodup ∧
      (next.busy = false → ∀ x ∈ next.pastes, next.state.roster.live x.1 = true) ∧
      next.pastes.length ≤ part.1.pastes.length := by
  have kept : (advanceWith (flushCommands profile) p mode part).1.pastes = part.1.pastes := by
    have flush : (flushCommands profile part.1 part.2).1.pastes = part.1.pastes := by cases profile <;> rfl
    unfold advanceWith
    dsimp only
    split
    · rfl
    split
    · exact flush
    · exact (publish_pastes ..).trans flush
  unfold afterStage
  dsimp only
  rw [← kept] at apart ⊢
  generalize advanceWith (flushCommands profile) p mode part = b at apart ⊢
  cases profile with
  | none => exact ⟨apart.sublist ((ask_pastes b.1 b.2).1.map _),(ask_pastes b.1 b.2).2,(ask_pastes b.1 b.2).1.length_le⟩
  | some cfg =>
    simp only [Restricted.checkedAsk]
    split
    · exact ⟨apart.sublist ((ask_pastes b.1 b.2).1.map _),(ask_pastes b.1 b.2).2,(ask_pastes b.1 b.2).1.length_le⟩
    split
    · rename_i stop
      refine ⟨apart,fun idle x mem => ?_,Nat.le_refl _⟩
      rw [Bool.or_eq_true,List.isEmpty_iff] at stop
      rcases stop with none | busy
      · rw [none] at mem; cases mem
      · rw [idle] at busy; cases busy
    split
    · exact ⟨apart.sublist (List.filter_sublist.map _),fun _ _ mem => (List.mem_filter.mp mem).2,List.length_filter_le _ _⟩
    · exact ⟨List.nodup_nil,(fun _ _ mem => nomatch mem),Nat.zero_le _⟩

private theorem stage_asking (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) :
    (match (generalizing := false) profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m).1.pastes = m.asking p := by
  cases profile with
  | none => exact (serve_spec mode p m).pastes
  | some cfg => exact (Restricted.stage_queue cfg mode p m).2.2.1

/-- The pastes that wait after a budget. They are some of those that waited or were asked for in it, and if the
turn is finished, their windows are open. -/
theorem budget_pastes (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (h : (m.pastes.map (·.1)).Nodup) :
    let next := (afterStage profile mode p (match (generalizing := false) profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m)).1
    (next.pastes.map (·.1)).Nodup ∧
      (next.busy = false → ∀ x ∈ next.pastes, next.state.roster.live x.1 = true) :=
  have all := after_pastes profile p mode _ (stage_asking profile p mode m ▸ asking_apart p m h)
  ⟨all.1,all.2.1⟩

/-- A budget asks for the paste of a field only for the paste key in that field. The window routed
with this state when the key came, and the ticket is the next one of its counter. -/
theorem budget_waits (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (o : Owner) (ticket : Nat)
    (h : Waits (afterStage profile mode p (match profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m)).1 o ticket) :
    Waits m o ticket ∨ ∃ k w f, m.turn? = some (o,.native (.key k),w) ∧
      Route.fieldChord k = some .paste ∧ w.host.route.liveField = some f ∧
      f.text.composing = false ∧ ticket = w.host.route.tickets := by
  have staged := after_waits profile p mode _ o ticket h
  have source : Waits m o ticket ∨ ∃ i w, m.turn? = some (o,i,w) ∧
      ticket ∈ (Runtime.receiveInput p (m.single w) i).reads := by
    cases profile with
    | none =>
      have same := serve_spec mode p m
      exact asking_waits p m o ticket (by rw [same.same.choose_spec]) same.pastes staged
    | some cfg =>
      have same := Restricted.stage_queue cfg mode p m
      exact asking_waits p m o ticket same.2.1 same.2.2.1 staged
  rcases source with old | ⟨i,w,turn,reads⟩
  · exact .inl old
  obtain ⟨clip,mem,eq⟩ := List.mem_filterMap.mp reads
  cases clip with
  | write => cases eq
  | read t =>
    cases eq
    cases i with
    | native raw =>
      obtain ⟨same,k,f,rfl,chord,live,free⟩ := Route.native_reads _
        ((m.single w).host.route.arm (m.single w).stagedDrag) _ raw ticket mem
      rw [Route.State.arm_liveField] at live
      exact .inr ⟨k,w,f,turn,chord,live,free,same⟩
    | clock now => exact (List.not_mem_nil (Host.clock_clips .. ▸ mem)).elim
    | pasted ticket text =>
      have none : (Runtime.receiveInput p (m.single w) (.pasted ticket text)).clips = [] :=
        (Route.pasted_activation _ _ ticket text).2
      exact (List.not_mem_nil (none ▸ mem)).elim
    | scale value =>
      have none : (Runtime.receiveInput p (m.single w) (.scale value)).clips = [] := by
        unfold Runtime.receiveInput Runtime.State.heed
        dsimp only
        repeat' split
        all_goals rfl
      exact (List.not_mem_nil (none ▸ mem)).elim
    | _ => exact (List.not_mem_nil mem).elim

/-- A new application waits for no paste. -/
theorem seed_waits {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) (o : Owner) (ticket : Nat) :
    ¬ Waits m o ticket ∧ m.todo = [] := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨fun h => by simp [Waits] at h,rfl⟩)

/-! ## What a turn does to a presented tree (Plan.md §4.6 H-1, §4.7 V-5) -/

/-- A window that was never drawn: no tree, no registered lifetime, no pointer, no hold and no sample of a
protected view. Its activation clock is the clock of the window. -/
def Blank (w : WindowState μ lim) : Prop :=
  w.host.route.root = none ∧ w.host.route.session = Lifecycle.empty ∧ w.host.route.gate = {} ∧
    w.host.route.pointer = none ∧ w.host.route.grab = none ∧
    w.host.route.activation.now = w.host.clock.now

/-- A successful launch starts without a message. -/
theorem seed_kept {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) : m.Kept := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  intro o w found more
  exact absurd (openAll_fresh _ _ _ _ success (·.host.queue.items = #[]) (fun _ _ => rfl) (by simp) o w found) more

/-- Every window of a successful launch is blank before the first budget and has the host settings of
the launch. -/
theorem seed_blank {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) :
    m.state.cfg = cfg ∧ ∀ (o : Owner) (w : WindowState μ lim),
      m.state.windows[o]? = some w → Blank w ∧ w.cfg.host = cfg.host := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  exact ⟨rfl,openAll_fresh _ _ _ _ success (fun w => Blank w ∧ w.cfg.host = cfg.host)
    (fun _ same => ⟨⟨rfl,rfl,rfl,rfl,rfl,Nat.zero_max _⟩,same⟩) (by simp)⟩

/-- The windows of a launch are those of the first model. -/
theorem seed_declared {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) :
    p.windows p.init.1 lim cfg.context.scale = .ok m.state.declared := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  assumption

/-- A slot that the publisher selects shows a declared window. The declared windows are those of the model of this
moment, or those from before. -/
theorem selection_declared (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    (∀ x ∈ (selection p m).2.2.1.toList, x.1.window ∈ (selection p m).1.windows) ∧
      (p.windows m.state.model lim m.state.cfg.context.scale = .ok (selection p m).1 ∨
        (selection p m).1 = m.state.declared) := by
  have spec := decide_spec p m
  refine ⟨fun x mem => (spec.2.1 x mem).1,?_⟩
  have last := spec.2.2.2
  split at last
  · exact .inl last
  · exact .inr last

/-- The publisher declares the windows that it selected, or leaves the old ones. -/
theorem publication_declared (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (publication profile mode p m a).1.state.declared = m.state.declared ∨
      (publication profile mode p m a).1.state.declared = (selection p m).1 := by
  simp only [publication,selection]
  split
  · exact .inl rfl
  unfold publishWith
  generalize decide p m = r
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only
  repeat' split
  all_goals first
    | exact .inr rfl
    | exact .inr (issue_history profile _ _).declared

/-- Nothing holds the pointer before the first budget. -/
theorem seed_free {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) :
    ∀ (o : Owner) (w : WindowState μ lim), m.state.windows[o]? = some w → w.host.route.grab = none := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  exact openAll_fresh _ _ _ _ success (fun w => w.host.route.grab = none) (fun _ _ => rfl) (by simp)

/-- A selected window is the stored one, or a blank one at an address that had none, with the host
settings of the application. -/
theorem selection_blank (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    ∀ x ∈ (selection p m).2.2.1.toList, m.state.windows[x.1.owner]? = some x.2 ∨
      (m.state.windows[x.1.owner]? = none ∧ Blank x.2 ∧ x.2.cfg.host = m.state.cfg.host) :=
  decide_all p m
    (fun o w => m.state.windows[o]? = some w ∨
      (m.state.windows[o]? = none ∧ Blank w ∧ w.cfg.host = m.state.cfg.host))
    (fun _ _ same miss => .inr ⟨miss,⟨rfl,rfl,rfl,rfl,rfl,Nat.zero_max _⟩,same⟩) (fun _ _ hit => .inl hit)

/-- A selected window is the stored one, or a new one that was never drawn. The new one knows whether its declaration is an old
one. -/
theorem selection_new (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    ∀ x ∈ (selection p m).2.2.1.toList, m.state.windows[x.1.owner]? = some x.2 ∨
      (m.state.windows[x.1.owner]? = none ∧ x.2.host.route.root = none ∧
        x.2.renewal = (if m.state.outdated then .failed else .due) ∧ x.2.host.route.behind = m.state.outdated) :=
  decide_all p m
    (fun o w => m.state.windows[o]? = some w ∨
      (m.state.windows[o]? = none ∧ w.host.route.root = none ∧
        w.renewal = (if m.state.outdated then .failed else .due) ∧ w.host.route.behind = m.state.outdated))
    (fun _ _ _ miss => .inr ⟨miss,rfl,rfl,Bool.or_false _⟩) (fun _ _ hit => .inl hit)

/-- A successful launch opens windows that were never drawn. -/
theorem seed_new {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) :
    ∀ (o : Owner) (w : WindowState μ lim), m.state.windows[o]? = some w →
      w.host.route.root = none ∧ w.renewal = .due := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  exact openAll_fresh _ _ _ _ success (fun w => w.host.route.root = none ∧ w.renewal = .due) (fun _ _ => ⟨rfl,rfl⟩) (by simp)

/-- No publication changes the settings that the application was launched with. -/
theorem publication_cfg (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) :
    (publication profile mode p m a).1.state.cfg = m.state.cfg := by
  simp only [publication]
  split
  · rfl
  unfold publishWith
  generalize decide p m = r
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only
  generalize (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
    if (m.changed && failed.isNone || !m.added.isEmpty) = true then
      Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
    else m.state.subscriptions) = subs
  generalize hb : (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) ||
    !m.added.isEmpty) = true then register m.state subs else (m.state,[])) = base
  have keep : base.1.cfg = m.state.cfg := by
    rw [← hb]
    split <;> rfl
  obtain ⟨base,errs⟩ := base
  dsimp only at keep ⊢
  generalize Array.foldl _ _ _ = done
  split
  · split
    · exact keep
    · split
      · exact keep
      · exact (issue_history profile _ done.out).cfg.trans keep
  · exact keep

/-- Whether a slot asks the publisher at all: its declaration is valid and there is a reason to draw. -/
def asks (failed changed : Bool) (w : WindowState μ lim) : Bool :=
  !failed && (changed || w.dirty || w.cfg.target.force || w.focus.isSome)

/-- Whether a slot ends its window instead of drawing it. -/
def endsWindow (failed changed : Bool) (w : WindowState μ lim) : Bool :=
  asks failed changed w && w.ending

/-- A slot with a published view is one real call of the publisher. -/
theorem paint_published (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (x : Slot μ × WindowState μ lim)
    (pub : (paint mode failed changed native x).published = true) :
    paint mode failed changed native x =
      Runtime.publishWindow mode (offeredWindow changed x.2) x.1.window (native x.1.window.key) := by
  unfold paint repaint at *
  split at pub
  · contradiction
  rename_i good
  rw [ite_eq_right good]
  split at pub
  · rename_i draw
    rw [ite_eq_left draw]
  · contradiction

/-- What a withdrawal leaves of a window. The router waits for its next view, and no text field has a text. -/
theorem paint_left (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (x : Slot μ × WindowState μ lim)
    (gone : (paint mode failed changed native x).withdrawn = true) :
    (offeredWindow changed x.2).Withdrawn (paint mode failed changed native x).state := by
  unfold paint repaint at *
  split at gone
  · cases gone
  rename_i good
  rw [ite_eq_right good]
  split at gone
  · rename_i draw
    rw [ite_eq_left draw]
    exact Runtime.publishWindow_left _ _ _ _ gone
  · cases gone

/-- A slot without a published view keeps its tree, or it ends its window or withdraws the view. This covers a declaration that
failed, a view that could not be made, a window with nothing to draw and a change of the focus. -/
theorem paint_kept (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (x : Slot μ × WindowState μ lim)
    (quiet : (paint mode failed changed native x).published = false) :
    Runtime.Unpublished (endsWindow failed changed x.2 || (paint mode failed changed native x).withdrawn) x.2
      (paint mode failed changed native x).state := by
  unfold paint repaint endsWindow asks at *
  split
  · rename_i bad
    simp only [bad,Bool.not_true,Bool.false_and]
    exact ⟨.refl _,rfl⟩
  rename_i good
  rw [ite_eq_right good] at quiet
  split
  · rename_i draw
    rw [ite_eq_left draw] at quiet
    simp only [Bool.not_eq_true] at good
    rw [good,draw]
    exact Runtime.publishWindow_kept mode _ _ _ quiet
  · rename_i idle
    simp only [Bool.not_eq_true] at good idle
    rw [good,idle]
    exact ⟨.refl _,rfl⟩

/-- A slot of a valid declaration that is not new waits for a view as before, if it got none. -/
theorem paint_waits (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (x : Slot μ × WindowState μ lim) (quiet : (paint mode failed changed native x).published = false)
    (fine : failed = false) (old : changed = false) :
    (paint mode failed changed native x).state.renewal = x.2.renewal := by
  cases fine
  cases old
  unfold paint repaint at *
  rw [ite_eq_right Bool.false_ne_true] at quiet ⊢
  split
  · rename_i draw
    rw [ite_eq_left draw] at quiet
    exact Runtime.publishWindow_waits _ _ _ _ quiet
  · rfl

private theorem drainInput_hosts (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (q : Owner) (e : HostInput μ ρ) (w : WindowState μ lim)
    (incoming : Host.Output μ lim) (stored : m.state.windows[q]? = some w) (o : Owner) :
    ((drainInput mode p m q e w incoming).1.state.windows[o]?).map (·.cfg.host) =
      (m.state.windows[o]?).map (·.cfg.host) := by
  unfold drainInput absorb
  dsimp only
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i same
    cases eq_of_beq same
    rw [stored,Option.map_some,Option.map_some,Runtime.update_host]
    rfl
  · rfl

/-- The input part of a budget keeps the host settings of every window, in both profiles. -/
theorem stage_hosts (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) :
    ((serve mode p m).1.state.windows[o]?).map (·.cfg.host) =
        (m.state.windows[o]?).map (·.cfg.host) ∧
      ∀ cfg, ((Restricted.stage cfg mode p m).1.state.windows[o]?).map (·.cfg.host) =
        (m.state.windows[o]?).map (·.cfg.host) := by
  unfold serve Restricted.stage
  cases m.todo with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    dsimp only
    split
    · rename_i w stored
      exact ⟨drainInput_hosts mode p {m with todo := tail} q i w _ stored o,
        fun _ => drainInput_hosts mode p {m with todo := tail} q i w _ stored o⟩
    · exact ⟨rfl,fun _ => rfl⟩

/-- A window asks for new texts only after a message, and then the machine knows that the program has said something. -/
def _root_.LeanGtk.Windows.Machine.Told (m : Machine σ μ ε ρ lim) (o : Owner) : Prop :=
  ∀ w, m.state.windows[o]? = some w → w.renewal = .due → m.changed = true

-- One input keeps this, if every message is for the program or there was none.
private theorem drainInput_told (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (q : Owner) (e : HostInput μ ρ)
    (w : WindowState μ lim) (incoming : Host.Output μ lim) (stored : m.state.windows[q]? = some w) (o : Owner)
    (told : m.Told o)
    (says : mode.application = id ∨ (drainInput mode p m q e w incoming).2.processed = []) :
    (drainInput mode p m q e w incoming).1.Told o := by
  intro v found due
  unfold drainInput absorb at found ⊢
  dsimp only at found ⊢
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases eq_of_beq same
    cases found
    have due := (Runtime.update_renewal mode (capture p) {m.single w with model := (m.state.model,incoming.writes.reverse)}
      {incoming with clips := []} [] e m.drive).symm.trans due
    change Runtime.Renewal.heard w.renewal _ = _ at due
    simp only [Bool.or_eq_true]
    cases heard : (Runtime.update mode (capture p) {m.single w with model := (m.state.model,incoming.writes.reverse)}
        {incoming with clips := []} [] e m.drive).processed.isEmpty with
    | false =>
      rcases says with all | none_
      · exact .inr (by rw [all]; simp [heard])
      · have none_ : (Runtime.update mode (capture p) {m.single w with model := (m.state.model,incoming.writes.reverse)}
            {incoming with clips := []} [] e m.drive).processed = [] := List.map_eq_nil_iff.mp none_
        rw [none_] at heard
        contradiction
    | true =>
      rw [heard] at due
      refine .inl (told w stored ?_)
      revert due
      cases w.renewal <;> simp [Runtime.Renewal.heard]
  · rw [told v found due]; rfl

/-- The input part of a budget keeps this in both profiles, if every message is for the program or there was none. A message
for the local state alone asks for new texts too, and the machine does not count it as a change of the model. -/
theorem stage_told (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (told : m.Told o) :
    (mode.application = id ∨ (serve mode p m).2.processed = [] → (serve mode p m).1.Told o) ∧
      ∀ cfg, mode.application = id ∨ (Restricted.stage cfg mode p m).2.processed = [] →
        (Restricted.stage cfg mode p m).1.Told o := by
  unfold serve Restricted.stage
  cases m.todo with
  | nil => exact ⟨fun _ => told,fun _ _ => told⟩
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    dsimp only
    split
    · rename_i w stored
      exact ⟨drainInput_told mode p {m with todo := tail} q i w _ stored o told,
        fun _ => drainInput_told mode p {m with todo := tail} q i w _ stored o told⟩
    · exact ⟨fun _ => told,fun _ _ => told⟩

/-- What the input part of a budget does to a window, up to what no mark needs. An editor keeps its mark, and a new one gets it
if the view on the screen is out of date. If the window asks for a new view now, it will be drawn. -/
structure Served (before after : WindowState μ lim) : Prop where
  marks : after.host.route.Marks before.host.route
  renewal : after.renewal = before.renewal ∨ after.renewal = .due ∧ after.dirty = true
  dirty : before.dirty = true → after.dirty = true
  /-- Only a new declaration makes a window forget that the last one was refused. -/
  failed : before.renewal = .failed → after.renewal = .failed

private theorem drainInput_served (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (q : Owner)
    (e : HostInput μ ρ) (w : WindowState μ lim) (incoming : Host.Output μ lim) (stored : m.state.windows[q]? = some w)
    (marks : incoming.state.route.Marks w.host.route) (o : Owner) (v : WindowState μ lim) (old : m.state.windows[o]? = some v) :
    ∃ n, (drainInput mode p m q e w incoming).1.state.windows[o]? = some n ∧ Served v n := by
  unfold drainInput absorb
  dsimp only
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i same
    cases eq_of_beq same
    cases stored.symm.trans old
    have route := Runtime.update_route mode (capture p) {m.single w with model := (m.state.model,incoming.writes.reverse)}
      {incoming with clips := []} [] e m.drive
    have renewal := Runtime.update_renewal mode (capture p) {m.single w with model := (m.state.model,incoming.writes.reverse)}
      {incoming with clips := []} [] e m.drive
    have dirty := Runtime.update_dirty mode (capture p) {m.single w with model := (m.state.model,incoming.writes.reverse)}
      {incoming with clips := []} [] e m.drive
    dsimp only [Machine.single] at route renewal dirty ⊢
    generalize Runtime.update mode (capture p) _ _ _ _ _ = work at route renewal dirty ⊢
    refine ⟨_,rfl,by dsimp only; rw [route]; exact marks,?_,fun old => dirty (.inl old),fun old => ?_⟩
    all_goals dsimp only
    rotate_left
    · rw [renewal,old]; rfl
    rw [renewal]
    cases heard : work.processed.isEmpty with
    | true => left; cases w.renewal <;> rfl
    | false =>
      have now := dirty (.inr heard)
      cases w.renewal with
      | failed => exact .inl rfl
      | done | due => exact .inr ⟨rfl,now⟩
  · exact ⟨v,old,.refl _,.inl rfl,id,id⟩

/-- The input part of a budget does this to each window, in both profiles. -/
theorem stage_served (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner)
    (v : WindowState μ lim) (old : m.state.windows[o]? = some v) :
    (∃ n, (serve mode p m).1.state.windows[o]? = some n ∧ Served v n) ∧
      ∀ cfg, ∃ n, (Restricted.stage cfg mode p m).1.state.windows[o]? = some n ∧ Served v n := by
  have same : Served v v := ⟨.refl _,.inl rfl,id,id⟩
  unfold serve Restricted.stage
  cases m.todo with
  | nil => exact ⟨⟨v,old,same⟩,fun _ => ⟨v,old,same⟩⟩
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    dsimp only
    split
    · rename_i w stored
      have input (n : Machine σ μ ε ρ lim) := Runtime.receiveInput_marks (capture p)
        {n.single w with model := (n.state.model,[])} i
      refine ⟨drainInput_served mode p {m with todo := tail} q i w _ stored (input _) o v old,
        fun cfg => drainInput_served mode p {m with todo := tail} q i w _ stored ?_ o v old⟩
      simp only [Restricted.cutInput,Restricted.deniedCut?]
      split
      · exact input _
      rename_i r eq
      split at eq <;> try contradiction
      split at eq <;> try contradiction
      split at eq <;> try contradiction
      cases eq
      exact .refl _
    · exact ⟨⟨v,old,same⟩,fun _ => ⟨v,old,same⟩⟩

/-- It does not forget that the program has said something. -/
theorem stage_changed (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (old : m.changed = true) :
    (serve mode p m).1.changed = true ∧ ∀ cfg, (Restricted.stage cfg mode p m).1.changed = true := by
  unfold serve Restricted.stage
  cases m.todo with
  | nil => exact ⟨old,fun _ => old⟩
  | cons x tail =>
    dsimp only
    split
    · constructor
      · change (m.changed || _) = true
        rw [old]; rfl
      · intro cfg
        change (m.changed || _) = true
        rw [old]; rfl
    · exact ⟨old,fun _ => old⟩

/-- A slot without a new view. Every editor keeps its mark, and a new one gets it if the view on the screen was out of date
before. Afterwards the router knows whether it is. -/
theorem paint_tags (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (x : Slot μ × WindowState μ lim) (quiet : (paint mode failed changed native x).published = false) :
    let q := (paint mode failed changed native x).state
    q.host.route.Tags x.2.host.route ∧ (x.2.host.queue.items = #[] → failed = true ∨ changed = true ∨ x.2.dirty = true →
      q.host.route.root = none ∨ q.renewal = .done ∨ q.host.route.behind = true) ∧
    (q.renewal = .failed → x.2.renewal = .failed ∨ q.host.route.behind = true) := by
  unfold paint repaint at *
  split
  · exact ⟨⟨fun _ => rfl,fun ed here => .inl ⟨ed,here,rfl,rfl⟩⟩,fun _ _ => .inr (.inr rfl),fun _ => .inr rfl⟩
  rename_i good
  rw [ite_eq_right good] at quiet
  split
  · rename_i draw
    rw [ite_eq_left draw] at quiet
    have all := Runtime.publishWindow_tags _ _ _ _ quiet
    refine ⟨all.1,fun idle why => ?_,fun bad => ?_⟩
    rotate_left
    · rw [Runtime.publishWindow_waits _ _ _ _ quiet] at bad
      cases changed with
      | true => exact nomatch (show Runtime.Renewal.due = .failed from bad)
      | false => exact .inl bad
    rw [Runtime.publishWindow_waits _ _ _ _ quiet]
    refine all.2 idle ?_
    rcases why with bad | rest
    · exact absurd bad good
    · simpa [offeredWindow] using rest
  · rename_i calm
    simp only [Bool.or_eq_true,not_or] at calm
    exact ⟨(Route.State.Marks.refl _).tags,fun _ why => by simp_all,.inl⟩

-- One input forgets no message.
private theorem drainInput_kept (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (q : Owner)
    (e : HostInput μ ρ) (w : WindowState μ lim) (incoming : Host.Output μ lim)
    (kept : ∀ (o : Owner) v, o ≠ q → m.state.windows[o]? = some v → v.host.queue.items ≠ #[] → ∃ e, (o,e) ∈ m.todo) :
    (drainInput mode p m q e w incoming).1.Kept := by
  intro o v found more
  unfold drainInput absorb at found ⊢
  dsimp only at found ⊢
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases eq_of_beq same
    cases found
    split
    · exact ⟨_,List.mem_cons_self⟩
    · rw [ite_eq_left (by simpa [Array.isEmpty_iff] using more)]
      exact ⟨_,List.mem_cons_self⟩
  · rename_i other
    obtain ⟨i,mem⟩ := kept o v (fun eq => other (by simp [eq])) found more
    refine ⟨i,?_⟩
    repeat' split
    all_goals first | exact mem | exact List.mem_cons_of_mem _ mem

/-- The input part of a budget forgets no message, in both profiles. -/
theorem stage_kept (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (kept : m.Kept) :
    (serve mode p m).1.Kept ∧ ∀ cfg, (Restricted.stage cfg mode p m).1.Kept := by
  unfold serve Restricted.stage
  cases head : m.todo with
  | nil => exact ⟨kept,fun _ => kept⟩
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    have rest (o : Owner) (v : WindowState μ lim) (other : o ≠ q) (found : m.state.windows[o]? = some v)
        (more : v.host.queue.items ≠ #[]) : ∃ e, (o,e) ∈ tail := by
      obtain ⟨e,mem⟩ := kept o v found more
      rw [head] at mem
      rcases List.mem_cons.mp mem with eq | mem
      · exact absurd (congrArg Prod.fst eq) other
      · exact ⟨e,mem⟩
    dsimp only
    split
    · exact ⟨drainInput_kept mode p {m with todo := tail} q i _ _ rest,
        fun _ => drainInput_kept mode p {m with todo := tail} q i _ _ rest⟩
    · rename_i missing
      have all : ({m with todo := tail} : Machine σ μ ε ρ lim).Kept := fun o v found more =>
        rest o v (fun eq => by rw [eq] at found; exact nomatch missing.symm.trans found) found more
      exact ⟨all,fun _ => all⟩

/-- A machine without unfinished input has no message left. -/
theorem _root_.LeanGtk.Windows.Machine.Kept.idle {m : Machine σ μ ε ρ lim} (kept : m.Kept) (rest : m.busy = false) :
    ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.queue.items = #[] :=
  fun o w found => idle_of_kept kept (by simpa [Machine.busy] using rest) o w found

/-- The commands of a finished input forget no message. -/
theorem flush_kept (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε)
    (kept : m.Kept) (rest : m.busy = false) : (flushCommands profile m a).1.Kept :=
  fun o w found more => absurd ((issue_history profile m a).idle (kept.idle rest) o w found) more

/-- The publisher forgets no message, in both profiles. -/
theorem publication_kept (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (a : Output μ ε) (kept : m.Kept) : (publication profile mode p m a).1.Kept := by
  simp only [publication]
  split
  · exact kept
  unfold publishWith
  generalize decide p m = r
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only
  generalize (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
    if (m.changed && failed.isNone || !m.added.isEmpty) = true then
      Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
    else m.state.subscriptions) = subs
  generalize (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) ||
    !m.added.isEmpty) = true then register m.state subs else (m.state,[])) = base
  obtain ⟨base,errs⟩ := base
  dsimp only
  generalize ({a with
    removed := if m.added.isEmpty then delta.removed else []
    added := m.added.filter delta.state.live ++ delta.added
    errors := a.errors ++ (failed.toList ++ errs).toArray} : Output μ ε) = out
  have gone := (remove_all (ρ := ρ) m.state.windows delta.removed {out} (by simp [Posting.Kept])).1
  have folded (xs : List (Slot μ × WindowState μ lim)) (a : Posting μ ε ρ lim) (h : a.Kept) :
      (xs.foldl (Posting.show mode failed.isSome (m.changed && failed.isNone) (windowSubs · subs)) a).Kept := by
    induction xs generalizing a with
    | nil => exact h
    | cons x xs ih => exact ih _ (Posting.show_kept _ _ _ _ _ x h)
  have done := folded slots.toList _ gone
  rw [Array.foldl_toList] at done
  generalize Array.foldl _ _ _ = b at *
  have next (n : Machine σ μ ε ρ lim) (windows : n.state.windows = b.windows) (todo : n.todo = b.todo.reverse) :
      n.Kept := fun o w found more => by
    rw [windows] at found
    obtain ⟨e,mem⟩ := done o w found more
    exact ⟨e,by rw [todo]; simpa using mem⟩
  split
  · split
    · exact next _ rfl rfl
    · rename_i rest
      have none_ := (next _ rfl rfl).idle (Bool.not_eq_true _ ▸ rest)
      split
      · exact fun o w found more => absurd (none_ o w found) more
      · exact flush_kept profile _ _ (next _ rfl rfl) (Bool.not_eq_true _ ▸ rest)
  · exact next _ rfl rfl

/-- What the declaration bounds in a machine: the windows and all lists that have one entry for a window. The
states of closed windows stay for their last messages, until the next publication. So there can be twice
as many of them as there are windows. One more turn is for the messages of the application. -/
structure _root_.LeanGtk.Windows.Machine.Listed (m : Machine σ μ ε ρ lim) : Prop where
  declared : m.state.declared.windows.length ≤ lim.children
  roster : m.state.roster.order.length ≤ lim.children
  windows : m.state.windows.size ≤ 2*lim.children
  todo : m.todo.length ≤ 2*lim.children + 1
  added : m.added.length ≤ lim.children
  reopen : m.reopen.length ≤ 1
  pointed : m.pointed.length ≤ lim.children

private theorem size_le_of_domain {α β : Type} {a : Std.HashMap Owner α} {b : Std.HashMap Owner β}
    (h : ∀ o : Owner, a[o]?.isSome = true → b[o]?.isSome = true) : a.size ≤ b.size := by
  rw [← Std.HashMap.length_keys,← Std.HashMap.length_keys]
  have apart : a.keys.Nodup := by
    simpa [List.Nodup] using Std.HashMap.distinct_keys (m := a)
  refine apart.length_le_of_subset fun o mem => ?_
  rw [Std.HashMap.mem_keys,Std.HashMap.mem_iff_isSome_getElem?] at *
  exact h o mem

private theorem size_of_maps {α β : Type} {a b : Std.HashMap Owner α} (f : α → β)
    (h : ∀ o : Owner, a[o]?.map f = b[o]?.map f) : a.size ≤ b.size :=
  size_le_of_domain fun o some => by
    have eq := congrArg Option.isSome (h o)
    rw [Option.isSome_map,Option.isSome_map] at eq
    exact eq.symm.trans some

private theorem drainInput_listed (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (tail : List (Owner × HostInput μ ρ)) (w : WindowState μ lim)
    (incoming : Host.Output μ lim) (head : m.todo = (o,e) :: tail) (stored : m.state.windows[o]? = some w)
    (h : m.Listed) : (drainInput mode p {m with todo := tail} o e w incoming).1.Listed := by
  have room := h.todo
  rw [head,List.length_cons] at room
  have size := size_of_maps (fun x : WindowState μ lim => x.cfg.host)
    (drainInput_hosts mode p {m with todo := tail} o e w incoming stored)
  refine ⟨h.declared,h.roster,Nat.le_trans size h.windows,?_,h.added,h.reopen,h.pointed⟩
  unfold drainInput absorb
  dsimp only
  split
  · exact room
  split
  · exact room
  · exact Nat.le_of_succ_le room

private theorem stage_listed (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (h : m.Listed) :
    (match (generalizing := false) profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m).1.Listed := by
  have drop (o e tail) (head : m.todo = (o,e) :: tail) : ({m with todo := tail} : Machine σ μ ε ρ lim).Listed := by
    have room := h.todo
    rw [head,List.length_cons] at room
    exact ⟨h.declared,h.roster,h.windows,Nat.le_of_succ_le room,h.added,h.reopen,h.pointed⟩
  cases profile with
  | none =>
    show (serve mode p m).1.Listed
    unfold serve
    split
    · exact h
    rename_i o e tail head
    dsimp only
    split
    · rename_i w stored
      exact drainInput_listed mode p m o e tail w _ head stored h
    · exact drop _ _ _ head
  | some cfg =>
    show (Restricted.stage cfg mode p m).1.Listed
    unfold Restricted.stage
    split
    · exact h
    rename_i o e tail head
    split
    · rename_i w stored
      exact drainInput_listed mode p m o e tail w _ head stored h
    · exact drop _ _ _ head

private theorem flush_listed (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε)
    (h : m.Listed) : (flushCommands profile m a).1.Listed := by
  have ran := issue_history profile m a
  have declared : (flushCommands profile m a).1.state.declared = m.state.declared := by
    cases profile with
    | none =>
      dsimp only [flushCommands]
      rw [flush_eq]
      obtain ⟨_,_,ran,_⟩ := issueAll_ran m.serializeClipboard ⟨m.state,m.clipboard,a⟩ m.waiting
      exact ran.declared
    | some cfg =>
      dsimp only [flushCommands]
      rw [Restricted.checkedFlush_eq]
      obtain ⟨_,_,_,ran,_⟩ :=
        Restricted.issue_ran cfg.policy m.serializeClipboard ⟨m.state,m.clipboard,a⟩ m.waiting
      exact ran.declared
  refine ⟨declared ▸ h.declared,ran.roster ▸ h.roster,
    Nat.le_trans (size_of_maps _ ran.hosts) h.windows,flush_todo profile m a ▸ h.todo,?_,?_,?_⟩
  · cases profile <;> exact h.added
  · cases profile <;> exact h.reopen
  · cases profile <;> exact h.pointed

private theorem posted_count (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (old : Std.HashMap Owner (WindowState μ lim)) (removed : List Owner)
    (slots : List (Slot μ × WindowState μ lim)) (out : Output μ ε) :
    let done := slots.foldl (Posting.show (ρ := ρ) mode failed changed native)
      (removed.foldl (Posting.remove old) {out})
    done.windows.size ≤ removed.length + slots.length ∧ done.todo.length ≤ removed.length + slots.length := by
  have one (o : Owner) (post : Runtime.Publication Unit μ lim) :
      (again (ρ := ρ) o post).toList.length ≤ 1 := by cases again (ρ := ρ) o post <;> simp
  have size (a : Std.HashMap Owner (WindowState μ lim)) (o : Owner) (w : WindowState μ lim) :
      (a.insert o w).size ≤ a.size + 1 := Std.HashMap.size_insert_le
  have gone (os : List Owner) (a : Posting μ ε ρ lim) :
      (os.foldl (Posting.remove old) a).windows.size ≤ a.windows.size + os.length ∧
      (os.foldl (Posting.remove old) a).todo.length ≤ a.todo.length + os.length := by
    induction os generalizing a with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons o os ih =>
      have step : (Posting.remove old a o).windows.size ≤ a.windows.size + 1 ∧
          (Posting.remove old a o).todo.length ≤ a.todo.length + 1 := by
        unfold Posting.remove
        split
        · exact ⟨Nat.le_succ _,Nat.le_succ _⟩
        · rename_i w _
          have := one o (Runtime.shutdown w)
          have := size a.windows o (Runtime.shutdown w).state
          dsimp only [Posting.add]
          split <;> simp only [List.length_append] <;> constructor <;> omega
      have rest := ih (Posting.remove old a o)
      simp only [List.foldl_cons,List.length_cons]
      constructor <;> omega
  have shown (xs : List (Slot μ × WindowState μ lim)) (a : Posting μ ε ρ lim) :
      (xs.foldl (Posting.show mode failed changed native) a).windows.size ≤ a.windows.size + xs.length ∧
      (xs.foldl (Posting.show mode failed changed native) a).todo.length ≤ a.todo.length + xs.length := by
    induction xs generalizing a with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons x xs ih =>
      have step : (Posting.show mode failed changed native a x).windows.size ≤ a.windows.size + 1 ∧
          (Posting.show mode failed changed native a x).todo.length ≤ a.todo.length + 1 := by
        have := one x.1.owner (repaint mode failed changed native x.1.window x.2)
        have := size a.windows x.1.owner (repaint mode failed changed native x.1.window x.2).state
        dsimp only [Posting.show,Posting.add]
        split <;> simp only [List.length_append] <;> constructor <;> omega
      have rest := ih (Posting.show mode failed changed native a x)
      simp only [List.foldl_cons,List.length_cons]
      constructor <;> omega
  have a := gone removed {out}
  have b := shown slots (removed.foldl (Posting.remove old) {out})
  simp only [Std.HashMap.size_empty,List.length_nil,Nat.zero_add] at a
  constructor <;> omega

private theorem decide_count (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (h : m.Listed) :
    let r := decide p m
    r.1.windows.length ≤ lim.children ∧ r.2.1.state.order.length ≤ lim.children ∧
      r.2.1.removed.length ≤ lim.children ∧ r.2.2.1.size ≤ lim.children := by
  have next (ws : WindowSet μ) (reopen) (count : ws.windows.length ≤ lim.children) :
      let d := nextDelta m.state ws reopen
      d.state.order.length ≤ lim.children ∧ d.slots.length ≤ lim.children ∧
        d.removed.length ≤ lim.children := by
    unfold nextDelta
    dsimp only
    have used : (if m.state.stopping = true then m.state.declared else ws).windows.length ≤ lim.children := by
      split
      · exact h.declared
      · exact count
    obtain ⟨a,b,_,c⟩ := WindowRoster.reconcile_count m.state.roster
      (if m.state.stopping = true then m.state.declared else ws)
      { close := m.state.roster.owners.filter fun o =>
          m.state.stopping || (m.state.windows[o]?.any (·.closing))
        reopen := if m.state.stopping then [] else reopen }
    exact ⟨Nat.le_trans a used,Nat.le_trans b used,Nat.le_trans c h.roster⟩
  unfold decide
  cases found : candidate p m with
  | ok z =>
    obtain ⟨ws,d,slots⟩ := z
    obtain ⟨declared,rfl,arranged⟩ := candidate_ok p m ws d slots found
    have count : ws.windows.length ≤ lim.children := by
      split at declared
      · exact Scene.checked_count declared
      · exact declared ▸ h.declared
    obtain ⟨a,b,c⟩ := next ws m.reopen count
    have same := congrArg List.length (arrange_slots _ _ _ arranged)
    simp only [List.length_map,Array.length_toList] at same
    exact ⟨count,a,c,by dsimp only; omega⟩
  | error err =>
    obtain ⟨a,b,c⟩ := next m.state.declared [] h.declared
    refine ⟨h.declared,a,c,?_⟩
    dsimp only
    rw [List.size_toArray]
    exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [Delta.attach,List.length_map]; exact b)

private theorem publish_listed (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (h : m.Listed) :
    (publishWith (flushCommands profile) mode p m a).1.Listed := by
  have count := decide_count p m h
  unfold publishWith
  generalize decide p m = r at count ⊢
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only at count ⊢
  generalize (if (_ : Bool) = true then register m.state _ else (m.state,[])) = base
  generalize ho : ({a with
    removed := _, added := _, errors := _} : Output μ ε) = out
  rw [← Array.foldl_toList]
  have posted := posted_count (ρ := ρ) mode failed.isSome (m.changed && failed.isNone)
    (windowSubs · (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
      if (m.changed && failed.isNone || !m.added.isEmpty) = true then
        Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
      else m.state.subscriptions)) m.state.windows delta.removed slots.toList out
  dsimp only at posted
  generalize List.foldl _ _ _ = done at posted ⊢
  rw [Array.length_toList] at posted
  have small (todo : List (Owner × HostInput μ ρ)) (few : todo.length ≤ 2*lim.children + 1) :
      ({m with
        state := {base.1 with declared := ws,roster := delta.state,windows := done.windows
                              stopping := m.state.stopping || delta.slots.isEmpty}
        todo,changed := false,reopen := [],added := []} : Machine σ μ ε ρ lim).Listed :=
    ⟨count.1,count.2.1,by have := count.2.2; dsimp only; omega,few,Nat.zero_le _,Nat.zero_le _,h.pointed⟩
  have first := small done.todo.reverse (by rw [List.length_reverse]; omega)
  split
  · split
    · exact first
    split
    · exact small [_] (by simp)
    · exact flush_listed _ _ _ first
  · exact first

private theorem after_listed (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (part : Machine σ μ ε ρ lim × Output μ ε) (first : part.1.Listed) :
    (afterStage profile mode p part).1.Listed := by
  have next : (advanceWith (flushCommands profile) p mode part).1.Listed := by
    unfold advanceWith
    dsimp only
    split
    · exact first
    have flushed := flush_listed profile part.1 part.2 first
    generalize flushCommands profile part.1 part.2 = b at flushed ⊢
    have shown : (if quiet b.1 then b else publishWith (flushCommands profile) mode p b.1 b.2).1.Listed := by
      split
      · exact flushed
      · exact publish_listed profile p mode b.1 b.2 flushed
    generalize (if quiet b.1 then b else publishWith (flushCommands profile) mode p b.1 b.2) = c at shown ⊢
    refine ⟨shown.declared,shown.roster,shown.windows,shown.todo,shown.added,shown.reopen,?_⟩
    dsimp only [point,finish]
    exact Nat.le_trans (List.length_filter_le _ _) (by
      rw [List.length_map]; exact Nat.le_trans (List.length_filterMap_le _ _) shown.roster)
  have asked (n : Machine σ μ ε ρ lim) (x : Machine σ μ ε ρ lim) (h : n.Listed)
      (same : x.state = n.state ∧ x.todo = n.todo ∧ x.added = n.added ∧ x.reopen = n.reopen ∧
        x.pointed = n.pointed) : x.Listed := by
    obtain ⟨a,b,c,d,e⟩ := same
    exact ⟨a ▸ h.declared,a ▸ h.roster,a ▸ h.windows,b ▸ h.todo,c ▸ h.added,d ▸ h.reopen,e ▸ h.pointed⟩
  unfold afterStage
  dsimp only
  generalize advanceWith (flushCommands profile) p mode part = b at next ⊢
  cases profile with
  | none =>
    refine asked b.1 _ next ?_
    unfold ask
    dsimp only
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | some cfg =>
    refine asked b.1 _ next ?_
    dsimp only [Restricted.checkedAsk,ask]
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Every budget keeps the lists of a machine within the bounds of the declaration. -/
theorem budget_listed (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (h : m.Listed) :
    (afterStage profile mode p (match (generalizing := false) profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m)).1.Listed :=
  after_listed profile p mode _ (stage_listed profile mode p m h)

/-- Admission adds at most one turn for each window and one for the application. -/
theorem accept_listed {m t : Machine σ μ ε ρ lim} {input : Input μ ρ} {errors : List Error}
    (ok : accept m input = .ok (t,errors)) (h : m.Listed) : t.Listed := by
  have same := accept_admitted ok
  have size := size_of_maps _ same.hosts
  have owners : m.state.roster.owners.length ≤ lim.children :=
    Nat.le_trans (List.length_filterMap_le _ _) h.roster
  suffices rest : t.todo.length ≤ 2*lim.children + 1 ∧ t.added = m.added ∧ t.reopen.length ≤ 1 ∧
      t.pointed = m.pointed from
    ⟨same.declared ▸ h.declared,same.roster ▸ h.roster,Nat.le_trans size h.windows,rest.1,
      rest.2.1 ▸ h.added,rest.2.2.1,rest.2.2.2 ▸ h.pointed⟩
  have targeted {n t : Machine σ μ ε ρ lim} {o e} (ok : target n o e = .ok t) :
      t.todo.length = 1 ∧ t.added = n.added ∧ t.reopen = n.reopen ∧ t.pointed = n.pointed := by
    unfold target at ok
    split at ok
    · cases ok; exact ⟨rfl,rfl,rfl,rfl⟩
    · contradiction
  have one {t : Machine σ μ ε ρ lim} {o e} (ok : target m o e = .ok t) :
      t.todo.length ≤ 2*lim.children + 1 ∧ t.added = m.added ∧ t.reopen.length ≤ 1 ∧
        t.pointed = m.pointed := by
    obtain ⟨a,b,c,d⟩ := targeted ok
    exact ⟨by omega,b,c ▸ h.reopen,d⟩
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · cases input with
    | native o e =>
      dsimp only at ok
      split at ok <;> try contradiction
      rename_i ready
      cases ok
      obtain ⟨a,b,c,d⟩ := one ready
      exact ⟨a,b,c,d⟩
    | assist o a =>
      cases ok
      unfold assist
      split
      · exact ⟨h.todo,rfl,h.reopen,rfl⟩
      · exact ⟨by simp,rfl,h.reopen,rfl⟩
      · exact ⟨h.todo,rfl,h.reopen,rfl⟩
    | pasted =>
      dsimp only at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i ready
      cases ok
      exact one ready
    | clock | appearance =>
      cases ok
      refine ⟨?_,rfl,h.reopen,rfl⟩
      dsimp only
      split <;> simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] <;> omega
    | reopen =>
      dsimp only at ok
      split at ok <;> try contradiction
      cases ok
      exact ⟨h.todo,rfl,by simp,rfl⟩
    | pump =>
      cases ok
      refine ⟨?_,rfl,h.reopen,rfl⟩
      have := List.length_filter_le (fun o => m.state.windows[o]?.any (fun w => w.dirty)) m.state.roster.owners
      dsimp only
      rw [List.length_map]
      omega
    | quit =>
      cases ok
      exact ⟨h.todo,rfl,h.reopen,rfl⟩
    | _ =>
      dsimp only at ok
      split at ok <;> try contradiction
      rename_i ready
      cases ok
      exact one ready
  · contradiction

private theorem target_listed {m t : Machine σ μ ε ρ lim} {o : Owner} {e : HostInput μ ρ}
    (ok : target m o e = .ok t) (h : m.Listed) : t.Listed := by
  unfold target at ok
  split at ok
  · cases ok; exact ⟨h.declared,h.roster,h.windows,by simp,h.added,h.reopen,h.pointed⟩
  · contradiction

/-- The end of a transfer leaves at most one turn. -/
theorem completeClipboard_listed {m t : Machine σ μ ε ρ lim} {o : Owner} {msg : Option μ}
    (ok : m.completeClipboard o msg = .ok t) (h : m.Listed) : t.Listed := by
  have freed : ({m with clipboard := none} : Machine σ μ ε ρ lim).Listed :=
    ⟨h.declared,h.roster,h.windows,h.todo,h.added,h.reopen,h.pointed⟩
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · split at ok
    · exact target_listed ok freed
    · cases ok; exact freed
  · cases ok; exact freed

/-- And so does the answer to a paste. -/
theorem completePaste_listed {m t : Machine σ μ ε ρ lim} {o : Owner} {text : Option String}
    (ok : m.completePaste o text = .ok t) (h : m.Listed) : t.Listed := by
  simp only [Machine.completePaste,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i first
  have freed := completeClipboard_listed first h
  split at ok
  · split at ok
    · exact target_listed ok freed
    · cases ok; exact freed
  · cases ok; exact freed

private theorem openAll_size (cfg : Runtime.Config μ lim) (slots : List (Slot μ))
    (a b : Std.HashMap Owner (WindowState μ lim)) (ok : openAll cfg slots a = .ok b) :
    b.size ≤ a.size + slots.length := by
  induction slots generalizing a with
  | nil => cases ok; exact Nat.le_refl _
  | cons slot rest ih =>
    simp only [openAll,bind,Except.bind] at ok
    split at ok <;> try contradiction
    have := ih _ ok
    have size (w : WindowState μ lim) : (a.insert slot.owner w).size ≤ a.size + 1 := Std.HashMap.size_insert_le
    rename_i w _
    have := size (fresh w 0 {})
    rw [List.length_cons]
    omega

/-- So does the start, before its first budget. -/
theorem seed_listed {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) : m.Listed := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i ws declared
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  have count := Scene.checked_count declared
  have d := WindowRoster.reconcile_count WindowRoster.empty ws {}
  have size := openAll_size _ _ _ _ success
  rw [Std.HashMap.size_empty] at size
  cases ok
  exact ⟨count,Nat.le_trans d.1 count,by have := d.2.1; dsimp only; omega,Nat.zero_le _,Nat.le_trans d.2.2.1 count,Nat.zero_le _,
    Nat.zero_le _⟩

/-- A selected window is the stored one, or nothing holds the pointer in it. -/
theorem selection_free (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    ∀ x ∈ (selection p m).2.2.1.toList, m.state.windows[x.1.owner]? = some x.2 ∨
      (m.state.windows[x.1.owner]? = none ∧ x.2.host.route.grab = none) :=
  decide_all p m
    (fun o w => m.state.windows[o]? = some w ∨ (m.state.windows[o]? = none ∧ w.host.route.grab = none))
    (fun _ _ _ miss => .inr ⟨miss,rfl⟩) (fun _ _ hit => .inl hit)

/-- What a slot does to the grab of its window, by the rule of the publisher that it calls. A slot that
draws nothing leaves it. -/
theorem paint_settles (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (x : Slot μ × WindowState μ lim)
    (h : x.2.host.route.Anchored) :
    let post := paint mode failed changed native x
    Runtime.Settles post.published (endsWindow failed changed x.2 || post.withdrawn) x.2 post.state ∧
      post.state.host.route.Anchored := by
  unfold paint repaint endsWindow asks
  split
  · rename_i bad
    simp only [bad,Bool.not_true,Bool.false_and]
    exact ⟨rfl,h⟩
  rename_i good
  simp only [Bool.not_eq_true] at good
  split
  · rename_i draw
    rw [good,draw]
    exact ⟨Runtime.publishWindow_settles mode (offeredWindow changed x.2) x.1.window
        (native x.1.window.key) h,
      Runtime.publishWindow_anchored mode (offeredWindow changed x.2) x.1.window _ (.inr h)⟩
  · rename_i idle
    simp only [Bool.not_eq_true] at idle
    rw [good,idle]
    exact ⟨rfl,h⟩

/-- What a slot tells the monitor of protected actions, by the rule of the publisher that it calls. A
slot that draws nothing tells it nothing. -/
theorem paint_watch (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (x : Slot μ × WindowState μ lim) :
    let post := paint mode failed changed native x
    Runtime.Watched post.published (endsWindow failed changed x.2 || post.withdrawn) x.2 post.state := by
  unfold paint repaint endsWindow asks
  split
  · rename_i bad
    simp only [bad,Bool.not_true,Bool.false_and]
    exact ⟨rfl,rfl,rfl⟩
  rename_i good
  simp only [Bool.not_eq_true] at good
  split
  · rename_i draw
    rw [good,draw]
    exact Runtime.publishWindow_watch mode (offeredWindow changed x.2) x.1.window (native x.1.window.key)
  · rename_i idle
    simp only [Bool.not_eq_true] at idle
    rw [good,idle]
    exact ⟨rfl,rfl,rfl⟩

/-- A departure is the end of its window for the monitor too. -/
theorem departure_watch (old : Std.HashMap Owner (WindowState μ lim)) (o : Owner)
    (next : WindowState μ lim) (hit : departure? old o = some next) :
    ∃ w, old[o]? = some w ∧ Runtime.Watched false true w next := by
  obtain ⟨w,stored,rfl,_⟩ := departure_ledger old o next hit
  exact ⟨w,stored,Runtime.shutdown_watch w⟩

/-- A departure waits only for its callbacks. Its tree and lifetimes are gone. -/
theorem departure_shows (old : Std.HashMap Owner (WindowState μ lim)) (o : Owner)
    (next : WindowState μ lim) (hit : departure? old o = some next) :
    ∃ w, old[o]? = some w ∧ Runtime.Unpublished true w next := by
  obtain ⟨w,stored,rfl,_⟩ := departure_ledger old o next hit
  exact ⟨w,stored,Runtime.shutdown_shows w⟩

/-- It waits for a new view as before, and its router still knows whether the last one was out of date. -/
theorem departure_tags (old : Std.HashMap Owner (WindowState μ lim)) (o : Owner)
    (next : WindowState μ lim) (hit : departure? old o = some next) :
    ∃ w, old[o]? = some w ∧ next.renewal = w.renewal ∧ next.host.route.Tags w.host.route := by
  obtain ⟨w,stored,rfl,_⟩ := departure_ledger old o next hit
  exact ⟨w,stored,rfl,by simp only [Runtime.shutdown]; exact Host.close_tags ..⟩

end History

/-! ## Everything that a set of windows stores (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

`Runtime.State.Stored` for each window of a machine, also for one that is closing. Each part of a budget keeps
it: the input, the commands and the publication. -/

/-- What each window keeps for its next frame is within the limits. -/
def State.Stored (s : State σ μ lim) : Prop :=
  ∀ (o : Owner) (w : WindowState μ lim), s.windows[o]? = some w → Runtime.State.Stored w

private theorem fresh_stored (cfg : Runtime.Config μ lim) (now : Instant) (a : Appearance) :
    (fresh cfg now a).Stored :=
  .blank rfl rfl rfl ⟨fun _ none => (nomatch none),Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ rfl

private theorem aged_stored (old : Bool) (cfg : Runtime.Config μ lim) (now : Instant) (a : Appearance) :
    (aged old (fresh cfg now a)).Stored :=
  .blank rfl rfl rfl ⟨fun _ none => (nomatch none),Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ rfl

private theorem State.Stored.insert {s : State σ μ lim} (h : s.Stored) {o : Owner} {w : WindowState μ lim}
    (new : Runtime.State.Stored w) : ∀ (q : Owner) v, (s.windows.insert o w)[q]? = some v →
      Runtime.State.Stored v := by
  intro q v found
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · cases found; exact new
  · exact h q v found

private theorem drainInput_stored (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim) (incoming : Host.Output μ lim)
    (h : m.state.Stored) (own : Runtime.State.Stored w) :
    (drainInput mode p m o e w incoming).1.state.Stored := by
  unfold drainInput absorb
  dsimp only
  have next := Runtime.update_stored mode (capture p)
    {m.single w with model := (m.state.model,incoming.writes.reverse)} {incoming with clips := []} [] e m.drive
    ⟨own.tree,own.front,own.capture,own.transitions,own.animation,own.corrections,own.layers⟩
  exact h.insert ⟨next.tree,next.front,next.capture,next.transitions,next.animation,next.corrections,next.layers⟩

/-- The input part of a budget, in both profiles. -/
theorem stage_stored (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (h : m.state.Stored) : (serve mode p m).1.state.Stored ∧
      ∀ cfg, (Restricted.stage cfg mode p m).1.state.Stored := by
  unfold serve Restricted.stage
  cases m.todo with
  | nil => exact ⟨h,fun _ => h⟩
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    dsimp only
    split
    · rename_i w stored
      exact ⟨drainInput_stored mode p {m with todo := tail} q i w _ h (h q w stored),
        fun _ => drainInput_stored mode p {m with todo := tail} q i w _ h (h q w stored)⟩
    · exact ⟨h,fun _ => h⟩

private theorem issueOne_stored {serialize : Bool} {f g : Flow σ μ ε lim} {o : Owner} {c : Cmd μ ε}
    (h : f.state.Stored) (ok : issueOne serialize f o c = some g) : g.state.Stored := by
  unfold issueOne at ok
  dsimp only at ok
  split at ok
  · rename_i w found
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact h
    split at ok <;> try contradiction
    cases ok
    have own := h o w (Option.filter_eq_some_iff.mp found).1
    exact h.insert (Runtime.update_stored _ _ _ _ _ _ _
      ⟨own.tree,own.front,own.capture,own.transitions,own.animation,own.corrections,own.layers⟩)
  · split at ok <;> cases ok
    · exact h
    · unfold retired
      cases c <;> exact h

private theorem issueAll_stored (serialize : Bool) (f : Flow σ μ ε lim) (cs : List (Owner × Cmd μ ε))
    (h : f.state.Stored) : (issueAll serialize f cs).1.state.Stored := by
  induction cs generalizing f with
  | nil => exact h
  | cons x cs ih =>
    rw [issueAll]
    split
    · exact h
    · exact ih _ (issueOne_stored h (by assumption))

private theorem Restricted.issue_stored (policy : Capability.Policy) (serialize : Bool) (f : Flow σ μ ε lim)
    (cs : List (Owner × Cmd μ ε)) (h : f.state.Stored) : (issue policy serialize f cs).1.state.Stored := by
  induction cs generalizing f with
  | nil => exact h
  | cons x cs ih =>
    rw [issue]
    split
    · exact ih _ h
    · split
      · exact h
      · exact ih _ (issueOne_stored h (by assumption))

namespace History

/-- The commands of a budget. -/
theorem flush_stored (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim) (a : Output μ ε)
    (h : m.state.Stored) : (flushCommands profile m a).1.state.Stored := by
  cases profile with
  | none =>
    dsimp only [flushCommands]
    rw [flush_eq]
    exact issueAll_stored _ _ _ h
  | some cfg =>
    dsimp only [flushCommands]
    rw [Restricted.checkedFlush_eq]
    exact Restricted.issue_stored _ _ _ _ h

private theorem paint_stored (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (x : Slot μ × WindowState μ lim) (h : Runtime.State.Stored x.2) :
    Runtime.State.Stored (paint mode failed changed native x).state := by
  unfold paint repaint
  split
  · have := Runtime.keepView_stored h
    exact ⟨this.tree,this.front,this.capture,this.transitions,this.animation,this.corrections,this.layers⟩
  split
  · exact Runtime.publishWindow_stored _ _ _ _ ⟨h.tree,h.front,h.capture,h.transitions,h.animation,h.corrections,h.layers⟩
  · exact h

/-- The publication, with new windows, refused views and windows that go. -/
theorem publication_stored (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (h : m.state.Stored) :
    (publication profile mode p m a).1.state.Stored := by
  have result := (publication_map profile mode p m a).2
  split at result
  · rw [result]; exact h
  obtain ⟨_,out,windows⟩ := result
  intro o w stored
  rw [windows,posted_lookup] at stored
  split at stored
  · rename_i x found
    cases stored
    obtain ⟨mem,rfl⟩ := paintedSlot_mem found
    exact paint_stored _ _ _ _ x (decide_all p m (fun _ w => Runtime.State.Stored w)
      (fun _ _ _ _ => aged_stored ..) h x mem)
  · split at stored <;> try contradiction
    obtain ⟨v,_,rfl,_⟩ := departure_ledger _ _ _ stored
    exact Runtime.shutdown_stored v

/-- A launch, before its first budget. -/
theorem seed_stored {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) : m.state.Stored := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  exact openAll_fresh _ _ _ _ success (fun w => Runtime.State.Stored w)
    (fun _ _ => fresh_stored ..) (by simp)

end History

private theorem target_state {m t : Machine σ μ ε ρ lim} {o : Owner} {e : HostInput μ ρ}
    (ok : target m o e = .ok t) : t.state = m.state := by
  unfold target at ok
  split at ok <;> cases ok
  rfl

/-- An accepted input changes no stored view. -/
theorem accept_stored {m t : Machine σ μ ε ρ lim} {input : Input μ ρ} {errors : List Error}
    (ok : accept m input = .ok (t,errors)) (h : m.state.Stored) : t.state.Stored := by
  simp only [accept,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases input with
    | assist o a =>
      cases ok
      unfold assist
      split
      · exact h
      · exact h
      · rename_i w _ id _ reply
        have own : Runtime.State.Stored w := by
          simp only [assistReply] at reply
          split at reply <;> try contradiction
          split at reply <;> try contradiction
          rename_i v stored
          split at reply <;> try contradiction
          simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at reply
          obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := reply
          exact h _ _ stored
        exact h.insert ⟨own.tree,own.front,own.capture,own.transitions,own.animation,own.corrections,own.layers⟩
    | _ =>
      dsimp only at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact h)
        | (cases ok
           intro o w stored
           exact h o w (by simpa only [← target_state (by assumption)] using stored))
  · contradiction

/-! ## Where the messages of a machine come from (review/PLAN.md §4b.inv)

One run of a set of windows. `P o` holds for every handler of the views that window `o` keeps, and `Q o` for
every message that waits for it or that its views and subscriptions can give. A turn has two halves. The first
hands messages to the program, so its model changes, and the views on the screen stay. The second draws the
views of the new model. Between them the two properties may become weaker (`Machine.Every.mono`), so they may
speak about the model. -/

/-- The declared views of each window have its property. -/
def Declares (P : Owner → Handlers μ → Prop) (ws : WindowSet μ) : Prop :=
  ∀ w ∈ ws.windows, ∀ o : Owner, o.key = w.key → ∀ n ∈ w.content.nodes, n.Every (P o)

/-- What a machine keeps comes from the program: views with `P`, and messages with `Q`. -/
structure Machine.Every (P : Owner → Handlers μ → Prop) (Q : Owner → μ → Prop) (m : Machine σ μ ε ρ lim) : Prop where
  /-- Also for windows that wait for their last messages only. -/
  windows : ∀ (o : Owner) w, m.state.windows[o]? = some w → Runtime.State.Every (P o) (Q o) w
  todo : ∀ x ∈ m.todo, x.2.Gives (Q x.1)
  waiting : ∀ x ∈ m.waiting, x.2.Gives (Q x.1)
  declared : Declares P m.state.declared
  /-- The timers of the application. Any window may get their messages. -/
  global : ∀ o, m.state.global.Every (P o) (Q o)
  subscriptions : ∀ x ∈ m.state.subscriptions, ∀ o, x.Gives (Q o)
  policies : ∀ o, m.state.cfg.host.routing.Gives (Q o)

/-- The model after these messages. -/
def _root_.LeanGtk.Program.after (p : Program σ μ ε ρ) (model : σ) (msgs : List μ) : σ :=
  msgs.foldl (fun s m => (p.update m s).1) model

/-- What the program answers to messages and effects. -/
structure _root_.LeanGtk.Program.Gives (Q : Owner → μ → Prop) (p : Program σ μ ε ρ) : Prop where
  commands : ∀ o msg model, Q o msg → ∀ c ∈ (p.update msg model).2, c.Gives (Q o)
  effects : ∀ o id r msg, p.onEffect id r = some msg → Q o msg

/-- What the program shows for this model and what it hears. -/
structure _root_.LeanGtk.Program.Shows (P : Owner → Handlers μ → Prop) (Q : Owner → μ → Prop)
    (p : Program σ μ ε ρ) (model : σ) : Prop where
  views : ∀ lim scale ws, p.windows model lim scale = .ok ws → Declares P ws
  subscriptions : ∀ x ∈ p.subscriptions model, ∀ o, x.Gives (Q o)

/-- The messages that an input brings along satisfy `Q`. -/
def Input.Gives (Q : Owner → μ → Prop) : Input μ ρ → Prop
  | .service o m | .taskDone o _ m => Q o m
  | _ => True

section
variable {P : Owner → Handlers μ → Prop} {Q : Owner → μ → Prop}

/-- Weaker properties. The policies of the host have to be asked again. -/
theorem Machine.Every.mono {P' : Owner → Handlers μ → Prop} {Q' : Owner → μ → Prop} {m : Machine σ μ ε ρ lim}
    (h : m.Every P Q) (views : ∀ o h, P o h → P' o h) (says : ∀ o x, Q o x → Q' o x)
    (given : ∀ (o : Owner) w, m.state.windows[o]? = some w → w.cfg.host.routing.Gives (Q' o))
    (base : ∀ o, m.state.cfg.host.routing.Gives (Q' o)) : m.Every P' Q' where
  windows o w there := (h.windows o w there).mono (views o) (says o) (given o w there)
  todo x mem := (h.todo x mem).mono (says _)
  waiting x mem := by
    have := h.waiting x mem
    obtain ⟨o,c⟩ := x
    cases c <;> first | trivial | exact says _ _ this
  declared w mem o key n here := Nested.Every.mono (fun _ => views o _) (h.declared w mem o key n here)
  global o := (h.global o).mono (views o) (says o)
  subscriptions x mem o := (h.subscriptions x mem o).mono (says o)
  policies := base

private theorem insert_every {ws : Std.HashMap Owner (WindowState μ lim)}
    (h : ∀ (o : Owner) w, ws[o]? = some w → Runtime.State.Every (P o) (Q o) w) {o : Owner} {w : WindowState μ lim}
    (new : Runtime.State.Every (P o) (Q o) w) :
    ∀ (q : Owner) v, (ws.insert o w)[q]? = some v → Runtime.State.Every (P q) (Q q) v := by
  intro q v found
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases eq_of_beq same
    cases found; exact new
  · exact h q v found

private theorem capture_gives {R : μ → Prop} {p : Program σ μ ε ρ}
    (answers : ∀ msg model, R msg → ∀ c ∈ (p.update msg model).2, c.Gives R) (msgs : List μ)
    (all : ∀ x ∈ msgs, R x) (b : Snapshot.Batch (σ × List (Cmd μ ε)) μ ε) (none : b.commands = [])
    (old : ∀ c ∈ b.model.2, c.Gives R) :
    (msgs.foldl (Snapshot.update (capture p)) b).commands = [] ∧
      (∀ c ∈ (msgs.foldl (Snapshot.update (capture p)) b).model.2, c.Gives R) ∧
        (msgs.foldl (Snapshot.update (capture p)) b).model.1 = p.after b.model.1 msgs := by
  induction msgs generalizing b with
  | nil => exact ⟨none,old,rfl⟩
  | cons x xs ih =>
    refine ih (fun y mem => all y (.tail _ mem)) _ (by simp [Snapshot.update,capture,none]) fun c mem => ?_
    simp only [Snapshot.update,capture,List.reverseAux_eq,List.mem_append,List.mem_reverse] at mem
    rcases mem with mem | mem
    · exact answers x b.model.1 (all x (.head _)) c mem
    · exact old c mem

private theorem foldr_mem {β γ : Type} (o : β) (cs : List γ) (acc : List (β × γ)) (x : β × γ)
    (mem : x ∈ cs.foldr (fun c acc => (o,c) :: acc) acc) : (x.1 = o ∧ x.2 ∈ cs) ∨ x ∈ acc := by
  induction cs with
  | nil => exact .inr mem
  | cons c cs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl ⟨rfl,.head _⟩
    · exact (ih mem).imp (fun h => ⟨h.1,.tail _ h.2⟩) id

private theorem drainInput_every {p : Program σ μ ε ρ} (program : p.Gives Q) {m : Machine σ μ ε ρ lim}
    (h : m.Every P Q) (o : Owner) (e : HostInput μ ρ) {w : WindowState μ lim} (own : Runtime.State.Every (P o) (Q o) w)
    {incoming : Host.Output μ lim} (inputs : incoming.Says (P o) (Q o)) :
    (drainInput .ordinary p m o e w incoming).1.Every P Q ∧
      (∀ x ∈ (drainInput .ordinary p m o e w incoming).2.processed, Q x.1 x.2) ∧
        (drainInput .ordinary p m o e w incoming).1.state.model =
          p.after m.state.model ((drainInput .ordinary p m o e w incoming).2.processed.map Prod.snd) := by
  have taken := (Host.drain_says inputs.1).2
  have writes : ∀ c ∈ (incoming.writes.reverse : List (Cmd μ ε)), c.Gives (Q o) := by
    intro c mem
    obtain ⟨clip,_,eq⟩ := List.mem_filterMap.mp (List.mem_reverse.mp mem)
    split at eq <;> cases eq
    trivial
  have batch := capture_gives (p := p) (program.commands o) (Host.drain incoming.state).messages taken
    ⟨(m.state.model,incoming.writes.reverse),[]⟩ rfl writes
  rw [← Snapshot.fold_eq] at batch
  have next := Runtime.update_every (P := P o) (Q := Q o) (capture p)
    (s := {m.single w with model := (m.state.model,incoming.writes.reverse)}) ⟨⟨own.1.1,own.1.2⟩,own.2⟩
    (incoming := {incoming with clips := []}) inputs.1 (commands := []) (by simp)
    (by intro c mem; exact absurd (batch.1 ▸ mem) (by simp)) e m.drive
  unfold drainInput absorb
  dsimp only
  refine ⟨⟨insert_every h.windows ⟨next.1.1,next.1.2⟩,fun x mem => ?_,fun x mem => ?_,h.declared,h.global,
    h.subscriptions,h.policies⟩,fun x mem => ?_,?_⟩
  · split at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact inputs.2
      · exact h.todo x mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · trivial
      · exact h.todo x mem
    · exact h.todo x mem
  · simp only [Machine.waiting,List.mem_append,List.mem_reverse] at mem
    rcases mem with mem | mem
    · exact h.waiting x (List.mem_append_left _ mem)
    · rcases foldr_mem _ _ _ _ mem with ⟨eq,mem⟩ | mem
      · exact eq ▸ batch.2.1 x.2 mem
      · exact h.waiting x (List.mem_append_right _ (List.mem_reverse.mpr mem))
  · obtain ⟨m',here,rfl⟩ := List.mem_map.mp mem
    exact next.2 m' here
  · simp only [List.map_map,Function.comp_def,List.map_id']
    exact batch.2.2

private theorem cutInput_says [Unicode.LineEndsAlone] (cfg : Restricted.Profile) {p : Program σ μ ε ρ} {s : Runtime.State σ μ lim} {P : Handlers μ → Prop}
    {Q : μ → Prop} (gives : ∀ h, P h → h.Gives Q) (effects : ∀ id r m, p.onEffect id r = some m → Q m)
    (h : s.Every P Q) {e : HostInput μ ρ} (inputs : e.Gives Q) : (Restricted.cutInput cfg p s e).Says P Q := by
  unfold Restricted.cutInput
  split
  · exact Runtime.receiveInput_says gives effects h inputs
  · rename_i r eq
    unfold Restricted.deniedCut? at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    dsimp only at eq
    split at eq <;> cases eq
    have out := Route.refusedCut_says (Host.routing_gives h.2.2.2 h.2.2.1) (h.1.1.1.arm s.stagedDrag)
      s.dispatchHost.clock.now _ _ (by assumption)
    refine Host.enqueueTransactions_says (P := P) (Q := Q) ?_ fun x mem => out.2 x.1 (List.mem_map_of_mem mem)
    exact ⟨⟨out.1,h.1.1.2⟩,h.1.2⟩

/-- **The first half of a turn**, in both profiles: the program gets messages with `Q`, and what waits after it
has the two properties again. -/
theorem stage_every [Unicode.LineEndsAlone] {p : Program σ μ ε ρ} (program : p.Gives Q) (gives : ∀ o h, P o h → h.Gives (Q o))
    {m : Machine σ μ ε ρ lim} (h : m.Every P Q) (profile : Option Restricted.Profile) :
    let part := match profile with
      | none => serve .ordinary p m
      | some cfg => Restricted.stage cfg .ordinary p m
    part.1.Every P Q ∧ (∀ x ∈ part.2.processed, Q x.1 x.2) ∧
      part.1.state.model = p.after m.state.model (part.2.processed.map Prod.snd) := by
  have rest (o : Owner) (e : HostInput μ ρ) (tail : List (Owner × HostInput μ ρ)) (full : m.todo = (o,e) :: tail) :
      ({m with todo := tail} : Machine σ μ ε ρ lim).Every P Q :=
    ⟨h.windows,fun x mem => h.todo x (by rw [full]; exact .tail _ mem),h.waiting,h.declared,h.global,
      h.subscriptions,h.policies⟩
  have go (cut : Runtime.State σ μ lim → HostInput μ ρ → Host.Output μ lim)
      (says : ∀ (o : Owner) s e, Runtime.State.Every (P o) (Q o) s → e.Gives (Q o) → (cut s e).Says (P o) (Q o))
      (o : Owner) (e : HostInput μ ρ) (tail : List (Owner × HostInput μ ρ)) (full : m.todo = (o,e) :: tail)
      (w : WindowState μ lim) (there : m.state.windows[o]? = some w) :
      let part := drainInput .ordinary p {m with todo := tail} o e w (cut (m.single w) e)
      part.1.Every P Q ∧ (∀ x ∈ part.2.processed, Q x.1 x.2) ∧
        part.1.state.model = p.after m.state.model (part.2.processed.map Prod.snd) := by
    have own := h.windows o w there
    refine drainInput_every program (rest o e tail full) o e own (says o (m.single w) e ⟨⟨own.1.1,own.1.2⟩,own.2⟩ ?_)
    exact h.todo (o,e) (by rw [full]; exact .head _)
  cases profile with
  | none =>
    dsimp only
    unfold serve
    split
    · exact ⟨h,by simp,rfl⟩
    · rename_i o e tail full
      dsimp only
      split
      · rename_i w there
        exact go (Runtime.receiveInput p) (fun o s e own i => Runtime.receiveInput_says (gives o) (program.effects o) own i)
          o e tail full w there
      · exact ⟨rest o e tail full,by simp,rfl⟩
  | some cfg =>
    dsimp only
    unfold Restricted.stage
    split
    · exact ⟨h,by simp,rfl⟩
    · rename_i o e tail full
      split
      · rename_i w there
        exact go (Restricted.cutInput cfg p) (fun o s e own i => cutInput_says cfg (gives o) (program.effects o) own i)
          o e tail full w there
      · exact ⟨rest o e tail full,by simp,rfl⟩

private theorem commandWork_every {s : State σ μ lim} {o : Owner} {w : WindowState μ lim}
    (own : Runtime.State.Every (P o) (Q o) w) {c : Cmd μ ε} (given : c.Gives (Q o)) :
    Runtime.State.Every (P o) (Q o) (commandWork s w c).state := by
  unfold commandWork
  dsimp only
  let v : WindowState μ lim := {w with host.commands.nextTask := s.nextTask,host.commands.nextEffect := s.nextEffect}
  have own' : Runtime.State.Every (P o) (Q o) v := ⟨⟨own.1.1,own.1.2.1,own.1.2.2⟩,own.2⟩
  let unit : Program Unit μ ε Unit := {
    init := ((),[]), update := fun _ _ => ((),[]),scene := fun _ => {toWindowSpec := s.declared.windows.head s.declared.nonempty} }
  refine (Runtime.update_every unit own' (incoming := {state := v.host}) own'.1 (commands := [c])
    (List.forall_mem_singleton.mpr given) (fun c mem => ?_) .pump .grid).1
  have none (msgs : List μ) (b : Snapshot.Batch Unit μ ε) (empty : b.commands = []) (p : Program Unit μ ε Unit)
      (silent : ∀ x y, (p.update x y).2 = []) : (msgs.foldl (Snapshot.update p) b).commands = [] := by
    induction msgs generalizing b with
    | nil => exact empty
    | cons x xs ih => exact ih _ (by simp [Snapshot.update,empty,silent])
  rw [Snapshot.fold_eq,none _ _ rfl _ (fun _ _ => rfl)] at mem
  cases mem

private theorem issueOne_every {serialize : Bool} {f g : Flow σ μ ε lim} {o : Owner} {c : Cmd μ ε}
    (h : ∀ (o : Owner) w, f.state.windows[o]? = some w → Runtime.State.Every (P o) (Q o) w) (given : c.Gives (Q o))
    (ok : issueOne serialize f o c = some g) :
    (∀ (o : Owner) w, g.state.windows[o]? = some w → Runtime.State.Every (P o) (Q o) w) ∧
      g.state.declared = f.state.declared ∧ g.state.global = f.state.global ∧
        g.state.subscriptions = f.state.subscriptions ∧ g.state.cfg = f.state.cfg ∧ g.state.model = f.state.model := by
  unfold issueOne at ok
  dsimp only at ok
  split at ok
  · rename_i w found
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact ⟨h,rfl,rfl,rfl,rfl,rfl⟩
    split at ok <;> try contradiction
    cases ok
    exact ⟨insert_every h (commandWork_every (h o w (Option.filter_eq_some_iff.mp found).1) given),rfl,rfl,rfl,rfl,rfl⟩
  · split at ok <;> cases ok
    · exact ⟨h,rfl,rfl,rfl,rfl,rfl⟩
    · unfold retired
      cases c <;> exact ⟨h,rfl,rfl,rfl,rfl,rfl⟩

private theorem issueAll_every (serialize : Bool) (cs : List (Owner × Cmd μ ε)) (f : Flow σ μ ε lim)
    (h : ∀ (o : Owner) w, f.state.windows[o]? = some w → Runtime.State.Every (P o) (Q o) w)
    (given : ∀ x ∈ cs, x.2.Gives (Q x.1)) (issue : Flow σ μ ε lim → List (Owner × Cmd μ ε) → Flow σ μ ε lim × List (Owner × Cmd μ ε))
    (none : ∀ f, issue f [] = (f,[]))
    (some' : ∀ f o c rest, issue f ((o,c) :: rest) = (f,(o,c) :: rest) ∨ (∃ out, issue f ((o,c) :: rest) =
      issue {f with out} rest) ∨ ∃ next, issueOne serialize f o c = some next ∧ issue f ((o,c) :: rest) = issue next rest) :
    let r := issue f cs
    (∀ (o : Owner) w, r.1.state.windows[o]? = some w → Runtime.State.Every (P o) (Q o) w) ∧
      r.1.state.declared = f.state.declared ∧ r.1.state.global = f.state.global ∧
        r.1.state.subscriptions = f.state.subscriptions ∧ r.1.state.cfg = f.state.cfg ∧
          r.1.state.model = f.state.model ∧ ∀ x ∈ r.2, x.2.Gives (Q x.1) := by
  induction cs generalizing f with
  | nil => rw [none]; exact ⟨h,rfl,rfl,rfl,rfl,rfl,by simp⟩
  | cons x cs ih =>
    obtain ⟨o,c⟩ := x
    have tail : ∀ x ∈ cs, x.2.Gives (Q x.1) := fun x mem => given x (.tail _ mem)
    rcases some' f o c cs with eq | ⟨out,eq⟩ | ⟨next,done,eq⟩ <;> rw [eq]
    · exact ⟨h,rfl,rfl,rfl,rfl,rfl,given⟩
    · exact ih {f with out} h tail
    · have one := issueOne_every h (given _ (.head _)) done
      have all := ih next one.1 tail
      exact ⟨all.1,all.2.1.trans one.2.1,all.2.2.1.trans one.2.2.1,all.2.2.2.1.trans one.2.2.2.1,
        all.2.2.2.2.1.trans one.2.2.2.2.1,all.2.2.2.2.2.1.trans one.2.2.2.2.2,all.2.2.2.2.2.2⟩

/-- The commands of a budget. -/
theorem History.flush_every (profile : Option Restricted.Profile) {m : Machine σ μ ε ρ lim} (a : Output μ ε)
    (h : m.Every P Q) : (flushCommands profile m a).1.Every P Q ∧
      (flushCommands profile m a).1.state.model = m.state.model := by
  have done (r : Flow σ μ ε lim × List (Owner × Cmd μ ε)) (weight : Weight r.2 [])
      (all : (∀ (o : Owner) w, r.1.state.windows[o]? = some w → Runtime.State.Every (P o) (Q o) w) ∧
        r.1.state.declared = m.state.declared ∧ r.1.state.global = m.state.global ∧
          r.1.state.subscriptions = m.state.subscriptions ∧ r.1.state.cfg = m.state.cfg ∧
            r.1.state.model = m.state.model ∧ ∀ x ∈ r.2, x.2.Gives (Q x.1)) :
      ({m with state := r.1.state,clipboard := r.1.clipboard,pending := r.2,staged := [],weight} :
        Machine σ μ ε ρ lim).Every P Q ∧ r.1.state.model = m.state.model := by
    obtain ⟨windows,declared,global,subs,cfg,model,left⟩ := all
    refine ⟨⟨windows,h.todo,fun x mem => left x (by simpa [Machine.waiting] using mem),?_,?_,?_,?_⟩,model⟩ <;> dsimp only
    · rw [declared]; exact h.declared
    · rw [global]; exact h.global
    · rw [subs]; exact h.subscriptions
    · rw [cfg]; exact h.policies
  cases profile with
  | none =>
    dsimp only [flushCommands]
    rw [flush_eq]
    refine done (issueAll m.serializeClipboard ⟨m.state,m.clipboard,a⟩ m.waiting) _ (issueAll_every m.serializeClipboard _ _ h.windows h.waiting (issueAll m.serializeClipboard) (fun _ => rfl) ?_)
    intro f o c rest
    rw [issueAll]
    cases found : issueOne m.serializeClipboard f o c with
    | none => exact .inl rfl
    | some next => exact .inr (.inr ⟨next,rfl,rfl⟩)
  | some cfg =>
    dsimp only [flushCommands]
    rw [Restricted.checkedFlush_eq]
    refine done (Restricted.issue cfg.policy m.serializeClipboard ⟨m.state,m.clipboard,a⟩ m.waiting) _ (issueAll_every m.serializeClipboard _ _ h.windows h.waiting (Restricted.issue cfg.policy m.serializeClipboard)
      (fun _ => rfl) ?_)
    intro f o c rest
    rw [Restricted.issue]
    split
    · exact .inr (.inl ⟨_,rfl⟩)
    · cases found : issueOne m.serializeClipboard f o c with
      | none => exact .inl rfl
      | some next => exact .inr (.inr ⟨next,rfl,rfl⟩)

private theorem windowSubs_gives {R : μ → Prop} (key : WindowKey) {subs : List (Sub μ)} (h : ∀ x ∈ subs, x.Gives R) :
    ∀ x ∈ windowSubs key subs, x.Gives R := by
  intro x mem
  obtain ⟨y,here,eq⟩ := List.mem_filterMap.mp mem
  have own : (y.within (· == key)).Gives R := by
    unfold Sub.within
    split
    · exact (h y here).bare
    · exact h y here
  split at eq <;> cases eq
  exact own

private theorem fresh_every {o : Owner} {cfg : Runtime.Config μ lim} (given : cfg.host.routing.Gives (Q o))
    (now : Instant) (a : Appearance) : Runtime.State.Every (P o) (Q o) (fresh cfg now a) :=
  ⟨⟨⟨⟨fun _ no => (nomatch no),Lifecycle.empty_every,⟨fun _ no => (nomatch no),fun _ _ no => (nomatch no)⟩,fun _ no => (nomatch no),
    fun _ no => (nomatch no),fun _ no => (nomatch no),fun _ no => (nomatch no)⟩,
    ⟨fun no => (nomatch no),fun no => (nomatch no)⟩⟩,by simp [fresh],by simp [fresh]⟩,
    fun _ no => (nomatch no),fun _ no => (nomatch no),given⟩

private theorem aged_every {o : Owner} {w : WindowState μ lim} (h : Runtime.State.Every (P o) (Q o) w) (old : Bool) :
    Runtime.State.Every (P o) (Q o) (aged old w) := h

private def Posting.Every (P : Owner → Handlers μ → Prop) (Q : Owner → μ → Prop) (a : Posting μ ε ρ lim) : Prop :=
  (∀ (o : Owner) w, a.windows[o]? = some w → Runtime.State.Every (P o) (Q o) w) ∧ ∀ x ∈ a.todo, x.2.Gives (Q x.1)

private theorem Posting.add_every {a : Posting μ ε ρ lim} (h : a.Every P Q) (o : Owner)
    {post : Runtime.Publication Unit μ lim} (says : post.Says (P o) (Q o)) : (a.add o post).Every P Q := by
  refine ⟨h.1,fun x mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · unfold again at mem
    repeat' split at mem
    all_goals first
      | (cases List.mem_singleton.mp mem; exact says.2)
      | (cases List.mem_singleton.mp mem; trivial)
      | cases mem
  · exact h.2 x mem

private theorem remove_every [Unicode.LineEndsAlone] (gives : ∀ o h, P o h → h.Gives (Q o)) {old : Std.HashMap Owner (WindowState μ lim)}
    (kept : ∀ (o : Owner) w, old[o]? = some w → Runtime.State.Every (P o) (Q o) w) (os : List Owner)
    {a : Posting μ ε ρ lim} (h : a.Every P Q) : (os.foldl (Posting.remove old) a).Every P Q := by
  induction os generalizing a with
  | nil => exact h
  | cons o os ih =>
    refine ih ?_
    unfold Posting.remove
    split
    · exact h
    · rename_i w there
      have says := Runtime.shutdown_says (gives o) (kept o w there)
      have next := Posting.add_every h o says
      dsimp only
      split
      · exact ⟨insert_every next.1 says.1,next.2⟩
      · exact next

private theorem show_every [Unicode.LineEndsAlone] (silent : ∀ o, P o {}) (gives : ∀ o h, P o h → h.Gives (Q o)) (failed changed : Bool)
    {subs : List (Sub μ)} (heard : ∀ x ∈ subs, ∀ o, x.Gives (Q o)) (xs : List (Slot μ × WindowState μ lim))
    (each : ∀ x ∈ xs, Runtime.State.Every (P x.1.owner) (Q x.1.owner) x.2 ∧
      ∀ n ∈ x.1.window.content.nodes, n.Every (P x.1.owner)) {a : Posting μ ε ρ lim} (h : a.Every P Q) :
    (xs.foldl (Posting.show .ordinary failed changed (windowSubs · subs)) a).Every P Q := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    refine ih (fun y mem => each y (.tail _ mem)) ?_
    obtain ⟨slot,w⟩ := x
    obtain ⟨own,views⟩ := each _ (.head _)
    have says : (repaint .ordinary failed changed (windowSubs · subs) slot.window w).Says (P slot.owner) (Q slot.owner) := by
      unfold repaint
      split
      · have kept := Runtime.keepView_says own
        exact ⟨⟨kept.1.1,kept.1.2⟩,kept.2⟩
      split
      · exact Runtime.publishWindow_says (s := History.offeredWindow changed w) (silent slot.owner)
          (gives slot.owner) ⟨own.1,own.2⟩ views (windowSubs_gives slot.window.key fun x mem => heard x mem slot.owner)
      · exact ⟨own,by simp⟩
    have next := Posting.add_every h slot.owner says
    have done := insert_every next.1 says.1
    unfold Posting.show
    dsimp only
    split
    · exact ⟨done,next.2⟩
    · exact ⟨done,next.2⟩

private theorem register_every {s : State σ μ lim} (h : ∀ o, s.global.Every (P o) (Q o)) {subs : List (Sub μ)}
    (heard : ∀ x ∈ subs, ∀ o, x.Gives (Q o)) (o : Owner) : (register s subs).1.global.Every (P o) (Q o) := by
  have timers := Host.reconcile_gives (fun x mem => heard x mem o) (h o).2.2 s.global.clock.now
  unfold register
  dsimp only
  split <;> exact ⟨(h o).1,(h o).2.1,timers⟩

/-- **The second half of a turn**: the new views and subscriptions are those of the program for its model now. -/
theorem History.publication_every [Unicode.LineEndsAlone] (profile : Option Restricted.Profile) {p : Program σ μ ε ρ} (silent : ∀ o, P o {})
    (gives : ∀ o h, P o h → h.Gives (Q o)) {m : Machine σ μ ε ρ lim} (a : Output μ ε) (h : m.Every P Q)
    (shows_ : p.Shows P Q m.state.model) : (publication profile .ordinary p m a).1.Every P Q ∧
      (publication profile .ordinary p m a).1.state.model = m.state.model := by
  unfold publication
  split
  · exact ⟨h,rfl⟩
  unfold publishWith
  have spec := decide_spec p m
  have slots := decide_all p m (fun o w => Runtime.State.Every (P o) (Q o) w)
    (fun o cfg same _ => aged_every (fresh_every (same ▸ h.policies o) _ _) _) h.windows
  generalize decide p m = r at spec slots
  obtain ⟨ws,delta,ss,failed⟩ := r
  dsimp only at spec slots ⊢
  have declared : Declares P ws := by
    have := spec.2.2.2
    split at this
    · exact shows_.views _ _ _ this
    · rw [this]; exact h.declared
  have heard : ∀ x ∈ (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
      if (m.changed && failed.isNone || !m.added.isEmpty) = true then Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
      else m.state.subscriptions), ∀ o, x.Gives (Q o) := by
    intro x mem o
    split at mem
    · cases mem
    split at mem
    · exact Sub.resolve_gives (fun x mem => shows_.subscriptions x mem o) _ x mem
    · exact h.subscriptions x mem o
  generalize (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
      if (m.changed && failed.isNone || !m.added.isEmpty) = true then Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
      else m.state.subscriptions) = subs at heard
  have base : ∀ c : Bool, let s := if c = true then register m.state subs else (m.state,[])
      (∀ o, s.1.global.Every (P o) (Q o)) ∧ (∀ x ∈ s.1.subscriptions, ∀ o, x.Gives (Q o)) ∧ s.1.cfg = m.state.cfg ∧
        s.1.model = m.state.model := by
    intro c
    cases c
    · exact ⟨h.global,h.subscriptions,rfl,rfl⟩
    · exact ⟨register_every h.global heard,heard,rfl,rfl⟩
  have base := base (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) || !m.added.isEmpty)
  have start (out : Output μ ε) : ({out} : Posting μ ε ρ lim).Every P Q := ⟨fun o w no => by simp at no,by simp⟩
  have done (out : Output μ ε) := show_every silent gives failed.isSome (m.changed && failed.isNone) heard ss.toList
    (fun x mem => ⟨slots x mem,declared _ (spec.2.1 x mem).1 _ (spec.2.1 x mem).2.symm⟩)
    (remove_every gives h.windows delta.removed (start out))
  simp only [Array.foldl_toList] at done
  have last (next : Machine σ μ ε ρ lim) (out : Output μ ε) (h : next.Every P Q) (c : Bool) :
      (if c = true then
        if next.busy then (next,out)
        else match delta.state.owners.head? with
          | some first => ({next with todo := [(first,.pump)]},out)
          | none => flushCommands profile next out
      else (next,out)).1.Every P Q ∧ (if c = true then
        if next.busy then (next,out)
        else match delta.state.owners.head? with
          | some first => ({next with todo := [(first,.pump)]},out)
          | none => flushCommands profile next out
      else (next,out)).1.state.model = next.state.model := by
    split
    · split
      · exact ⟨h,rfl⟩
      split
      · exact ⟨⟨h.windows,fun x mem => by cases List.mem_singleton.mp mem; trivial,h.waiting,h.declared,h.global,
          h.subscriptions,h.policies⟩,rfl⟩
      · exact flush_every profile out h
    · exact ⟨h,rfl⟩
  refine (last _ _ ?_ _).imp_right fun eq => eq.trans base.2.2.2
  exact ⟨(done _).1,fun x mem => (done _).2 x (List.mem_reverse.mp mem),h.waiting,declared,base.1,base.2.1,
    fun o => base.2.2.1.symm ▸ h.policies o⟩

/-- A launch, before its first budget. -/
theorem History.seed_every {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    (given : ∀ o, cfg.host.routing.Gives (Q o)) (commands : ∀ c ∈ p.init.2, ∀ o, c.Gives (Q o))
    (shows_ : p.Shows P Q p.init.1) {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) :
    m.Every P Q ∧ m.state.model = p.init.1 := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i declared checked
  split at ok <;> try contradiction
  rename_i first _
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  -- The same policies in every window, so one owner at a time.
  have all (o : Owner) := openAll_fresh _ _ _ _ success (fun w => Runtime.State.Every (P o) (Q o) w)
    (fun _ same => fresh_every (same ▸ given o) _ _) (by simp)
  refine ⟨⟨fun o w there => all o o w there,by simp,fun x mem => ?_,shows_.views _ _ _ checked,
    fun o => .initial,by simp,given⟩,rfl⟩
  simp only [Machine.waiting,List.reverse_nil,List.append_nil] at mem
  obtain ⟨c,here,rfl⟩ := List.mem_map.mp mem
  exact commands c here first

private theorem target_every {m t : Machine σ μ ε ρ lim} (h : m.Every P Q) {o : Owner} {e : HostInput μ ρ}
    (inputs : e.Gives (Q o)) (ok : target m o e = .ok t) : t.Every P Q := by
  unfold target at ok
  split at ok <;> cases ok
  exact ⟨h.windows,fun x mem => by cases List.mem_singleton.mp mem; exact inputs,h.waiting,h.declared,h.global,
    h.subscriptions,h.policies⟩

private theorem assist_every (gives : ∀ o h, P o h → h.Gives (Q o)) {m : Machine σ μ ε ρ lim} (h : m.Every P Q)
    (o : Owner) (a : Assist) : (assist m o a).Every P Q := by
  unfold assist
  split
  · exact h
  · rename_i token msg animation reply
    refine ⟨h.windows,fun x mem => ?_,h.waiting,h.declared,h.global,h.subscriptions,h.policies⟩
    cases List.mem_singleton.mp mem
    intro y mem
    cases List.mem_singleton.mp mem
    simp only [assistReply] at reply
    split at reply <;> try contradiction
    split at reply <;> try contradiction
    rename_i v stored
    split at reply <;> try contradiction
    simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at reply
    obtain ⟨root,shown,_,_,_,_,_,_,⟨r,a'⟩,performed,rfl,rfl,rfl,rfl⟩ := reply
    have ok {α : Type} {x : Result α} {y : α} (h : x.toOption = some y) : x = .ok y := by
      cases x <;> cases h; rfl
    exact A11y.performTransaction_gives (gives o) ((h.windows o _ stored).1.1.1.1 root shown) (ok performed)
  · rename_i w _ id _ reply
    have own : Runtime.State.Every (P o) (Q o) w := by
      simp only [assistReply] at reply
      split at reply <;> try contradiction
      split at reply <;> try contradiction
      rename_i v stored
      split at reply <;> try contradiction
      simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at reply
      obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := reply
      exact h.windows _ _ stored
    exact ⟨insert_every h.windows ⟨own.1,own.2⟩,h.todo,h.waiting,h.declared,h.global,h.subscriptions,h.policies⟩

/-- An accepted input brings its own messages, those of the timers, or one of a view. -/
theorem accept_every [Unicode.LineEndsAlone] (gives : ∀ o h, P o h → h.Gives (Q o)) {m t : Machine σ μ ε ρ lim} {input : Input μ ρ}
    {errors : List Error} (ok : accept m input = .ok (t,errors)) (inputs : input.Gives Q) (h : m.Every P Q) :
    t.Every P Q := by
  have rows (e : HostInput μ ρ) (easy : ∀ o, e.Gives (Q o)) (xs : List (Host.Pending μ)) (first : Owner)
      (given : ∀ x ∈ xs, Q first x.message) :
      ∀ x ∈ (if xs.isEmpty then m.state.roster.owners.map fun o => (o,e) else
        (m.state.roster.owners.map fun o => (o,e)) ++ [(first,.retry xs)]), x.2.Gives (Q x.1) := by
    have base : ∀ x ∈ m.state.roster.owners.map fun o => (o,e), x.2.Gives (Q x.1) := by
      intro x mem
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp mem
      exact easy o
    intro x mem
    split at mem
    · exact base x mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact base x mem
      · cases List.mem_singleton.mp mem; exact given
  simp only [accept,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i first _
    cases input with
    | assist o a => cases ok; exact assist_every gives h o a
    | native o e =>
      dsimp only at ok
      split at ok <;> try contradiction
      rename_i aimed
      cases ok
      have := target_every h (by trivial) aimed
      exact ⟨this.windows,this.todo,this.waiting,this.declared,this.global,this.subscriptions,this.policies⟩
    | clock now =>
      cases ok
      have out (o : Owner) := Host.clock_says (h.policies o) (fun x mem => h.subscriptions x mem o) (gives o)
        (h.global o) now m.drive
      refine ⟨h.windows,rows (.clock now) (fun _ => trivial) _ first fun x mem => ?_,h.waiting,h.declared,
        fun o => ⟨(out o).1.1,by simp,(out o).1.2.2⟩,h.subscriptions,h.policies⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact (out first).1.2.1 x (Array.mem_toList_iff.mp mem)
      · exact (out first).2 x mem
    | appearance a =>
      cases ok
      refine ⟨h.windows,rows (.appearance a) (fun _ => trivial) _ first fun x mem => ?_,h.waiting,h.declared,h.global,
        h.subscriptions,h.policies⟩
      obtain ⟨msg,here,rfl⟩ := List.mem_map.mp mem
      exact (Route.news_gives fun x mem => h.subscriptions x mem first).2.1 a msg here
    | pump =>
      cases ok
      refine ⟨h.windows,fun x mem => ?_,h.waiting,h.declared,h.global,h.subscriptions,h.policies⟩
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp mem
      trivial
    | _ =>
      dsimp only at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact ⟨h.windows,h.todo,h.waiting,h.declared,h.global,h.subscriptions,h.policies⟩)
        | (cases ok
           rename_i t aimed
           have := target_every h (by first | trivial | exact List.forall_mem_singleton.mpr inputs | exact inputs) aimed
           exact ⟨this.windows,this.todo,this.waiting,this.declared,this.global,this.subscriptions,this.policies⟩)
  · contradiction

/-- A file drop brings the message of the view under it. -/
theorem Machine.fileDrop_every (gives : ∀ o h, P o h → h.Gives (Q o)) {m t : Machine σ μ ε ρ lim} {o : Owner}
    {d : FileDrop.Drop lim} (ok : m.fileDrop o d = some t) (h : m.Every P Q) : t.Every P Q := by
  simp only [fileDrop,fileTargets,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨f,⟨_,_,w,there,_,_,targets⟩,msg,said,eq⟩ := ok
  cases eq
  refine ⟨h.windows,fun x mem => ?_,h.waiting,h.declared,h.global,h.subscriptions,h.policies⟩
  cases List.mem_singleton.mp mem
  exact List.forall_mem_singleton.mpr (Route.deliver_says (gives o) (h.windows o w there).1.1.1 targets d said)

end

/-! ## Everything that a host keeps for its windows (Plan.md §4.1 S-7, review/PLAN.md §7b)

One invariant for every kind of start, also for the one whose reads of the clipboard need a grant each. -/

private theorem reads_native (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) {i : HostInput μ ρ}
    (quiet : ∀ raw, i ≠ .native raw) : (Runtime.receiveInput p s i).reads = [] := by
  have none (h : (Runtime.receiveInput p s i).clips = []) : (Runtime.receiveInput p s i).reads = [] := by
    unfold Host.Output.reads
    rw [h]; rfl
  refine none ?_
  cases i with
  | native raw => exact (quiet raw rfl).elim
  | clock now => exact Host.clock_clips ..
  | pasted ticket text => exact (Route.pasted_activation _ _ ticket text).2
  | scale value =>
    unfold Runtime.receiveInput Runtime.State.heed
    dsimp only
    repeat' split
    all_goals rfl
  | _ => rfl

/-- What a set of windows keeps between two turns is within the limits. -/
structure Machine.Tidy (m : Machine σ μ ε ρ lim) : Prop where
  /-- What each window keeps for its next frame. -/
  stored : m.state.Stored
  /-- The lists with an entry for each window. -/
  listed : m.Listed
  /-- The text of the command in the transfer slot. -/
  slot : SlotFits lim m.clipboard
  /-- At most one paste of each window waits. -/
  pastes : (m.pastes.map (·.1)).Nodup
  /-- Between two inputs the windows of the waiting pastes are open. -/
  present : m.busy = false → ∀ x ∈ m.pastes, m.state.roster.live x.1 = true
  /-- Only the next turn can be an event of the display. -/
  calm : History.Calm {m with todo := m.todo.tail}
  /-- There is always place for the paste that the next turn asks for. -/
  room : m.pastes.length ≤ lim.children + 1 ∧ (¬ History.Calm m → m.pastes.length ≤ lim.children)

/-- Pastes that belong to different open windows are at most as many as the windows. -/
theorem waiting_few {m : Machine σ μ ε ρ lim} (listed : m.Listed) (apart : (m.pastes.map (·.1)).Nodup)
    (open_ : ∀ x ∈ m.pastes, m.state.roster.live x.1 = true) : m.pastes.length ≤ lim.children := by
  rw [← List.length_map (f := (·.1))]
  have inside : ∀ o ∈ m.pastes.map (·.1), o ∈ m.state.roster.owners := fun o mem => by
    obtain ⟨x,own,rfl⟩ := List.mem_map.mp mem
    exact WindowRoster.State.live_mem (open_ x own)
  exact Nat.le_trans (apart.length_le_of_subset inside)
    (Nat.le_trans (List.length_filterMap_le _ _) listed.roster)

/-- Another machine that keeps no more than this one. -/
theorem Machine.Tidy.other {m t : Machine σ μ ε ρ lim} (h : m.Tidy) (stored : t.state.Stored) (listed : t.Listed)
    (slot : t.clipboard = m.clipboard ∨ t.clipboard = none) (todo : t.todo = m.todo)
    (roster : t.state.roster = m.state.roster) (pastes : t.pastes = m.pastes) : t.Tidy := by
  refine ⟨stored,listed,?_,pastes ▸ h.pastes,fun idle => ?_,?_,?_⟩
  · rcases slot with eq | eq
    · exact eq ▸ h.slot
    · rw [eq]; exact fun _ held => nomatch held
  · rw [pastes,roster]
    exact h.present (by unfold Machine.busy at idle ⊢; rwa [todo] at idle)
  · have calm := h.calm
    unfold History.Calm at calm ⊢
    dsimp only at calm ⊢
    rwa [todo]
  · have room := h.room
    unfold History.Calm at room ⊢
    rwa [todo,pastes]

namespace History

private theorem queue_apart (o : Owner) (tickets : List Nat) {waiting : List (Owner × Nat)}
    (h : (waiting.map (·.1)).Nodup) : ((queuePaste o tickets waiting).map (·.1)).Nodup := by
  unfold queuePaste
  split
  · exact h
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨h.sublist (List.filter_sublist.map _),by simp,?_⟩
    intro a old b new
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp old
    have other := (List.mem_filter.mp mem).2
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at new
    subst new
    simpa using other

/-- The commands, the publication and the pastes of a budget. -/
theorem afterStage_tidy (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (part : Machine σ μ ε ρ lim × Output μ ε) (stored : part.1.state.Stored) (listed : part.1.Listed)
    (slot : SlotFits lim part.1.clipboard) (apart : (part.1.pastes.map (·.1)).Nodup) (calm : Calm part.1)
    (few : part.1.pastes.length ≤ lim.children + 1) : (afterStage profile mode p part).1.Tidy := by
  have pastes := after_pastes profile p mode part apart
  have rest := afterStage_calm profile mode p part calm
  refine ⟨?_,after_listed profile p mode part listed,after_slot profile p mode part slot,pastes.1,pastes.2.1,
    fun x mem => rest x (List.mem_of_mem_tail mem),Nat.le_trans pastes.2.2 few,fun no => (no rest).elim⟩
  rw [(output_history profile mode p part).state]
  unfold beforeOutput
  split
  · exact stored
  · exact publication_stored _ _ _ _ _ (flush_stored _ _ _ stored)

private theorem queue_few (o : Owner) (tickets : List Nat) (waiting : List (Owner × Nat)) :
    (queuePaste o tickets waiting).length ≤ waiting.length + 1 := by
  unfold queuePaste
  split
  · exact Nat.le_succ _
  · rw [List.length_append]
    exact Nat.succ_le_succ (List.length_filter_le _ _)

-- An event of the display comes when no paste of a closed window waits, and nothing else asks for a paste.
private theorem asking_few (p : Program σ μ ε ρ) {m : Machine σ μ ε ρ lim} (h : m.Tidy) :
    (m.asking p).length ≤ lim.children + 1 := by
  unfold Machine.asking
  split
  · rename_i o e w turn
    by_cases native : ∃ raw, e = .native raw
    · obtain ⟨raw,rfl⟩ := native
      refine Nat.le_trans (queue_few ..) (Nat.succ_le_succ (h.room.2 fun calm => ?_))
      obtain ⟨⟨_,_⟩,head,eq⟩ := Option.bind_eq_some_iff.mp turn
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp eq
      cases eq
      exact calm _ (List.mem_of_mem_head? head) raw rfl
    · rw [reads_native p _ fun raw eq => native ⟨raw,eq⟩]
      exact h.room.1
  · exact h.room.1

/-- One budget of any host without grants. -/
theorem budget_tidy (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (h : m.Tidy) :
    (afterStage profile mode p (match (generalizing := false) profile with
      | none => serve mode p m
      | some cfg => Restricted.stage cfg mode p m)).1.Tidy := by
  refine afterStage_tidy profile mode p _ ?_ (stage_listed profile mode p m h.listed)
    (stage_slotted profile p mode m ▸ h.slot) (stage_asking profile p mode m ▸ asking_apart p m h.pastes) ?_
    (stage_asking profile p mode m ▸ asking_few p h)
  · cases profile with
    | none => exact (stage_stored mode p m h.stored).1
    | some cfg => exact (stage_stored mode p m h.stored).2 cfg
  · cases profile with
    | none => exact serve_calm mode p m h.calm
    | some cfg => exact stage_calm cfg mode p m h.calm

/-- A launch, before its first budget. -/
theorem seed_tidy {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {m : Machine σ μ ε ρ lim} (ok : seed p cfg serialize = .ok m) : m.Tidy := by
  have none_ : m.pastes = [] ∧ m.clipboard = none ∧ m.todo = [] := by
    have ok := ok
    simp only [seed,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)
  refine ⟨seed_stored ok,seed_listed ok,?_,by rw [none_.1]; exact List.nodup_nil,?_,?_,by rw [none_.1]; simp⟩
  · rw [none_.2.1]; exact fun _ held => nomatch held
  · rw [none_.1]; exact fun _ _ mem => nomatch mem
  · unfold Calm; dsimp only; rw [none_.2.2]; exact fun _ mem => nomatch mem

end History

/-- One more turn, when none waits. It is no event of the display. -/
theorem Machine.Tidy.queued {m : Machine σ μ ε ρ lim} (h : m.Tidy) (o : Owner) {e : HostInput μ ρ}
    (quiet : ∀ raw, e ≠ .native raw) : ({m with todo := [(o,e)]} : Machine σ μ ε ρ lim).Tidy :=
  ⟨h.stored,⟨h.listed.declared,h.listed.roster,h.listed.windows,by simp,h.listed.added,h.listed.reopen,
    h.listed.pointed⟩,h.slot,h.pastes,(fun idle => nomatch idle),(fun _ mem => nomatch mem),h.room.1,
    (fun no => (no fun x mem => by cases List.mem_singleton.mp mem; exact quiet).elim)⟩

/-- The end of a transfer. -/
theorem Machine.Tidy.freed {m : Machine σ μ ε ρ lim} (h : m.Tidy) :
    ({m with clipboard := none} : Machine σ μ ε ρ lim).Tidy :=
  h.other h.stored ⟨h.listed.declared,h.listed.roster,h.listed.windows,h.listed.todo,h.listed.added,
    h.listed.reopen,h.listed.pointed⟩ (.inr rfl) rfl rfl rfl

private theorem Machine.Tidy.target_tidy {m t : Machine σ μ ε ρ lim} (h : m.Tidy) {o : Owner} {e : HostInput μ ρ}
    (ok : target m o e = .ok t) (quiet : ∀ raw, e ≠ .native raw) : t.Tidy := by
  unfold target at ok
  split at ok <;> cases ok
  exact h.queued _ quiet

/-- The result of a transfer. -/
theorem Machine.Tidy.answered {m t : Machine σ μ ε ρ lim} (h : m.Tidy)
    {o : Owner} {msg : Option μ} (ok : m.completeClipboard o msg = .ok t) : t.Tidy := by
  simp only [Machine.completeClipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · split at ok
    · exact h.freed.target_tidy ok (fun _ no => nomatch no)
    · cases ok; exact h.freed
  · cases ok; exact h.freed

/-- The text for a field that asked for a paste. -/
theorem Machine.Tidy.pasted {m t : Machine σ μ ε ρ lim} (h : m.Tidy)
    {o : Owner} {text : Option String} (ok : m.completePaste o text = .ok t) : t.Tidy := by
  simp only [Machine.completePaste,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i first
  have free := h.answered first
  split at ok
  · split at ok
    · exact free.target_tidy ok (fun _ no => nomatch no)
    · cases ok; exact free
  · cases ok; exact free

namespace Restricted.Scoped
open Clipboard.Permissions

/-! ## Staging reads in serialized windows

The earlier class-only session is the compatibility path. Here commands
and the ordinary paste queue have neither read class. One private read
reservation can wait for older commands, including serialized writes.
Only the host can promote the reservation to the machine slot.
-/

/-- A policy for ordinary command issue, never for checking the host's
own scoped grants. Filtering also removes duplicate read declarations. -/
def commands (cfg : Profile) : Profile :=
  let policy : Capability.Policy := ⟨cfg.policy.grants.filter fun cap =>
    cap != .clipboardRead && cap != .fieldPaste⟩
  ⟨policy,List.mem_filter.mpr ⟨cfg.display,rfl⟩,List.mem_filter.mpr ⟨cfg.scheduling,rfl⟩,
    List.mem_filter.mpr ⟨cfg.shutdown,rfl⟩⟩

/-- No application command can borrow either read class from the host. -/
theorem commands_granted (cfg : Profile) (cap : Capability) :
    cap ∈ (commands cfg).policy.grants ↔
      cap ∈ cfg.policy.grants ∧ cap ≠ .clipboardRead ∧ cap ≠ .fieldPaste := by
  simp [commands]

/-- The host chooses a fixed endpoint and optional application callback.
A missing registration or an omitted mode never enables app reads. -/
structure Config (μ : Type) where
  reads : Reads := .deny
  endpoint : Nat := 0
  recipient : Option (Recipient μ) := none

/-- What a profile allows without a decision of the host about its program: paste into a text
field, if the class is granted. A read by the application needs a registered recipient. -/
def Config.standard (profile : Profile) : Config μ :=
  {reads := if Capability.fieldPaste ∈ profile.policy.grants then .fields else .deny}

/-- How a restricted launch decides about the clipboard. -/
inductive Access (μ : Type) where
  /-- Every transfer needs its own grant: one owner, one gesture, one deadline. -/
  | scoped (config : Config μ)
  /-- For programs that read with `Cmd.clipboardRead`. The profile alone decides, for a whole
  class of requests at once, and an application read needs no gesture. -/
  | classOnly

/-- The serialized runtime and its private read authority. There is no
public constructor taking a machine, pending ticket or activation. -/
structure Session (profile : Profile) (σ μ ε ρ : Type) (lim : Limits) where
  private mk ::
  machine : Machine σ μ ε ρ lim
  private config : Config μ
  private authority : Clipboard.Permissions.State μ lim
  private writes : Clipboard.Permissions.State μ lim

variable {cfg : Profile}

/-- Current read identity for the adapter. The reservation may still be
behind an earlier command and is not itself permission to perform I/O. -/
def Session.reserved (s : Session cfg σ μ ε ρ lim) : Option Candidate := s.authority.readCandidate

/-- The address and class ceiling come from the actual machine and fixed
host profile. The owner includes the window lifetime. -/
def Session.context (s : Session cfg σ μ ε ρ lim) (o : Owner) (now : Instant) : Context :=
  Context.restricted cfg s.config.reads s.machine.state.roster
    ⟨o,.clipboard,s.config.endpoint⟩ now

/-- Launch with ordinary serialization and both unscoped read classes
removed, even when the caller opts in to the host's read gestures. -/
def start (cfg : Profile) (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim)
    (config : Config μ := {}) (mode : Runtime.Mode μ := .ordinary) :
    Result (Session cfg σ μ ε ρ lim × Output μ ε) := do
  let (session,first) ← Restricted.start (commands cfg) p rc mode true
  return (⟨session.machine,config,.initial config.recipient,.initial none⟩,first)

private def withoutReads (incoming : Host.Output μ lim) : Host.Output μ lim :=
  {incoming with clips := incoming.clips.filter fun
    | .read _ => false
    | .write .. => true}

/-- A competing or denied field read cannot steal the previous ticket.
Other validated input, including passive handlers, remains in the budget. -/
private def suppress (rt : Runtime.State σ μ lim) (incoming : Host.Output μ lim) :
    Host.Output μ lim :=
  {withoutReads incoming with state.route.pasting := rt.dispatchHost.route.pasting}

private def route (s : Session cfg σ μ ε ρ lim) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (o : Owner) (w : WindowState μ lim) (raw : RawEvent) :
    Session cfg σ μ ε ρ lim × Output μ ε :=
  let rt := m.single w
  let (incoming,reservation) :=
    s.authority.receiveNative (s.context o rt.host.clock.now) p rt raw
  let denied := reservation.isNone && !incoming.reads.isEmpty
  let competing := reservation.isNone && s.reserved.isSome && rt.dispatchHost.route.liveField.isNone &&
    s.config.reads == .application && incoming.events.any (pastePress · false)
  let input := if denied then suppress rt incoming else withoutReads incoming
  let (machine,out) := drainInput mode p m o (.native raw) w input
  let out := if denied then refuse out o .fieldPaste
    else if competing then refuse out o .clipboardRead else out
  ({s with machine,authority := s.authority.after reservation},out)

/-- Serve just the admitted input head. Preserve restricted cut handling
and use the installed route for all other native input. -/
def stageInput (s : Session cfg σ μ ε ρ lim) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    Session cfg σ μ ε ρ lim × Output μ ε :=
  let ordinary := fun _ : Unit =>
    let (machine,out) := Restricted.stage (commands cfg) mode p s.machine
    ({s with machine},out)
  match s.machine.todo with
  | (o,.native raw) :: tail =>
    match s.machine.state.windows[o]? with
    | none => ordinary ()
    | some w =>
      if (deniedCut? (ρ := ρ) (commands cfg) (s.machine.single w) (.native raw)).isSome then
        ordinary ()
      else route s p mode {s.machine with todo := tail} o w raw
  | _ => ordinary ()


private def installed (m : Machine σ μ ε ρ lim) : Bool :=
  match m.clipboard with
  | some (_,{request := .clipboardRead _,..}) | some (_,{request := .fieldPaste _,..}) => true
  | _ => false

private def forget (m : Machine σ μ ε ρ lim) (c : Candidate) : Machine σ μ ε ρ lim :=
  match c.operation,m.state.windows[c.target.window]? with
  | .field q,some w =>
    if w.host.route.pasting == some q then
      let next := {w with host.route := w.host.route.answered}
      {m with state.windows := m.state.windows.insert c.target.window next}
    else m
  | _,_ => m

private def cancel (s : Session cfg σ μ ε ρ lim) (c : Candidate) (out : Output μ ε) :
    Session cfg σ μ ε ρ lim × Output μ ε :=
  let cap := match c.operation with
    | .field _ => Capability.fieldPaste
    | _ => Capability.clipboardRead
  ({s with machine := forget s.machine c,authority := s.authority.refuse c.serial},
    refuse out c.target.window cap)

/-- The publication and command barrier. A pending grant can never jump
over an in-flight write or the exact unissued command suffix. -/
def Session.blocked (s : Session cfg σ μ ε ρ lim) : Bool :=
  s.machine.busy || !s.machine.waiting.isEmpty || s.machine.clipboard.isSome

private def available (s : Session cfg σ μ ε ρ lim) (c : Candidate) :
    Option (Commands.Receipt μ ε) := do
  let o := c.target.window
  let w ← s.machine.state.windows[o]?
  guard (!s.machine.state.stopping && !w.closing && !w.closed)
  let ctx := s.context o s.machine.state.global.clock.now
  s.authority.readSlot ctx (s.machine.single w)

/-- Recheck the pending read after publication, on every stalled budget
and before placing it in the actual serialized slot. Expiry, focus loss
or owner turnover cancels the precise ticket. An installed read awaits
the transport's own terminal event or cancellation. -/
def promote (s : Session cfg σ μ ε ρ lim) (out : Output μ ε) :
    Session cfg σ μ ε ρ lim × Output μ ε :=
  if installed s.machine then (s,out) else
  match s.reserved with
  | none => (s,out)
  | some c =>
    match available s c with
    | none => cancel s c out
    | some r =>
      if s.blocked then (s,out)
      else ({s with machine.clipboard := some (c.target.window,r)},out)

/-- Continue the same restricted command and publication budget. No
checked read is made visible in the application's ordinary output. -/
def resume (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim)
    (mode : Runtime.Mode μ := .ordinary) : Session cfg σ μ ε ρ lim × Output μ ε :=
  let (staged,portion) := stageInput s p mode
  let policy := (commands cfg).policy
  let (m,out) := advanceWith (checkedFlush policy) p mode (staged.machine,portion)
  let (machine,out) := checkedAsk policy m out
  promote {staged with machine} (release (commands cfg) out)

/-- Admit one scoped input. A wire reply is never an external pasted
input. The host must finish against the occupied transfer by ID. -/
def step (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (input : Input μ ρ)
    (mode : Runtime.Mode μ := .ordinary) : Result (Session cfg σ μ ε ρ lim × Output μ ε) := do
  if pasteDenied (commands cfg) input then throw (reason .fieldPaste)
  if s.machine.busy then throw (.invalidArgument "resume the pending window input first")
  let (m,errors) ← accept s.machine input
  let (next,out) := resume p {s with machine := m} mode
  return (next,{out with errors := errors.toArray ++ out.errors})

/-- The sole direct paste entry is closed even to a profile that grants
the host's field gesture. -/
theorem direct_denied (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (o : Owner)
    (ticket : Nat) (text : String) (mode : Runtime.Mode μ) :
    step p s (.pasted o ticket text) mode = .error (reason .fieldPaste) := by
  simp [step,pasteDenied,commands_granted,throw,throwThe,MonadExceptOf.throw,bind,Except.bind]

/-- A failed current check can retire a waiting ticket, but it may not
take away any command, transfer or pending input. -/
private theorem forget_same (m : Machine σ μ ε ρ lim) (c : Candidate) :
    (forget m c).waiting = m.waiting ∧ (forget m c).clipboard = m.clipboard ∧
    (forget m c).todo = m.todo := by
  unfold forget
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl⟩

/-- Backpressure cannot reorder or replace any earlier command. -/
theorem promote_blocked {s : Session cfg σ μ ε ρ lim} (blocked : s.blocked = true)
    (out : Output μ ε) :
    let m := (promote s out).1.machine
    m.waiting = s.machine.waiting ∧ m.clipboard = s.machine.clipboard ∧ m.todo = s.machine.todo := by
  unfold promote
  simp only [blocked,↓reduceIte]
  repeat' split
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | exact forget_same _ _


/-- The private authority follows the initialized grant protocol. -/
def Session.History (s : Session cfg σ μ ε ρ lim) : Prop :=
  ∃ log, Clipboard.Permissions.Run μ lim s.authority log

variable {s next : Session cfg σ μ ε ρ lim} {out : Output μ ε}

/-- Every scoped start begins without read authority, with serialization
enabled and the entire original restricted startup on the narrower policy. -/
theorem start_history {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim} {config : Config μ}
    {mode : Runtime.Mode μ} (ok : start cfg p rc config mode = .ok (s,out)) :
    s.History ∧ s.reserved = none ∧ ∃ session,
      Restricted.start (commands cfg) p rc mode true = .ok (session,out) ∧
      s.machine = session.machine := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨⟨[],.initial _⟩,rfl,_,by assumption,rfl⟩

private theorem route_history (h : s.History) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (o : Owner) (w : WindowState μ lim) (raw : RawEvent) :
    (route s p mode m o w raw).1.History := by
  obtain ⟨log,run⟩ := h
  exact ⟨log,run.receiveNative (s.context o (m.single w).host.clock.now) p (m.single w) raw⟩

/-- Each consumed input keeps the initialized authority trace. -/
theorem stage_history (h : s.History) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    (stageInput s p mode).1.History := by
  unfold stageInput
  repeat' split
  all_goals first | exact h | exact route_history h _ _ _ _ _ _

private theorem promote_history (h : s.History) (out : Output μ ε) :
    (promote s out).1.History := by
  unfold promote
  repeat' split
  all_goals first | exact h | skip
  rename_i c found _ no
  obtain ⟨log,run⟩ := h
  exact ⟨log,run.refuse c.serial⟩

/-- Continuations preserve the checked read history through publication
and both command flushes. -/
theorem resume_history (h : s.History) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    (resume p s mode).1.History := by
  unfold resume
  dsimp only
  apply promote_history
  exact stage_history h p mode

/-- No admitted external input can inject a grant. -/
theorem step_history {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {input : Input μ ρ}
    (h : s.History) (ok : step p s input mode = .ok (next,out)) : next.History := by
  simp only [step,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i m got
  cases ok
  exact resume_history (s := {s with machine := m.1}) h p mode


/-- When the barrier actually fills an empty machine slot, identify the
exact unconsumed grant and its live recipient. A command callback can
never be substituted for the registered application recipient. -/
theorem promoted {o : Owner} {r : Commands.Receipt μ ε} (h : s.History)
    (free : s.machine.clipboard = none) (placed : (promote s out).1.machine.clipboard = some (o,r)) :
    s.blocked = false ∧ ∃ c w, s.reserved = some c ∧ c.target.window = o ∧
      s.machine.state.windows[o]? = some w ∧
      s.authority.position c.serial = some 0 ∧
      s.authority.check ((s.context o s.machine.state.global.clock.now).live (s.machine.single w))
        (s.machine.single w).dispatchHost.route c = true ∧
      ((∃ q : Route.Pasting, c.operation = .field q ∧ r = .paste q.ticket) ∨
       ∃ recipient, s.authority.registered recipient ∧ c.target = recipient.target ∧
         c.operation = .application recipient.id ∧
         r = ⟨.announce "",.clipboardRead recipient.receive⟩) := by
  simp only [promote,installed,free] at placed
  split at placed
  · contradiction
  split at placed
  · simp [free] at placed
  rename_i c held
  split at placed
  · simp [cancel,(forget_same ..).2.1,free] at placed
  rename_i receipt ready
  split at placed
  · simp [free] at placed
  rename_i clear
  cases placed
  obtain ⟨log,run⟩ := h
  simp only [available,bind,Option.bind_eq_some_iff] at ready
  obtain ⟨w,found,_,_,slot⟩ := ready
  obtain ⟨actual,candidate,pos,check,kind⟩ := run.readSlot slot
  have reserved : s.reserved = some actual := candidate
  cases Option.some.inj (held.symm.trans reserved)
  exact ⟨by simpa using clear,c,w,held,rfl,found,pos,check,kind⟩

/-- Before installation every barrier rechecks the current reservation,
even while older commands prevent handoff. If no checked receipt remains,
there is no deferred authority left. The refusal is fixed and payload-free. -/
theorem promote_retired {c : Candidate} (held : s.reserved = some c)
    (pending : installed s.machine = false) (unavailable : available s c = none)
    (out : Output μ ε) :
    let result := promote s out
    result.1.reserved = none ∧ result.1.machine.clipboard = s.machine.clipboard ∧
    result.1.machine.waiting = s.machine.waiting ∧
    result.2 = refuse out c.target.window (match c.operation with
      | .field _ => .fieldPaste
      | _ => .clipboardRead) := by
  simp only [promote,pending,Bool.false_eq_true,↓reduceIte,held,unavailable]
  exact ⟨Clipboard.Permissions.State.retireRead held,(forget_same ..).2.1,(forget_same ..).1,rfl⟩


/-! ## Transfer selection and handoff -/

/-- The two serial spaces are disjoint. A write in the machine slot and
a pending read may each be the first reservation in their own history. -/
inductive TransferId where
  | read (serial : Nat)
  | write (serial : Nat)
  deriving DecidableEq

/-- Identity used by the adapter for refusals and terminal replies. -/
def identity (c : Candidate) : TransferId :=
  match c.operation with
  | .write .. => .write c.serial
  | _ => .read c.serial

/-- Match the execution decision, the command or synthetic placeholder,
and the exact token and bytes for a write. The application callback is
never taken from this receipt. Completion uses only the registered one. -/
def matchesSlot (c : Candidate) (r : Commands.Receipt μ ε) : Bool :=
  match c.operation,r.command,r.request with
  | .field q,.announce "",.fieldPaste ticket => q.ticket == ticket
  | .application _,.announce "",.clipboardRead _ => true
  | .write token bytes,.clipboardWrite original text,.privileged accepted (.clipboardWrite sent) =>
    Decidable.decide (token = original ∧ token = accepted ∧ sent = text ∧ bytes = Utf8.encode text)
  | _,_,_ => false

private def Session.bank (s : Session cfg σ μ ε ρ lim) (c : Candidate) :
    Clipboard.Permissions.State μ lim :=
  match identity c with
  | .write _ => s.writes
  | .read _ => s.authority

private def Session.replaceBank (s : Session cfg σ μ ε ρ lim) (c : Candidate)
    (bank : Clipboard.Permissions.State μ lim) : Session cfg σ μ ε ρ lim :=
  match identity c with
  | .write _ => {s with writes := bank}
  | .read _ => {s with authority := bank}

/-- Only the installed request has a transport identity. A deferred
reservation is deliberately invisible to this query. -/
def Session.current (s : Session cfg σ μ ε ρ lim) : Option Candidate := do
  let _ ← s.machine.clipboard
  if installed s.machine then s.authority.proposal else s.writes.proposal

/-- Remove one grant and its occupied slot without consuming any command.
Clear a field ticket only if it still matches the reservation. -/
private def Session.drop (s : Session cfg σ μ ε ρ lim) (c : Candidate) :
    Session cfg σ μ ε ρ lim :=
  let t := s.replaceBank c ((s.bank c).refuse c.serial)
  {t with machine := {forget s.machine c with clipboard := none}}

/-- An old refusal cannot cancel a newer transfer or an unrelated read
waiting behind this one. The caller resumes command issue separately. -/
def Session.retire (s : Session cfg σ μ ε ρ lim) (id : TransferId) :
    Session cfg σ μ ε ρ lim :=
  match s.current with
  | none => s
  | some c => if identity c = id then s.drop c else s

private def Session.atTime (s : Session cfg σ μ ε ρ lim) (o : Owner) (now : Instant) : Context :=
  s.context o (max now s.machine.state.global.clock.now)

private def Session.window (s : Session cfg σ μ ε ρ lim) (o : Owner) :
    Option (WindowState μ lim) :=
  s.machine.state.windows[o]?.filter fun w =>
    !s.machine.state.stopping && !w.closing && !w.closed

/-- Selecting a slot never submits it. An invalid fresh write is retired
without installing authority or including its bytes in a refusal. -/
inductive Selection where
  | idle
  | refused
  | selected (candidate : Candidate)

/-- Bind the first occupied write only when the transport reaches it.
Retries reuse the same authority. A read already has one from its gesture.
Any selected proposal must still pass handoff at the transport boundary. -/
def Session.prepare (s : Session cfg σ μ ε ρ lim) (now : Instant) :
    Session cfg σ μ ε ρ lim × Selection := Id.run do
  if s.machine.busy then return (s,.idle)
  let some (o,r) := s.machine.clipboard | return (s,.idle)
  if let some c := s.current then return (s,.selected c)
  let invalid := ({s with machine.clipboard := none},Selection.refused)
  let some w := s.window o | return invalid
  let rt := s.machine.single w
  let ctx := (s.atTime o now).live rt
  let some (writes,c) := s.writes.copy ctx rt.dispatchHost.route.activation r.request
    | return invalid
  if !matchesSlot c r then return invalid
  return ({s with writes},.selected c)

/-- Recheck the live window and actual serialized receipt, including
both halves of a write and the full generation of the owner. -/
private def Session.matched (s : Session cfg σ μ ε ρ lim) (c : Candidate) :
    Option (WindowState μ lim) := do
  let (o,r) ← s.machine.clipboard
  guard (o == c.target.window && matchesSlot c r)
  s.window o

/-- Only a successful first submission can release a payload. The
transport must identify the same proposal on every retry. An expired
grant or lost owner clears the occupied slot even during backpressure. -/
def Session.handoff (s : Session cfg σ μ ε ρ lim) (now : Instant) (c : Candidate)
    (attempt : Attempt) : Session cfg σ μ ε ρ lim × Action :=
  if s.machine.busy || Decidable.decide (s.current ≠ some c) then (s,.ignored)
  else match s.matched c with
  | none => (s.drop c,.retired)
  | some w =>
    let (bank,action) := (s.bank c).handoffInput (s.atTime c.target.window now)
      (s.machine.single w) c attempt
    match action with
    | .retired => (s.drop c,.retired)
    | _ => (s.replaceBank c bank,action)


variable {c sent : Candidate} {now : Instant} {attempt : Attempt} {action : Action}

/-- A changed token, text or payload cannot pass the actual slot comparison. -/
theorem matches_write {r : Commands.Receipt μ ε} {token : UserActivation} {bytes : ByteArray}
    (op : c.operation = .write token bytes) (ok : matchesSlot c r = true) :
    ∃ text, r = ⟨.clipboardWrite token text,.privileged token (.clipboardWrite text)⟩ ∧
      bytes = Utf8.encode text := by
  obtain ⟨cmd,req⟩ := r
  simp only [matchesSlot,op] at ok
  split at ok <;> try contradiction
  simp only [decide_eq_true_eq] at ok
  rename_i heq
  cases heq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨_,rfl,rfl⟩

/-- Only the exact installed identity is retired. Missing or stale
terminal events have no effect on either authority or any queued input. -/
theorem Session.retire_stale {id : TransferId} (stale : s.current.map identity ≠ some id) :
    s.retire id = s := by
  unfold Session.retire
  split
  · rfl
  · rename_i found
    simp [found] at stale
    simp [stale]

/-- Retirement removes the actual slot and its matching field ticket
without affecting the exact pending command suffix or input queue. -/
theorem Session.retired (held : s.current = some c) :
    let t := s.retire (identity c)
    t.current = none ∧ t.machine.clipboard = none ∧
    t.machine.waiting = s.machine.waiting ∧ t.machine.todo = s.machine.todo := by
  simp only [Session.retire,held,↓reduceIte,Session.drop]
  exact ⟨rfl,trivial,(forget_same ..).1,(forget_same ..).2.2⟩

/-- A stale or substituted proposal leaves the entire transfer untouched. -/
theorem Session.handoff_other (other : s.current ≠ some c) (now : Instant) (attempt : Attempt) :
    s.handoff now c attempt = (s,.ignored) := by
  simp [Session.handoff,other]

private theorem Session.matched_slot {w : WindowState μ lim} (ok : s.matched c = some w) :
    (∃ r, s.machine.clipboard = some (c.target.window,r) ∧ matchesSlot c r = true) ∧
    s.machine.state.windows[c.target.window]? = some w ∧
    s.machine.state.stopping = false ∧ w.closing = false ∧ w.closed = false := by
  simp only [Session.matched,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨o,r⟩,slot,_,test,window⟩ := ok
  simp [guard] at test
  obtain ⟨rfl,check⟩ := test
  simp [Session.window,Option.filter_eq_some_iff] at window
  exact ⟨⟨r,slot,check⟩,window.1,window.2.1.1,window.2.1.2,window.2.2⟩

private theorem Session.accepted (ok : s.handoff now c attempt = (next,action))
    (used : action ≠ .ignored) (live : action ≠ .retired) :
    s.machine.busy = false ∧ s.current = some c ∧
    ∃ w bank, s.matched c = some w ∧
      (s.bank c).handoffInput (s.atTime c.target.window now) (s.machine.single w) c attempt =
        (bank,action) ∧ next = s.replaceBank c bank := by
  unfold Session.handoff at ok
  split at ok
  · cases ok; contradiction
  rename_i ready
  simp at ready
  split at ok
  · cases ok; contradiction
  rename_i w matched
  generalize result : Clipboard.Permissions.State.handoffInput .. = pair at ok
  obtain ⟨bank,act⟩ := pair
  cases act <;> cases ok <;> try contradiction
  all_goals exact ⟨ready.1,ready.2,w,bank,matched,result,rfl⟩



/-- Exact production conditions at a handoff, including the full owner
generation, receipt, fixed class ceiling and checked active grant. -/
def Session.Authorized (s : Session cfg σ μ ε ρ lim) (now : Instant) (c : Candidate) : Prop :=
  s.machine.busy = false ∧ s.current = some c ∧
  (∃ r, s.machine.clipboard = some (c.target.window,r) ∧ matchesSlot c r = true) ∧
  ∃ w, s.machine.state.windows[c.target.window]? = some w ∧
    s.machine.state.stopping = false ∧ w.closing = false ∧ w.closed = false ∧
    let rt := s.machine.single w
    let ctx := (s.atTime c.target.window now).live rt
    (s.bank c).check ctx rt.dispatchHost.route c = true ∧
    ctx.target = c.target ∧ ctx.roster.live c.target.window = true ∧
    ctx.permits c.operation = true ∧ ctx.current rt.dispatchHost.route c.operation = true

private theorem Session.authorized {w : WindowState μ lim}
    (idle : s.machine.busy = false) (held : s.current = some c) (slot : s.matched c = some w)
    (live : (s.bank c).check ((s.atTime c.target.window now).live (s.machine.single w))
      (s.machine.single w).dispatchHost.route c = true) : s.Authorized now c := by
  obtain ⟨receipt,found,going,open_,active⟩ := matched_slot slot
  exact ⟨idle,held,receipt,w,found,going,open_,active,live,Clipboard.Permissions.State.check_live live⟩

private theorem Session.replace_eq (s : Session cfg σ μ ε ρ lim) (c : Candidate)
    (bank : Clipboard.Permissions.State μ lim) :
    (s.replaceBank c bank).bank c = bank ∧ (s.replaceBank c bank).machine = s.machine := by
  unfold replaceBank Session.bank
  split <;> exact ⟨rfl,rfl⟩

/-- Transfer cursor for the named grant. Zero is reserved and positive
positions belong to an already submitted transfer. -/
def Session.position (s : Session cfg σ μ ε ρ lim) (c : Candidate) : Option Nat :=
  (s.bank c).position c.serial

/-- A stall rechecks the current transfer and preserves the complete
session, including its original authorization deadline. -/
theorem Session.stalled (ok : s.handoff now c attempt = (next,.stalled)) :
    s.Authorized now c ∧ next = s ∧ attempt = .start false ∧ s.position c = some 0 := by
  obtain ⟨idle,held,w,bank,slot,step,rfl⟩ := accepted ok (by simp) (by simp)
  obtain ⟨rfl,attempt,live,pos⟩ := Clipboard.Permissions.State.stalled step
  refine ⟨authorized idle held slot live,?_,attempt,pos⟩
  unfold replaceBank Session.bank
  split <;> rfl

/-- Only the first submission changes a reservation into position one.
The occupied receipt and the pending command order stay fixed. -/
theorem Session.submitted (ok : s.handoff now c attempt = (next,.submit sent)) :
    sent = c ∧ attempt = .start true ∧ s.Authorized now c ∧ next.machine = s.machine ∧
    s.position c = some 0 ∧ next.position c = some 1 := by
  obtain ⟨idle,held,w,bank,slot,step,rfl⟩ := accepted ok (by simp) (by simp)
  obtain ⟨eq,ready,live,before,after,_⟩ := Clipboard.Permissions.State.submitted step
  refine ⟨eq,ready,authorized idle held slot live,(replace_eq ..).2,before,?_⟩
  rw [position,(replace_eq ..).1]
  exact after

/-- Continuation rechecks the original request and accepts only the
next positive cursor. It cannot emit a second first submission. -/
theorem Session.continued {serial index : Nat}
    (ok : s.handoff now c attempt = (next,.continue serial index)) :
    serial = c.serial ∧ attempt = .resume index ∧ 0 < index ∧ s.Authorized now c ∧
    next.machine = s.machine ∧ s.position c = some index ∧ next.position c = some (index+1) := by
  obtain ⟨idle,held,w,bank,slot,step,rfl⟩ := accepted ok (by simp) (by simp)
  obtain ⟨rfl,req,positive,live,before,after,_⟩ := Clipboard.Permissions.State.continued step
  refine ⟨rfl,req,positive,authorized idle held slot live,(replace_eq ..).2,before,?_⟩
  rw [position,(replace_eq ..).1]
  exact after


/-- A submitted write agrees byte-for-byte with both the original
window command and its execution-time approval. -/
theorem Session.submitted_write {token : UserActivation} {bytes : ByteArray}
    (ok : s.handoff now c attempt = (next,.submit sent))
    (op : sent.operation = .write token bytes) :
    ∃ text, s.machine.clipboard = some (sent.target.window,
      ⟨.clipboardWrite token text,.privileged token (.clipboardWrite text)⟩) ∧
      bytes = Utf8.encode text := by
  obtain ⟨rfl,_,⟨_,_,⟨r,slot,match_⟩,_⟩,_⟩ := submitted ok
  obtain ⟨text,rfl,eq⟩ := matches_write op match_
  exact ⟨text,slot,eq⟩

/-- Both protocol histories start empty. Logical logs are erased. Only a
successful submission appends to either chronological list. -/
def Session.Traces (s : Session cfg σ μ ε ρ lim) (reads writes : List Candidate) : Prop :=
  Clipboard.Permissions.Run μ lim s.authority reads ∧
  Clipboard.Permissions.Run μ lim s.writes writes

variable {reads writes : List Candidate}

/-- The scoped startup establishes both grant histories. -/
theorem Session.Traces.start {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim} {config : Config μ}
    {mode : Runtime.Mode μ} (ok : Scoped.start cfg p rc config mode = .ok (s,out)) :
    s.Traces [] [] := by
  simp only [Scoped.start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨.initial _,.initial _⟩

private theorem Session.Traces.route (h : s.Traces reads writes)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (o : Owner) (w : WindowState μ lim) (raw : RawEvent) :
    (Scoped.route s p mode m o w raw).1.Traces reads writes :=
  ⟨h.1.receiveNative (s.context o (m.single w).host.clock.now) p (m.single w) raw,h.2⟩

private theorem Session.Traces.stageInput (h : s.Traces reads writes)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    (Scoped.stageInput s p mode).1.Traces reads writes := by
  unfold Scoped.stageInput
  repeat' split
  all_goals first | exact h | exact h.route _ _ _ _ _ _

private theorem Session.Traces.promote (h : s.Traces reads writes) (out : Output μ ε) :
    (Scoped.promote s out).1.Traces reads writes := by
  unfold Scoped.promote
  repeat' split
  all_goals first | exact h | skip
  rename_i c found _ no
  exact ⟨h.1.refuse c.serial,h.2⟩

/-- Continuing a window budget can change pending reservations but
cannot cause a submission. -/
theorem Session.Traces.resume (h : s.Traces reads writes)
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    (Scoped.resume p s mode).1.Traces reads writes := by
  unfold Scoped.resume
  dsimp only
  apply Session.Traces.promote
  exact h.stageInput p mode

/-- Actual window inputs preserve both submission histories. -/
theorem Session.Traces.step {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {input : Input μ ρ}
    (h : s.Traces reads writes) (ok : Scoped.step p s input mode = .ok (next,out)) :
    next.Traces reads writes := by
  simp only [Scoped.step,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i m got
  cases ok
  exact Session.Traces.resume (s := {s with machine := m.1}) h p mode

/-- Preparing the next transfer may reserve the exact occupied write,
without consuming either authority. -/
theorem Session.Traces.prepare (h : s.Traces reads writes) (now : Instant) :
    (s.prepare now).1.Traces reads writes := by
  simp only [Session.prepare,Id.run,pure]
  repeat' split
  all_goals first | exact h | skip
  rename_i o r slot _ _ _ w window _ bank cand made _
  let rt := s.machine.single w
  have run := h.2.copy ((s.atTime o now).live rt) rt.dispatchHost.route.activation r.request
  rw [made] at run
  exact ⟨h.1,run⟩


private theorem Session.Traces.drop (h : s.Traces reads writes) (c : Candidate) :
    (s.drop c).Traces reads writes := by
  unfold Session.drop replaceBank Session.bank
  split
  · exact ⟨h.1,h.2.refuse c.serial⟩
  · exact ⟨h.1.refuse c.serial,h.2⟩

/-- Even late or repeated cancellation preserves prior submissions. -/
theorem Session.Traces.retire (h : s.Traces reads writes) (id : TransferId) :
    (s.retire id).Traces reads writes := by
  unfold Session.retire
  repeat' split
  all_goals first | exact h | exact h.drop _

/-- Update the logical read history from a transport observation. -/
def recordRead (c : Candidate) (action : Action) (reads : List Candidate) : List Candidate :=
  match identity c with
  | .read _ => action.record reads
  | .write _ => reads

/-- Update the independent logical write history. -/
def recordWrite (c : Candidate) (action : Action) (writes : List Candidate) : List Candidate :=
  match identity c with
  | .read _ => writes
  | .write _ => action.record writes

private theorem Session.Traces.replace {bank : Clipboard.Permissions.State μ lim}
    {ctx : Context} {rt : Runtime.State σ μ lim} (h : s.Traces reads writes)
    (ok : (s.bank c).handoffInput ctx rt c attempt = (bank,action)) :
    (s.replaceBank c bank).Traces (recordRead c action reads) (recordWrite c action writes) := by
  unfold replaceBank recordRead recordWrite
  unfold Session.bank at ok
  split
  · rename_i id
    rw [id] at ok ⊢
    exact ⟨h.1,h.2.handoff ok⟩
  · rename_i id
    rw [id] at ok ⊢
    exact ⟨h.1.handoff ok,h.2⟩

/-- All transport attempts preserve both histories. Only an actual
first submission is appended to its corresponding history. -/
theorem Session.Traces.handoff (h : s.Traces reads writes)
    (ok : s.handoff now c attempt = (next,action)) :
    next.Traces (recordRead c action reads) (recordWrite c action writes) := by
  unfold Session.handoff at ok
  split at ok
  · cases ok
    unfold recordRead recordWrite
    split <;> exact h
  split at ok
  · cases ok
    unfold recordRead recordWrite
    split <;> exact h.drop _
  generalize result : Clipboard.Permissions.State.handoffInput .. = pair at ok
  obtain ⟨bank,act⟩ := pair
  cases act <;> cases ok <;> first | exact h.replace result | skip
  unfold recordRead recordWrite
  split <;> exact h.drop _

/-- Across both serial spaces, each transfer ID appears at most once.
The disjoint union need not interleave the two lists to test uniqueness. -/
theorem Session.Traces.once (h : s.Traces reads writes) :
    (reads.map (fun c => TransferId.read c.serial) ++
      writes.map (fun c => TransferId.write c.serial)).Nodup := by
  rw [List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    exact h.1.increasing.imp fun lt eq => Nat.ne_of_lt lt (TransferId.read.inj eq)
  · rw [List.Nodup,List.pairwise_map]
    exact h.2.increasing.imp fun lt eq => Nat.ne_of_lt lt (TransferId.write.inj eq)
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp


/-- A selected proposal is the transfer actually occupying the slot.
It either reuses an existing identity or reserves the exact approved
write. Preparation leaves the machine, including all pending work, intact. -/
theorem Session.prepared (ok : s.prepare now = (next,.selected c)) :
    next.machine = s.machine ∧ next.current = some c ∧
    ((next = s ∧ s.current = some c) ∨
     (s.current = none ∧ ∃ token text,
       c.operation = .write token (Utf8.encode text) ∧
       s.machine.clipboard = some (c.target.window,
         ⟨.clipboardWrite token text,.privileged token (.clipboardWrite text)⟩))) := by
  simp only [Session.prepare,Id.run,pure] at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  rename_i o r slot
  split at ok
  · rename_i existing held
    cases ok
    exact ⟨rfl,held,.inl ⟨rfl,held⟩⟩
  rename_i fresh
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  rename_i bank candidate made
  split at ok <;> try solve | cases ok
  rename_i match_
  cases ok
  obtain ⟨prop,target,token,text,req,kind⟩ := Clipboard.Permissions.State.copy_slot made
  have owner : c.target.window = o := congrArg Target.window target
  simp at match_
  obtain ⟨original,rfl,bytes⟩ := matches_write kind match_
  cases req
  refine ⟨rfl,?_,.inr ⟨?_,token,text,kind,by rw [owner,slot]⟩⟩
  · simp [Session.current,slot,installed,prop]
  · cases h : s.current with
    | none => rfl
    | some value => exact False.elim (fresh value h)

/-- A failed recheck clears only the installed transfer. -/
theorem Session.handoff_retired (ok : s.handoff now c attempt = (next,.retired)) :
    s.current = some c ∧ next = s.retire (identity c) := by
  unfold Session.handoff at ok
  split at ok <;> try solve | cases ok
  rename_i ready
  simp at ready
  refine ⟨ready.2,?_⟩
  rw [Session.retire,ready.2]
  split at ok
  · cases ok; simp
  generalize result : Clipboard.Permissions.State.handoffInput .. = pair at ok
  obtain ⟨bank,act⟩ := pair
  cases act <;> cases ok
  simp



/-- A failed fresh binding releases the slot for the next budget. It
does not disturb a deferred read or skip the next queued command. -/
theorem Session.prepare_refused (ok : s.prepare now = (next,.refused)) :
    next = {s with machine.clipboard := none} ∧ next.reserved = s.reserved ∧
    next.machine.waiting = s.machine.waiting ∧ next.current = none := by
  simp only [Session.prepare,Id.run,pure] at ok
  repeat' split at ok
  all_goals cases ok
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

private theorem Session.replaced_current {bank : Clipboard.Permissions.State μ lim}
    (held : s.current = some c) (same : bank.proposal = some c) :
    (s.replaceBank c bank).current = some c := by
  cases slot : s.machine.clipboard with
  | none => simp [Session.current,slot] at held
  | some pair =>
    unfold replaceBank
    split <;> cases active : installed s.machine <;>
      simp [Session.current,slot,active,same] at held ⊢ <;> assumption

/-- The transport can later finish against the submitted ID, including
when a different read is waiting behind an active write. -/
theorem Session.submitted_current (ok : s.handoff now c attempt = (next,.submit sent)) :
    next.current = some sent := by
  obtain ⟨_,held,w,bank,_,step,rfl⟩ := accepted ok (by simp) (by simp)
  cases (Clipboard.Permissions.State.submitted step).1
  exact replaced_current held (Clipboard.Permissions.State.proposal_after step)

/-- A continuation cannot change the identifier used for terminal events. -/
theorem Session.continued_current {serial index : Nat}
    (ok : s.handoff now c attempt = (next,.continue serial index)) :
    next.current = some c := by
  obtain ⟨_,held,w,bank,_,step,rfl⟩ := accepted ok (by simp) (by simp)
  obtain ⟨_,_,_,_,_,_,preserved⟩ := Clipboard.Permissions.State.continued step
  exact replaced_current held ((bank.proposes c).mpr preserved)


/-! ## Terminal replies

A transport reports the end of a transfer under the ID that it was given at
submission. Only the transfer in the slot can end. The reply rechecks the
grant once more, frees the slot whatever the answer is, and leaves the exact
rest of the command queue to the next `resume`.
-/

/-- What a terminal event did. No case carries text. -/
inductive Reply where
  /-- An input is still being processed. Nothing changed: resume first and report again. -/
  | busy
  /-- The ID names no transfer in the slot. Nothing changed. -/
  | stale
  /-- The transfer ended without a delivery. -/
  | refused
  /-- The text is the next input of the owner. -/
  | delivered
  /-- The write is confirmed. -/
  | written
  deriving DecidableEq

/-- Free the slot, install the retired bank, and queue at most one input. -/
private def Session.answered (s : Session cfg σ μ ε ρ lim) (c : Candidate)
    (bank : Clipboard.Permissions.State μ lim) (todo : List (Owner × HostInput μ ρ)) :
    Session cfg σ μ ε ρ lim :=
  let t := s.replaceBank c bank
  {t with machine := {s.machine with clipboard := none,todo}}

/-- Give the owner what the bank answered. A refusal retires the transfer, with its ticket. -/
private def Session.settle (s : Session cfg σ μ ε ρ lim) (c : Candidate) :
    Clipboard.Permissions.State μ lim × Completion μ lim → Session cfg σ μ ε ρ lim × Reply
  | (bank,.message msg) =>
    (s.answered c bank [(c.target.window,.retry [⟨msg,none,none⟩])],.delivered)
  | (bank,.paste q payload) =>
    (s.answered c bank [(c.target.window,.pasted q.ticket payload.text)],.delivered)
  | (bank,.written) => (s.answered c bank [],.written)
  | (_,.ignored) | (_,.refused) => (s.drop c,.refused)

/-- End the transfer with exactly this ID. The current owner, permission, field,
ticket and deadline are checked again at `now`. A reply after a revocation, a
malformed answer and an answer of the wrong kind free the slot without a delivery. -/
def Session.complete (s : Session cfg σ μ ε ρ lim) (now : Instant) (id : TransferId)
    (terminal : Terminal) : Session cfg σ μ ε ρ lim × Reply :=
  if s.machine.busy then (s,.busy) else
  match s.current with
  | none => (s,.stale)
  | some c =>
    if identity c ≠ id then (s,.stale) else
    match s.matched c with
    | none => (s.drop c,.refused)
    | some w =>
      let rt := s.machine.single w
      s.settle c ((s.bank c).complete ((s.atTime c.target.window now).live rt)
        rt.dispatchHost.route c.serial terminal)

variable {id : TransferId} {terminal : Terminal} {reply : Reply} {w : WindowState μ lim}

/-- A reply for any other transfer changes nothing, including a late one after
the slot was used again for an identical request. -/
theorem Session.complete_stale (idle : s.machine.busy = false)
    (stale : s.current.map identity ≠ some id) (now : Instant) (terminal : Terminal) :
    s.complete now id terminal = (s,.stale) := by
  unfold Session.complete
  simp only [idle,Bool.false_eq_true,↓reduceIte]
  split
  · rfl
  · rename_i c held
    have other : identity c ≠ id := fun eq => stale (by rw [held,Option.map_some,eq])
    simp [other]

/-- A busy window keeps the transfer, so that no reply is lost. -/
theorem Session.complete_busy (busy : s.machine.busy = true) (now : Instant) (terminal : Terminal) :
    s.complete now id terminal = (s,.busy) := by
  simp [Session.complete,busy]

private theorem Session.replace_reads (s : Session cfg σ μ ε ρ lim) (c : Candidate)
    (bank : Clipboard.Permissions.State μ lim) {serial : Nat} (write : identity c = .write serial) :
    (s.replaceBank c bank).authority = s.authority := by
  simp only [Session.replaceBank,write]

/-- The end of the current transfer frees the slot in every case. Its grant is
gone, the exact rest of the command queue stays in order, and a read that waits
behind a write keeps its own grant. Nothing but a delivery queues an input. -/
theorem Session.complete_clears (idle : s.machine.busy = false) (held : s.current = some c)
    (done : s.complete now (identity c) terminal = (next,reply)) :
    next.current = none ∧ next.machine.clipboard = none ∧
    next.machine.waiting = s.machine.waiting ∧
    (reply = .delivered ∨ next.machine.todo = []) ∧
    (reply = .delivered ∨ reply = .written ∨ (reply = .refused ∧ next = s.retire (identity c))) ∧
    (∀ serial, identity c = .write serial → next.reserved = s.reserved) := by
  have none : s.machine.todo = [] := by simpa [Machine.busy] using idle
  unfold Session.complete at done
  simp only [idle,Bool.false_eq_true,↓reduceIte,held,ne_eq,not_true_eq_false] at done
  have dropped : (s.drop c,Reply.refused) = (next,reply) → next.current = Option.none ∧
      next.machine.clipboard = Option.none ∧ next.machine.waiting = s.machine.waiting ∧
      (reply = .delivered ∨ next.machine.todo = []) ∧
      (reply = .delivered ∨ reply = .written ∨ (reply = .refused ∧ next = s.retire (identity c))) ∧
      (∀ serial, identity c = .write serial → next.reserved = s.reserved) := by
    intro eq
    cases eq
    refine ⟨rfl,rfl,(forget_same ..).1,.inr ((forget_same ..).2.2.trans none),
      .inr (.inr ⟨rfl,by simp [Session.retire,held]⟩),fun serial write => ?_⟩
    exact congrArg State.readCandidate (s.replace_reads c _ write)
  split at done
  · exact dropped done
  generalize Clipboard.Permissions.State.complete .. = pair at done
  obtain ⟨bank,answer⟩ := pair
  unfold Session.settle at done
  cases answer with
  | ignored | refused => exact dropped done
  | message | paste =>
    cases done
    exact ⟨rfl,rfl,rfl,.inl rfl,.inl rfl,fun _ write =>
      congrArg State.readCandidate (s.replace_reads c _ write)⟩
  | written =>
    cases done
    exact ⟨rfl,rfl,rfl,.inr rfl,.inr (.inl rfl),fun _ write =>
      congrArg State.readCandidate (s.replace_reads c _ write)⟩

/-- An authorized read for a text field is the open paste of the field that has the keyboard, and no
composition is open in it. A delivery changes no window, so the field is the same when the text arrives. -/
theorem Session.Authorized.field {q : Route.Pasting} (h : s.Authorized now c) (op : c.operation = .field q) :
    ∃ w f, s.machine.state.windows[c.target.window]? = some w ∧
      let route := (s.machine.single w).dispatchHost.route
      route.pasting = some ⟨q.ticket,f.owner⟩ ∧ route.liveField = some f ∧ f.text.composing = false ∧
      ∀ next terminal, s.complete now (identity c) terminal = (next,.delivered) →
        next.machine.state = s.machine.state ∧ next.machine.single w = s.machine.single w := by
  obtain ⟨idle,held,_,w,found,_,_,_,_,_,_,_,current⟩ := h
  simp only [op,Context.current,Bool.and_eq_true,beq_iff_eq] at current
  obtain ⟨open_,field⟩ := current
  obtain ⟨f,live,same⟩ := (Option.any_eq_true ..).mp field
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at same
  refine ⟨w,f,found,by rw [open_,same.1],live,same.2,fun next terminal done => ?_⟩
  have kept : next.machine.state = s.machine.state := by
    unfold Session.complete at done
    simp only [idle,Bool.false_eq_true,↓reduceIte,held,ne_eq,not_true_eq_false] at done
    split at done
    · cases done
    generalize Clipboard.Permissions.State.complete .. = pair at done
    obtain ⟨bank,answer⟩ := pair
    unfold Session.settle at done
    cases answer <;> cases done
    all_goals rfl
  exact ⟨kept,by simp only [Machine.single,kept]⟩

/-- This transfer is the one in the slot, and the slot still has its command. -/
def Session.Holds (s : Session cfg σ μ ε ρ lim) (c : Candidate) : Prop :=
  s.current = some c ∧ ∃ r, s.machine.clipboard = some (c.target.window,r) ∧ matchesSlot c r = true

private theorem Session.Holds.kind (h : s.Holds c) :
    installed s.machine = !(identity c matches .write _) := by
  obtain ⟨_,⟨command,request⟩,full,fits⟩ := h
  cases op : c.operation with
  | write token bytes =>
    obtain ⟨text,eq,_⟩ := matches_write op fits
    cases eq
    simp [installed,full,identity,op]
  | field q =>
    simp only [matchesSlot,op] at fits
    split at fits <;> try contradiction
    rename_i a b d
    simp_all [installed,identity]
  | application id =>
    simp only [matchesSlot,op] at fits
    split at fits <;> try contradiction
    rename_i a b d
    simp_all [installed,identity]

/-- The proposal in the slot is the held grant of its own bank. -/
theorem Session.Holds.bank (h : s.Holds c) : (s.bank c).holds c := by
  have kind := h.kind
  obtain ⟨held,r,full,_⟩ := h
  apply (Clipboard.Permissions.State.proposes _ _).mp
  simp only [Session.current,full,bind,Option.bind_some,kind] at held
  unfold Session.bank
  split at held <;> rename_i way <;> split <;> rename_i serial id <;> simp_all

private theorem Session.held_bank (held : s.current = some c) (slot : s.matched c = some w) :
    (s.bank c).holds c :=
  Session.Holds.bank ⟨held,(matched_slot slot).1⟩

private theorem Session.Traces.bank (h : s.Traces reads writes) (c : Candidate) :
    Clipboard.Permissions.Run μ lim (s.bank c)
      (match identity c with | .write _ => writes | .read _ => reads) := by
  unfold Session.bank
  split
  · exact h.2
  · exact h.1

/-- Ending a transfer adds no submission to either history. -/
theorem Session.Traces.complete (h : s.Traces reads writes)
    (done : s.complete now id terminal = (next,reply)) : next.Traces reads writes := by
  unfold Session.complete at done
  split at done
  · cases done; exact h
  split at done
  · cases done; exact h
  rename_i c held
  split at done
  · cases done; exact h
  split at done
  · cases done; exact h.drop _
  rename_i w slot
  cases result : (s.bank c).complete ((s.atTime c.target.window now).live (s.machine.single w))
    (s.machine.single w).dispatchHost.route c.serial terminal
  rename_i bank answer
  dsimp only at done
  rw [result] at done
  unfold Session.settle at done
  have kept : ∀ todo, (s.answered c bank todo).Traces reads writes := by
    intro todo
    have run := (h.bank c).complete result
    unfold Session.answered Session.replaceBank
    split <;> rename_i serial id <;> rw [id] at run
    · exact ⟨h.1,run⟩
    · exact ⟨run,h.2⟩
  cases answer <;> cases done <;> first | exact kept _ | exact h.drop _

/-- The parts of a reply that was not refused: the transfer in the slot was
submitted before, and it is still authorized now. -/
private theorem Session.answered_from (done : s.complete now id terminal = (next,reply))
    (useful : reply = .delivered ∨ reply = .written) :
    ∃ c w bank answer, s.current = some c ∧ identity c = id ∧ s.matched c = some w ∧
      s.machine.busy = false ∧ (s.bank c).holds c ∧
      (s.bank c).complete ((s.atTime c.target.window now).live (s.machine.single w))
        (s.machine.single w).dispatchHost.route c.serial terminal = (bank,answer) ∧
      ((∃ msg, answer = .message msg ∧ reply = .delivered ∧
          next = s.answered c bank [(c.target.window,.retry [⟨msg,none,none⟩])]) ∨
       (∃ q payload, answer = .paste q payload ∧ reply = .delivered ∧
          next = s.answered c bank [(c.target.window,.pasted q.ticket payload.text)]) ∨
       (answer = .written ∧ reply = .written ∧ next = s.answered c bank [])) := by
  unfold Session.complete at done
  split at done
  · cases done; simp at useful
  rename_i idle
  split at done
  · cases done; simp at useful
  rename_i c held
  split at done
  · cases done; simp at useful
  rename_i same
  split at done
  · cases done; simp at useful
  rename_i w slot
  cases result : (s.bank c).complete ((s.atTime c.target.window now).live (s.machine.single w))
    (s.machine.single w).dispatchHost.route c.serial terminal
  rename_i bank answer
  dsimp only at done
  rw [result] at done
  unfold Session.settle at done
  refine ⟨c,w,bank,answer,held,by simpa using same,slot,by simpa using idle,
    held_bank held slot,result,?_⟩
  cases answer <;> cases done <;> simp at useful ⊢
  exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

private theorem Session.submitted_before (held : s.current = some c) (slot : s.matched c = some w)
    (idle : s.machine.busy = false) (bound : (s.bank c).holds c)
    {bank : Clipboard.Permissions.State μ lim} {answer : Completion μ lim}
    (result : (s.bank c).complete ((s.atTime c.target.window now).live (s.machine.single w))
      (s.machine.single w).dispatchHost.route c.serial terminal = (bank,answer))
    (delivered : answer ≠ .ignored) (permitted : answer ≠ .refused) :
    s.Authorized now c ∧ ∃ index, s.position c = some (index+1) := by
  obtain ⟨d,index,also,_,pos,check⟩ :=
    Clipboard.Permissions.State.complete_holds result delivered permitted
  obtain ⟨g,one,rfl⟩ := bound
  obtain ⟨g',two,rfl⟩ := also
  cases Option.some.inj (one.symm.trans two)
  exact ⟨authorized idle held slot check,index,pos⟩

/-- A delivered text answers one submitted read of the history. The read is
still in the slot, its owner, class, deadline and field are checked again, and
the text is the validated form of exactly the received bytes. It goes to the
field with that ticket or to the callback that the host registered. -/
theorem Session.Traces.delivered (h : s.Traces reads writes)
    (done : s.complete now id terminal = (next,.delivered)) :
    ∃ (c : Candidate) (payload : Clipboard.Payload lim), id = .read c.serial ∧ s.current = some c ∧ c ∈ reads ∧
      s.Authorized now c ∧ (∃ index, s.position c = some (index+1)) ∧
      terminal = .received payload.bytes ∧
      ((∃ q, c.operation = .field q ∧
          next.machine.todo = [(c.target.window,.pasted q.ticket payload.text)]) ∨
       (∃ r, s.authority.registered r ∧ c.target = r.target ∧ c.operation = .application r.id ∧
          next.machine.todo = [(c.target.window,.retry [⟨r.receive payload.text,none,none⟩])])) := by
  obtain ⟨c,w,bank,answer,held,rfl,slot,idle,bound,result,shape⟩ :=
    answered_from done (.inl rfl)
  have reading {serial : Nat} (kind : identity c = .read serial) : s.bank c = s.authority := by
    simp only [Session.bank,kind]
  rcases shape with ⟨msg,rfl,_,rfl⟩ | ⟨q,payload,rfl,_,rfl⟩ | ⟨_,no,_⟩
  · obtain ⟨auth,index,pos⟩ := submitted_before held slot idle bound result (by nofun) (by nofun)
    obtain ⟨_,_,op,_⟩ := Clipboard.Permissions.State.complete_message result bound
    have kind : identity c = .read c.serial := by simp [identity,op]
    have same := reading kind
    rw [same] at result bound
    obtain ⟨r,bytes,payload,known,address,rfl,decoded,exact_,rfl,_,_,_,_,member⟩ := h.1.message result
    have whole := (h.1.consumed bound (by rw [← same]; exact pos) (Nat.succ_pos _))
    have both : c.target = r.target ∧ c.operation = .application r.id := by
      obtain ⟨i,hi,ci⟩ := List.mem_iff_getElem.mp whole
      obtain ⟨j,hj,dj⟩ := List.mem_iff_getElem.mp member
      have heq : (reads.map Candidate.serial)[i]'(by simpa using hi) =
          (reads.map Candidate.serial)[j]'(by simpa using hj) := by
        simp only [List.getElem_map,ci,dj]
      cases h.1.submitted_once.getElem_inj.mp heq
      rw [← ci,dj]
      exact ⟨address,rfl⟩
    exact ⟨c,payload,kind,held,whole,auth,⟨index,pos⟩,
      congrArg Terminal.received (exact_.symm.trans payload.exact),
      .inr ⟨r,known,both.1,both.2,rfl⟩⟩
  · obtain ⟨auth,index,pos⟩ := submitted_before held slot idle bound result (by nofun) (by nofun)
    obtain ⟨op,rfl⟩ := Clipboard.Permissions.State.complete_paste result bound
    have kind : identity c = .read c.serial := by simp [identity,op]
    have same := reading kind
    have whole := h.1.consumed (by rw [← same]; exact bound) (by rw [← same]; exact pos)
      (Nat.succ_pos _)
    exact ⟨c,payload,kind,held,whole,auth,⟨index,pos⟩,rfl,.inl ⟨q,op,rfl⟩⟩
  · contradiction

/-- A confirmed write is one submitted write of the history. No read can be
acknowledged, and an acknowledgement queues no input. -/
theorem Session.Traces.acknowledged (h : s.Traces reads writes)
    (done : s.complete now id terminal = (next,.written)) :
    ∃ c token bytes, id = .write c.serial ∧ s.current = some c ∧ c ∈ writes ∧
      s.Authorized now c ∧ (∃ index, s.position c = some (index+1)) ∧
      terminal = .written ∧ c.operation = .write token bytes ∧ next.machine.todo = [] := by
  obtain ⟨c,w,bank,answer,held,rfl,slot,idle,bound,result,shape⟩ :=
    answered_from done (.inr rfl)
  rcases shape with ⟨_,_,no,_⟩ | ⟨_,_,_,no,_⟩ | ⟨rfl,_,rfl⟩
  · contradiction
  · contradiction
  obtain ⟨auth,index,pos⟩ := submitted_before held slot idle bound result (by nofun) (by nofun)
  obtain ⟨term,token,bytes,op⟩ := Clipboard.Permissions.State.complete_written result bound
  have kind : identity c = .write c.serial := by simp [identity,op]
  have same : s.bank c = s.writes := by simp only [Session.bank,kind]
  exact ⟨c,token,bytes,kind,held,
    h.2.consumed (by rw [← same]; exact bound) (by rw [← same]; exact pos) (Nat.succ_pos _),
    auth,⟨index,pos⟩,term,op,rfl⟩

/-- A grant that is no longer authorized gives nothing, whatever the peer
answers. The reply frees the slot, the grant and the ticket of the field. -/
theorem Session.complete_revoked (idle : s.machine.busy = false) (held : s.current = some c)
    (gone : ¬ s.Authorized now c) (terminal : Terminal) :
    s.complete now (identity c) terminal = (s.retire (identity c),.refused) := by
  cases result : s.complete now (identity c) terminal with
  | mk next reply =>
    obtain ⟨_,_,_,_,kind,_⟩ := complete_clears idle held result
    have never (useful : reply = .delivered ∨ reply = .written) : False := by
      obtain ⟨d,w,bank,answer,also,_,slot,_,bound,call,shape⟩ := answered_from result useful
      cases Option.some.inj (held.symm.trans also)
      refine gone (submitted_before held slot idle bound call ?_ ?_).1 <;>
        rcases shape with ⟨_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨rfl,_⟩ <;> nofun
    rcases kind with rfl | rfl | ⟨rfl,rfl⟩
    · exact (never (.inl rfl)).elim
    · exact (never (.inr rfl)).elim
    · rfl

/-- A transport failure and an answer with invalid or oversized text are refused. -/
theorem Session.complete_failed (idle : s.machine.busy = false) (held : s.current = some c)
    (bad : terminal = .failed ∨
      ∃ bytes e, terminal = .received bytes ∧ Clipboard.decode lim bytes = .error e) :
    s.complete now (identity c) terminal = (s.retire (identity c),.refused) := by
  cases result : s.complete now (identity c) terminal with
  | mk next reply =>
    obtain ⟨_,_,_,_,kind,_⟩ := complete_clears idle held result
    have never (useful : reply = .delivered ∨ reply = .written) : False := by
      obtain ⟨d,w,bank,answer,also,_,slot,_,bound,call,shape⟩ := answered_from result useful
      have none := Clipboard.Permissions.State.complete_failed
        (s := s.bank d) (ctx := (s.atTime d.target.window now).live (s.machine.single w))
        (route := (s.machine.single w).dispatchHost.route) (serial := d.serial) bad
      rw [call] at none
      rcases shape with ⟨_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨rfl,_⟩ <;> simp at none
    rcases kind with rfl | rfl | ⟨rfl,rfl⟩
    · exact (never (.inl rfl)).elim
    · exact (never (.inr rfl)).elim
    · rfl

/-- A permitted transfer succeeds: a submitted field read that is still
authorized delivers any valid text within the limit, and a submitted write
that is still authorized is confirmed. -/
theorem Session.complete_ready {index : Nat} (bound : (s.bank c).holds c)
    (sent : s.position c = some (index+1)) (live : s.Authorized now c) :
    (∀ q (payload : Clipboard.Payload lim), c.operation = .field q →
      (s.complete now (identity c) (.received payload.bytes)).2 = .delivered) ∧
    (∀ token bytes, c.operation = .write token bytes →
      (s.complete now (identity c) .written).2 = .written) := by
  obtain ⟨idle,held,⟨r,slot,fits⟩,w,found,going,opened,active,check,_⟩ := live
  have matched : s.matched c = some w := by
    simp [Session.matched,slot,fits,Session.window,found,going,opened,active,guard]
  refine ⟨fun q payload op => ?_,fun token bytes op => ?_⟩
  · have answer := Clipboard.Permissions.State.complete_field (payload := payload) bound sent check op
    unfold Session.complete
    simp only [idle,Bool.false_eq_true,↓reduceIte,held,ne_eq,not_true_eq_false,matched]
    generalize Clipboard.Permissions.State.complete .. = pair at answer
    obtain ⟨bank,_⟩ := pair
    cases answer
    rfl
  · have answer := Clipboard.Permissions.State.complete_write bound sent check op
    unfold Session.complete
    simp only [idle,Bool.false_eq_true,↓reduceIte,held,ne_eq,not_true_eq_false,matched]
    generalize Clipboard.Permissions.State.complete .. = pair at answer
    obtain ⟨bank,_⟩ := pair
    cases answer
    rfl

/-- So does a read of the program: with any valid text within the limit it is delivered. -/
theorem Session.read_ready {index serial : Nat} (bound : (s.bank c).holds c)
    (sent : s.position c = some (index+1)) (live : s.Authorized now c) (read : identity c = .read serial)
    (payload : Clipboard.Payload lim) :
    (s.complete now (identity c) (.received payload.bytes)).2 = .delivered := by
  cases op : c.operation with
  | field q => exact (complete_ready bound sent live).1 q payload op
  | write => simp [identity,op] at read
  | application id =>
    obtain ⟨idle,held,⟨r,slot,fits⟩,w,found,going,opened,active,check,_⟩ := live
    have matched : s.matched c = some w := by
      simp [Session.matched,slot,fits,Session.window,found,going,opened,active,guard]
    obtain ⟨msg,answer⟩ := Clipboard.Permissions.State.complete_application (payload := payload)
      bound sent check op
    unfold Session.complete
    simp only [idle,Bool.false_eq_true,↓reduceIte,held,ne_eq,not_true_eq_false,matched]
    generalize Clipboard.Permissions.State.complete .. = pair at answer
    obtain ⟨bank,_⟩ := pair
    cases answer
    rfl

/-- The proposal in the slot is the held grant of its own bank. -/
theorem Session.Authorized.holds (live : s.Authorized now c) : (s.bank c).holds c := by
  obtain ⟨_,held,⟨r,slot,fits⟩,w,found,going,opened,active,_⟩ := live
  exact held_bank (w := w) held (by
    simp [Session.matched,slot,fits,Session.window,found,going,opened,active,guard])

/-- An authorized grant that was not submitted yet goes out as soon as the transport is free. Until
then it keeps its place, its ID and its deadline. -/
theorem Session.handoff_ready (live : s.Authorized now c) (fresh : s.position c = some 0) :
    s.handoff now c (.start false) = (s,.stalled) ∧
    ∃ next, s.handoff now c (.start true) = (next,.submit c) := by
  have bound := live.holds
  obtain ⟨idle,held,⟨r,slot,fits⟩,w,found,going,opened,active,check,_⟩ := live
  have matched : s.matched c = some w := by
    simp [Session.matched,slot,fits,Session.window,found,going,opened,active,guard]
  have same : s.replaceBank c (s.bank c) = s := by
    unfold replaceBank Session.bank
    split <;> rfl
  obtain ⟨wait,_,go⟩ := Clipboard.Permissions.State.handoff_ready bound fresh check
  unfold Session.handoff Clipboard.Permissions.State.handoffInput
  simp only [idle,held,ne_eq,not_true_eq_false,decide_false,Bool.or_self,Bool.false_eq_true,
    ↓reduceIte,matched,wait,go,same]
  exact ⟨trivial,_,rfl⟩

/-! ## Runs of the protocol -/

/-- Every state that a host can bring a session into, from the real start. The
lists are the submissions in order, reads and writes apart. A driver may change
the window machine between two calls (a file drop, a frame source, an exit) as
long as it leaves the slot alone or empties it. That clause allows more than
any driver does, so a law of these runs holds for every one of them. -/
inductive Session.Reached (cfg : Profile) (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim)
    (config : Config μ) (mode : Runtime.Mode μ) :
    Session cfg σ μ ε ρ lim → List Candidate → List Candidate → Prop where
  | start {t : Session cfg σ μ ε ρ lim} {first} : Scoped.start cfg p rc config mode = .ok (t,first) →
      Reached cfg p rc config mode t [] []
  | step {t u : Session cfg σ μ ε ρ lim} {rs ws input report} :
      Reached cfg p rc config mode t rs ws → Scoped.step p t input mode = .ok (u,report) →
      Reached cfg p rc config mode u rs ws
  | resume {t : Session cfg σ μ ε ρ lim} {rs ws} : Reached cfg p rc config mode t rs ws →
      Reached cfg p rc config mode (Scoped.resume p t mode).1 rs ws
  | prepare {t : Session cfg σ μ ε ρ lim} {rs ws} (at_ : Instant) :
      Reached cfg p rc config mode t rs ws → Reached cfg p rc config mode (t.prepare at_).1 rs ws
  | handoff {t u : Session cfg σ μ ε ρ lim} {rs ws at_ d try_ did} :
      Reached cfg p rc config mode t rs ws → t.handoff at_ d try_ = (u,did) →
      Reached cfg p rc config mode u (recordRead d did rs) (recordWrite d did ws)
  | complete {t : Session cfg σ μ ε ρ lim} {rs ws} (at_ : Instant) (which : TransferId)
      (event : Terminal) : Reached cfg p rc config mode t rs ws →
      Reached cfg p rc config mode (t.complete at_ which event).1 rs ws
  | retire {t : Session cfg σ μ ε ρ lim} {rs ws} (which : TransferId) :
      Reached cfg p rc config mode t rs ws → Reached cfg p rc config mode (t.retire which) rs ws
  | outside {t : Session cfg σ μ ε ρ lim} {rs ws} (m : Machine σ μ ε ρ lim) :
      Reached cfg p rc config mode t rs ws →
      (m.clipboard = t.machine.clipboard ∨ m.clipboard = none) →
      Reached cfg p rc config mode {t with machine := m} rs ws

/-- Both grant histories of a run come from the initialized protocol. -/
theorem Session.Reached.traces {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim} {config : Config μ}
    {mode : Runtime.Mode μ} (h : Session.Reached cfg p rc config mode s reads writes) :
    s.Traces reads writes := by
  induction h with
  | start ok => exact .start ok
  | step _ ok ih => exact ih.step ok
  | resume _ ih => exact ih.resume p mode
  | prepare now _ ih => exact ih.prepare now
  | handoff _ ok ih => exact ih.handoff ok
  | complete now id terminal _ ih => exact ih.complete (reply := _) rfl
  | retire id _ ih => exact ih.retire id
  | outside _ _ _ ih => exact ih

/-- The host registered this callback for application reads. -/
def Session.registered (s : Session cfg σ μ ε ρ lim) (r : Recipient μ) : Prop :=
  s.authority.registered r

private theorem Session.registered_drop (s : Session cfg σ μ ε ρ lim) (c : Candidate) (r : Recipient μ) :
    (s.drop c).registered r ↔ s.registered r := by
  unfold Session.drop Session.replaceBank Session.bank Session.registered
  split
  · exact Iff.rfl
  · exact State.registered_refuse ..

private theorem Session.registered_resume (s : Session cfg σ μ ε ρ lim) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (r : Recipient μ) :
    (Scoped.resume p s mode).1.registered r ↔ s.registered r := by
  have staged : (Scoped.stageInput s p mode).1.registered r ↔ s.registered r := by
    unfold Scoped.stageInput
    repeat' split
    all_goals first | exact Iff.rfl | exact State.registered_receive ..
  refine Iff.trans ?_ staged
  unfold Scoped.resume Scoped.promote
  dsimp only
  repeat' split
  all_goals first | exact Iff.rfl | exact State.registered_refuse ..

/-- The callback of a run is the one of the launch, and nothing later replaces it. -/
theorem Session.Reached.registered {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim}
    {config : Config μ} {mode : Runtime.Mode μ}
    (h : Session.Reached cfg p rc config mode s reads writes) (r : Recipient μ) :
    s.registered r ↔ config.recipient = some r := by
  induction h with
  | start ok =>
    simp only [Scoped.start,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    cases ok
    exact State.registered_initial ..
  | step _ ok ih =>
    simp only [Scoped.step,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok
    exact (registered_resume ..).trans ih
  | resume _ ih => exact (registered_resume ..).trans ih
  | prepare _ _ ih =>
    refine Iff.trans ?_ ih
    simp only [Session.prepare,Id.run,pure]
    repeat' split
    all_goals exact Iff.rfl
  | handoff _ ok ih =>
    refine Iff.trans ?_ ih
    unfold Session.handoff at ok
    split at ok
    · cases ok; exact Iff.rfl
    split at ok
    · cases ok; exact registered_drop ..
    generalize result : Clipboard.Permissions.State.handoffInput .. = pair at ok
    obtain ⟨bank,act⟩ := pair
    have kept := State.registered_handoff result r
    cases act <;> cases ok <;> first | exact registered_drop .. | skip
    all_goals
      unfold Session.replaceBank Session.registered
      unfold Session.bank at kept
      split
      · exact Iff.rfl
      · rename_i id
        rw [id] at kept
        exact kept
  | complete at_ which event _ ih =>
    rename_i t _ _ _
    refine Iff.trans ?_ ih
    unfold Session.complete
    split
    · exact Iff.rfl
    split
    · exact Iff.rfl
    rename_i c _
    split
    · exact Iff.rfl
    split
    · exact registered_drop ..
    rename_i w _
    dsimp only
    cases result : (t.bank c).complete ((t.atTime c.target.window at_).live (t.machine.single w))
      (t.machine.single w).dispatchHost.route c.serial event
    rename_i bank answer
    have kept : bank.registered r ↔ (t.bank c).registered r := by
      cases (Prod.mk.inj result).1
      exact State.registered_refuse ..
    have answered (todo) : (t.answered c bank todo).registered r ↔ t.registered r := by
      unfold Session.answered Session.replaceBank Session.registered
      unfold Session.bank at kept
      split
      · exact Iff.rfl
      · rename_i id
        rw [id] at kept
        exact kept
    unfold Session.settle
    cases answer <;> first | exact answered _ | exact registered_drop ..
  | retire which _ ih =>
    refine Iff.trans ?_ ih
    unfold Session.retire
    repeat' split
    all_goals first | exact Iff.rfl | exact registered_drop ..
  | outside _ _ _ ih => exact ih

/-! ## What a budget leaves alone -/

private theorem stage_slot (s : Session cfg σ μ ε ρ lim) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    (stageInput s p mode).1.machine.clipboard = s.machine.clipboard ∧
    (stageInput s p mode).1.writes = s.writes ∧
    ∀ c, s.authority.holds c → (stageInput s p mode).1.authority = s.authority := by
  have plain : (Restricted.stage (commands cfg) mode p s.machine).1.clipboard = s.machine.clipboard := by
    unfold Restricted.stage
    repeat' split
    all_goals rfl
  unfold stageInput
  dsimp only
  split
  · split
    · exact ⟨plain,rfl,fun _ _ => rfl⟩
    · split
      · exact ⟨plain,rfl,fun _ _ => rfl⟩
      · exact ⟨rfl,rfl,fun c held => State.receive_held held ..⟩
  · exact ⟨plain,rfl,fun _ _ => rfl⟩

/-- The commands of a scoped budget go through the class-only drain and publication, on the
profile without read classes. What is proved about that drain holds here too: its order, its
decisions, its activation checks and its refusals without a payload. -/
theorem resume_drain (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    ∃ staged portion r, stageInput s p mode = (staged,portion) ∧
      r = History.afterStage (some (commands cfg)) mode p (staged.machine,portion) ∧
      History.Scheduled (History.beforeOutput (some (commands cfg)) mode p (staged.machine,portion)) r ∧
      resume p s mode = promote {staged with machine := r.1} r.2 :=
  ⟨_,_,_,rfl,rfl,History.output_history ..,rfl⟩

private theorem drained_slot {x : Owner × Commands.Receipt μ ε} (cfg : Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (part : Machine σ μ ε ρ lim × Output μ ε)
    (start : part.1.clipboard = some x) :
    (History.afterStage (some cfg) mode p part).1.clipboard = some x := by
  have issue (n : Machine σ μ ε ρ lim) (b : Output μ ε) (full : n.clipboard = some x) :
      (History.flushCommands (some cfg) n b).1.clipboard = some x := by
    obtain ⟨_,_,_,_,delivered,_⟩ := (History.issue_history (some cfg) n b).decisions
    rcases delivered with ⟨_,same⟩ | ⟨free,_⟩
    · exact same.trans full
    · rw [full] at free; contradiction
  have before : (History.beforeOutput (some cfg) mode p part).1.clipboard = some x := by
    unfold History.beforeOutput
    split
    · exact start
    dsimp only
    rcases (History.publication_map (some cfg) mode p
      (History.flushCommands (some cfg) part.1 part.2).1
      (History.flushCommands (some cfg) part.1 part.2).2).1.drain with
      ⟨_,slot,_⟩ | ⟨n,b,_,slot,_,_,out⟩
    · exact slot.trans (issue _ _ start)
    · rw [out]
      exact issue _ _ (slot.trans (issue _ _ start))
  rcases (History.output_history (some cfg) mode p part).clipboard with same | ⟨free,_⟩
  · exact same.trans before
  · rw [before] at free; contradiction

private abbrev drained (s : Session cfg σ μ ε ρ lim) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :=
  History.afterStage (some (commands cfg)) mode p ((stageInput s p mode).1.machine,(stageInput s p mode).2)

private theorem resume_eq (s : Session cfg σ μ ε ρ lim) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    resume p s mode =
      promote {(stageInput s p mode).1 with machine := (drained s p mode).1} (drained s p mode).2 := rfl

/-- An occupied slot stays through every budget. -/
theorem resume_slot {x : Owner × Commands.Receipt μ ε} (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (full : s.machine.clipboard = some x) :
    (resume p s mode).1.machine.clipboard = some x := by
  have after : (drained s p mode).1.clipboard = some x :=
    drained_slot (commands cfg) p mode _ ((stage_slot s p mode).1.trans full)
  rw [resume_eq]
  exact (promote_blocked (by simp [Session.blocked,after]) _).2.1.trans after

/-- The transfer in the slot keeps its command, its grant and its cursor through every budget.
Only the transport and the reply can move or end it. -/
theorem Session.Holds.resume (h : s.Holds c) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    (Scoped.resume p s mode).1.Holds c ∧
      (Scoped.resume p s mode).1.position c = s.position c := by
  have kind := h.kind
  have bound := h.bank
  obtain ⟨held,r,full,fits⟩ := h
  have slot := resume_slot p mode full
  have after : (drained s p mode).1.clipboard = some (c.target.window,r) :=
    drained_slot (commands cfg) p mode _ ((stage_slot s p mode).1.trans full)
  obtain ⟨_,writes,reads⟩ := stage_slot s p mode
  have written : (Scoped.resume p s mode).1.writes = s.writes := by
    rw [resume_eq]
    unfold promote
    repeat' split
    all_goals exact writes
  have banks : (Scoped.resume p s mode).1.bank c = s.bank c := by
    unfold Session.bank at bound ⊢
    split
    · exact written
    · rename_i serial id
      simp only [id] at bound
      have here : installed (drained s p mode).1 = true := by
        have : installed (drained s p mode).1 = installed s.machine := by
          simp only [installed,after,full]
        rw [this,kind,id]; rfl
      rw [resume_eq]
      unfold promote
      simp only [here,↓reduceIte]
      exact reads c bound
  refine ⟨⟨?_,r,slot,fits⟩,by simp only [Session.position,banks]⟩
  have same : installed (Scoped.resume p s mode).1.machine = installed s.machine := by
    simp only [installed,slot,full]
  have prop := (Clipboard.Permissions.State.proposes _ _).mpr bound
  rw [← banks] at prop
  simp only [Session.current,slot,same,kind,bind,Option.bind_some]
  unfold Session.bank at prop
  split at prop <;> rename_i id <;> simp only [id] <;> exact prop

/-- The same for a budget that starts with a new input. -/
theorem Session.Holds.step {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {input : Input μ ρ}
    (h : s.Holds c) (ok : Scoped.step p s input mode = .ok (next,out)) :
    next.Holds c ∧ next.position c = s.position c := by
  simp only [Scoped.step,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i m got
  cases ok
  have slot := (accept_admitted got).clipboard
  have moved : ({s with machine := m.1} : Session cfg σ μ ε ρ lim).Holds c := by
    obtain ⟨held,r,full,fits⟩ := h
    have same : installed m.1 = installed s.machine := by simp only [installed,slot]
    refine ⟨?_,r,slot.trans full,fits⟩
    simp only [Session.current] at held ⊢
    rw [slot,same]
    exact held
  exact moved.resume p mode

/-- An input of the outside world gives no answer to a transfer: it leaves an occupied slot. -/
theorem step_slot {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {input : Input μ ρ}
    {x : Owner × Commands.Receipt μ ε} (full : s.machine.clipboard = some x)
    (ok : Scoped.step p s input mode = .ok (next,out)) : next.machine.clipboard = some x := by
  simp only [Scoped.step,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i m got
  cases ok
  exact resume_slot (s := {s with machine := m.1}) p mode ((accept_admitted got).clipboard.trans full)

/-- A submission leaves the transfer in the slot, at position one. -/
theorem Session.Holds.submitted (ok : s.handoff now c attempt = (next,.submit sent)) :
    next.Holds sent ∧ next.position sent = some 1 := by
  obtain ⟨rfl,_,⟨_,_,fits,_⟩,machine,_,pos⟩ := Session.submitted ok
  exact ⟨⟨Session.submitted_current ok,by rw [machine]; exact fits⟩,pos⟩

/-! ## Sessions inside a transport

A transport stores one window machine. A scoped session travels in it as the machine with its
`Vault`. The profile is fixed at launch and is not part of the vault.
-/

/-- The machine that a transport stores for this session. -/
def Session.pack (s : Session cfg σ μ ε ρ lim) : Machine σ μ ε ρ lim :=
  {s.machine with scope := some ⟨s.config.reads,s.config.endpoint,s.config.recipient,s.authority,s.writes⟩}

/-- The session of a stored machine. A class-only or unrestricted machine has none. -/
def unpack? (cfg : Profile) (m : Machine σ μ ε ρ lim) : Option (Session cfg σ μ ε ρ lim) :=
  m.scope.map fun v => ⟨m,⟨v.reads,v.endpoint,v.recipient⟩,v.authority,v.writes⟩

theorem pack_unpack {m : Machine σ μ ε ρ lim} (ok : unpack? cfg m = some s) :
    s.machine = m ∧ s.pack = m := by
  obtain ⟨v,has,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,by simp only [Session.pack]; rw [← has]⟩

theorem unpack_pack (s : Session cfg σ μ ε ρ lim) :
    unpack? cfg s.pack = some {s with machine := s.pack} := rfl

/-- Launch for a transport. -/
def startMachine (cfg : Profile) (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim)
    (config : Config μ) (mode : Runtime.Mode μ) : Result (Machine σ μ ε ρ lim × Output μ ε) := do
  let (s,out) ← start cfg p rc config mode
  return (s.pack,out)

/-- One input for a stored session. A machine without a vault gets the class-only budget
without read classes, so that it can never read. -/
def stepMachine (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (input : Input μ ρ) (mode : Runtime.Mode μ) : Result (Machine σ μ ε ρ lim × Output μ ε) := do
  match unpack? cfg m with
  | none => Restricted.stepMachine (commands cfg) p m input mode
  | some s =>
    let (next,out) ← step p s input mode
    return (next.pack,out)

/-- The rest of an input for a stored session. -/
def resumeMachine (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : Machine σ μ ε ρ lim × Output μ ε :=
  match unpack? cfg m with
  | none => Restricted.resumeMachine (commands cfg) p m mode
  | some s =>
    let (next,out) := resume p s mode
    (next.pack,out)

/-- A stored machine whose session is in a run from the real start, with its two histories. -/
def Stored (cfg : Profile) (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim) (config : Config μ)
    (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (reads writes : List Candidate) : Prop :=
  ∃ s, unpack? cfg m = some s ∧ Session.Reached cfg p rc config mode s reads writes

variable {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim} {config : Config μ} {mode : Runtime.Mode μ}
  {m t : Machine σ μ ε ρ lim}

/-- Packing keeps the run. -/
theorem Session.Reached.pack (h : Session.Reached cfg p rc config mode s reads writes) :
    Stored cfg p rc config mode s.pack reads writes :=
  ⟨_,unpack_pack s,h.outside s.pack (.inl rfl)⟩

theorem Stored.start (ok : startMachine cfg p rc config mode = .ok (m,out)) :
    Stored cfg p rc config mode m [] [] := by
  simp only [startMachine,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i first
  cases ok
  exact (Session.Reached.start first).pack

theorem Stored.step {input : Input μ ρ} (h : Stored cfg p rc config mode m reads writes)
    (ok : stepMachine cfg p m input mode = .ok (t,out)) : Stored cfg p rc config mode t reads writes := by
  obtain ⟨s,found,run⟩ := h
  simp only [stepMachine,found,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i done
  cases ok
  exact (run.step done).pack

theorem Stored.resume (h : Stored cfg p rc config mode m reads writes) :
    Stored cfg p rc config mode (resumeMachine cfg p m mode).1 reads writes := by
  obtain ⟨s,found,run⟩ := h
  simp only [resumeMachine,found]
  exact run.resume.pack

/-- A change of the transport that leaves the vault, and leaves or empties the slot. -/
theorem Stored.outside (h : Stored cfg p rc config mode m reads writes) (vault : t.scope = m.scope)
    (slot : t.clipboard = m.clipboard ∨ t.clipboard = none) :
    Stored cfg p rc config mode t reads writes := by
  obtain ⟨s,found,run⟩ := h
  obtain ⟨v,has,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨_,by simp only [unpack?,vault,has,Option.map_some],run.outside t slot⟩

/-- The transfer in the slot of this stored machine is the submitted grant `c`. -/
def Submitted (cfg : Profile) (m : Machine σ μ ε ρ lim) (c : Candidate) : Prop :=
  ∃ s : Session cfg σ μ ε ρ lim, unpack? cfg m = some s ∧ s.Holds c ∧ s.position c = some 1

/-- A handoff that submits leaves the grant submitted in the packed session. -/
theorem Submitted.handoff (ok : s.handoff now c attempt = (next,.submit sent)) :
    Submitted cfg next.pack sent := by
  obtain ⟨held,pos⟩ := Session.Holds.submitted ok
  exact ⟨_,unpack_pack next,held,pos⟩

theorem Submitted.outside (h : Submitted cfg m c) (vault : t.scope = m.scope)
    (slot : t.clipboard = m.clipboard) : Submitted cfg t c := by
  obtain ⟨s,found,⟨held,fits⟩,pos⟩ := h
  obtain ⟨v,has,rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨⟨t,⟨v.reads,v.endpoint,v.recipient⟩,v.authority,v.writes⟩,
    by simp only [unpack?,vault,has,Option.map_some],⟨?_,?_⟩,pos⟩
  · simp only [Session.current,installed,slot] at held ⊢
    exact held
  · simp only [slot]
    exact fits

theorem Submitted.resume (h : Submitted cfg m c) : Submitted cfg (resumeMachine cfg p m mode).1 c := by
  obtain ⟨s,found,held,pos⟩ := h
  obtain ⟨kept,same⟩ := held.resume p mode
  simp only [resumeMachine,found]
  exact ⟨_,unpack_pack _,kept,same.trans pos⟩

theorem Submitted.step {input : Input μ ρ} (h : Submitted cfg m c)
    (ok : stepMachine cfg p m input mode = .ok (t,out)) : Submitted cfg t c := by
  obtain ⟨s,found,held,pos⟩ := h
  simp only [stepMachine,found,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i done
  cases ok
  obtain ⟨kept,same⟩ := held.step done
  exact ⟨_,unpack_pack _,kept,same.trans pos⟩

/-- Both adapters keep an occupied slot. -/
theorem machine_slot {x : Owner × Commands.Receipt μ ε} (full : m.clipboard = some x) :
    (resumeMachine cfg p m mode).1.clipboard = some x ∧
    ∀ input t out, stepMachine cfg p m input mode = .ok (t,out) → t.clipboard = some x := by
  cases found : unpack? cfg m with
  | none =>
    have turn (n : Machine σ μ ε ρ lim) (kept : n.clipboard = some x) :
        (Restricted.resumeMachine (commands cfg) p n mode).1.clipboard = some x := by
      refine drained_slot (commands cfg) p mode (Restricted.stage (commands cfg) mode p n) ?_
      refine Eq.trans ?_ kept
      unfold Restricted.stage
      repeat' split
      all_goals rfl
    simp only [resumeMachine,stepMachine,found]
    refine ⟨turn m full,fun input t out ok => ?_⟩
    simp only [Restricted.stepMachine,Restricted.step,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    rename_i done
    repeat (split at done <;> try contradiction)
    rename_i got
    cases done
    cases ok
    exact turn _ ((accept_admitted got).clipboard.trans full)
  | some s =>
    have same : s.machine.clipboard = some x := by rw [(pack_unpack found).1]; exact full
    simp only [resumeMachine,stepMachine,found]
    refine ⟨resume_slot p mode same,fun input t out ok => ?_⟩
    simp only [bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i done
    cases ok
    exact step_slot same done

/-- The last action of a budget leaves the queues of commands and inputs. It fills only an empty
slot, only with the reserved read, and only when no command waits. It adds at most one refusal. -/
theorem promote_order (s : Session cfg σ μ ε ρ lim) (out : Output μ ε) :
    let r := promote s out
    r.1.machine.waiting = s.machine.waiting ∧ r.1.machine.todo = s.machine.todo ∧
    (r.1.machine.clipboard = s.machine.clipboard ∨
      s.machine.clipboard = none ∧ s.machine.waiting = [] ∧ ∃ c receipt, s.reserved = some c ∧
        r.1.machine.clipboard = some (c.target.window,receipt)) ∧
    (r.2 = out ∨ ∃ c, s.reserved = some c ∧ ∃ cap,
      r.2 = {out with records := out.records.push (c.target.window,denial (reason cap))}) := by
  unfold promote
  dsimp only
  split
  · exact ⟨rfl,rfl,.inl rfl,.inl rfl⟩
  split
  · exact ⟨rfl,rfl,.inl rfl,.inl rfl⟩
  rename_i c held
  split
  · obtain ⟨waiting,slot,todo⟩ := forget_same s.machine c
    exact ⟨waiting,todo,.inl slot,.inr ⟨c,held,_,rfl⟩⟩
  · split
    · exact ⟨rfl,rfl,.inl rfl,.inl rfl⟩
    · rename_i clear
      simp only [Session.blocked,Bool.or_eq_true,not_or,Bool.not_eq_true',Bool.not_eq_true,
        Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at clear
      exact ⟨rfl,rfl,.inr ⟨clear.2,by simpa using clear.1.2,c,_,held,rfl⟩,.inl rfl⟩

/-- The whole budget: the class-only drain and publication for the commands, then that last action
on what is left (`promote_order`). -/
theorem resume_order (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    ∃ staged portion r, stageInput s p mode = (staged,portion) ∧
      r = History.afterStage (some (commands cfg)) mode p (staged.machine,portion) ∧
      History.Scheduled (History.beforeOutput (some (commands cfg)) mode p (staged.machine,portion)) r ∧
      let done := resume p s mode
      done.1.machine.waiting = r.1.waiting ∧ done.1.machine.todo = r.1.todo ∧
      (done.1.machine.clipboard = r.1.clipboard ∨
        r.1.clipboard = none ∧ r.1.waiting = [] ∧ ∃ c receipt, staged.reserved = some c ∧
          done.1.machine.clipboard = some (c.target.window,receipt)) ∧
      (done.2 = r.2 ∨ ∃ c, staged.reserved = some c ∧ ∃ cap,
        done.2 = {r.2 with records := r.2.records.push (c.target.window,denial (reason cap))}) := by
  obtain ⟨staged,portion,r,stage,drain,order,last⟩ := resume_drain p s mode
  refine ⟨staged,portion,r,stage,drain,order,?_⟩
  rw [last]
  exact promote_order {staged with machine := r.1} r.2

/-! ## What the profile allows -/

/-- The rules of a profile hold for its commands, which have fewer classes. -/
theorem commands_rules {P : Commands.Receipt μ ε → Prop} (rules : Rules cfg lim P) :
    Rules (commands cfg) lim P :=
  ⟨rules.denied,fun paste => absurd rfl ((commands_granted cfg _).mp paste).2.2,
    fun judge x real grant => rules.issued judge x real ((commands_granted cfg _).mp grant).1⟩

private theorem stage_carries {P : Commands.Receipt μ ε → Prop} (denied : ∀ e, P (denial e))
    (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (slot : ∀ x ∈ s.machine.clipboard, P x.2) :
    Carries P (stageInput s p mode).1.machine (stageInput s p mode).2 := by
  refine ⟨by rw [(stage_slot s p mode).1]; exact slot,?_⟩
  have plain : (Restricted.stage (commands cfg) mode p s.machine).2.records = #[] :=
    (stage_order (commands cfg) mode p ⟨s.machine⟩).1
  unfold stageInput
  dsimp only
  split
  · split
    · simp [plain]
    · split
      · simp [plain]
      · intro x mem
        unfold route at mem
        dsimp only at mem
        repeat' split at mem
        all_goals first
          | (change x ∈ ([] : List _) at mem; exact nomatch mem)
          | (change x ∈ [_] at mem; cases List.mem_singleton.mp mem; exact denied _)
  · simp [plain]

/-- Every budget of a scoped session keeps to the classes of the profile: in the slot, also for a
read that the host puts there, and in the report. -/
theorem resume_carries {P : Commands.Receipt μ ε → Prop} (rules : Rules cfg lim P)
    (read : Capability.clipboardRead ∈ cfg.policy.grants →
      ∀ receive, P ⟨.announce "",.clipboardRead receive⟩)
    (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim) (mode : Runtime.Mode μ)
    (slot : ∀ x ∈ s.machine.clipboard, P x.2) :
    Carries P (resume p s mode).1.machine (resume p s mode).2 ∧
      ((resume p s mode).2.cancelTasks.isEmpty = false → Capability.task ∈ cfg.policy.grants) := by
  have narrow := commands_rules rules
  have staged := stage_carries rules.denied p mode slot
  have done := ask_carries narrow _ _ (flow_carries narrow p mode
    ((stageInput s p mode).1.machine,(stageInput s p mode).2) staged)
  unfold resume
  dsimp only at done ⊢
  generalize stageInput s p mode = part at done ⊢
  obtain ⟨held,portion⟩ := part
  dsimp only at done ⊢
  generalize checkedAsk _ _ _ = b at done ⊢
  have freed : (release (commands cfg) b.2).cancelTasks.isEmpty = false →
      Capability.task ∈ cfg.policy.grants := by
    simp only [release]
    split
    · exact fun _ => ((commands_granted cfg _).mp (by assumption)).1
    · intro bad; contradiction
  have old : Carries P b.1 (release (commands cfg) b.2) := by
    refine ⟨done.1,fun x mem => ?_⟩
    simp only [release,Array.toList_map] at mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    unfold redact
    split
    · exact rules.denied _
    · exact done.2 _ hy
  generalize release (commands cfg) b.2 = out at freed old ⊢
  unfold promote
  split
  · exact ⟨old,freed⟩
  split
  · exact ⟨old,freed⟩
  rename_i c _
  split
  · refine ⟨⟨?_,?_⟩,freed⟩
    · simp only [cancel,(forget_same ..).2.1]
      exact old.1
    · intro x mem
      simp only [cancel,refuse,Array.toList_push] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact old.2 x mem
      · cases List.mem_singleton.mp mem
        exact rules.denied _
  · rename_i r ready
    split
    · exact ⟨old,freed⟩
    · refine ⟨⟨?_,old.2⟩,freed⟩
      intro x mem
      cases Option.some.inj (Option.mem_def.mp mem)
      simp only [available,bind,Option.bind_eq_some_iff] at ready
      obtain ⟨_,_,_,_,made⟩ := ready
      rcases Clipboard.Permissions.State.readSlot_class made with ⟨grant,ticket,rfl⟩ | ⟨grant,receive,rfl⟩
      · exact rules.paste grant ticket
      · exact read grant receive

/-- The same for the three functions that a transport installs, from any machine whose slot keeps
to the profile. -/
theorem machine_carries {P : Commands.Receipt μ ε → Prop} (rules : Rules cfg lim P)
    (read : Capability.clipboardRead ∈ cfg.policy.grants →
      ∀ receive, P ⟨.announce "",.clipboardRead receive⟩) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) :
    let Good := fun (m : Machine σ μ ε ρ lim) (out : Output μ ε) =>
      Carries P m out ∧ (out.cancelTasks.isEmpty = false → Capability.task ∈ cfg.policy.grants)
    (∀ rc config m out, startMachine cfg p rc config mode = .ok (m,out) → Good m out) ∧
    (∀ m, (∀ x ∈ m.clipboard, P x.2) →
      Good (resumeMachine cfg p m mode).1 (resumeMachine cfg p m mode).2) ∧
    (∀ m input t out, (∀ x ∈ m.clipboard, P x.2) → stepMachine cfg p m input mode = .ok (t,out) →
      Good t out) := by
  have narrow := commands_rules rules
  have class_ {k : Restricted.Session (commands cfg) σ μ ε ρ lim}
      (slot : ∀ x ∈ k.machine.clipboard, P x.2) :
      Carries P (Restricted.resume p k mode).1.machine (Restricted.resume p k mode).2 ∧
        ((Restricted.resume p k mode).2.cancelTasks.isEmpty = false →
          Capability.task ∈ cfg.policy.grants) := by
    obtain ⟨h,cancels⟩ := Restricted.resume_carries narrow p k mode slot
    exact ⟨h,fun some_ => ((commands_granted cfg _).mp (cancels some_)).1⟩
  have turn (m : Machine σ μ ε ρ lim) (slot : ∀ x ∈ m.clipboard, P x.2) :
      Carries P (resumeMachine cfg p m mode).1 (resumeMachine cfg p m mode).2 ∧
        ((resumeMachine cfg p m mode).2.cancelTasks.isEmpty = false →
          Capability.task ∈ cfg.policy.grants) := by
    cases found : unpack? cfg m with
    | none =>
      simp only [resumeMachine,found]
      exact class_ (k := ⟨m⟩) slot
    | some s =>
      simp only [resumeMachine,found]
      exact resume_carries rules read p s mode (by rw [(pack_unpack found).1]; exact slot)
  refine ⟨?_,turn,?_⟩
  · intro rc config m out ok
    simp only [startMachine,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i first
    cases ok
    obtain ⟨_,_,session,begun,same⟩ := start_history first
    obtain ⟨initial,empty,eq⟩ := start_resume begun
    have h := class_ (k := initial) (by simp [empty])
    rw [← eq] at h
    refine ⟨⟨?_,h.1.2⟩,h.2⟩
    show ∀ x ∈ Machine.clipboard _, _
    simp only [Session.pack,same]
    exact h.1.1
  · intro m input t out slot ok
    cases found : unpack? cfg m with
    | none =>
      simp only [stepMachine,found] at ok
      obtain ⟨u,errors,a,_,same,eq,rfl⟩ := Restricted.stepMachine_resume ok
      obtain ⟨k,rfl,go⟩ := resumeMachine_session (commands cfg) p u mode
      have h := class_ (k := k) (by rw [same]; exact slot)
      rw [go] at eq
      cases eq
      exact h
    | some s =>
      simp only [stepMachine,found,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      rename_i done
      cases ok
      simp only [step,bind,Except.bind,pure,Except.pure] at done
      repeat (split at done <;> try contradiction)
      rename_i got
      cases done
      exact resume_carries rules read p _ mode (by
        show ∀ x ∈ Machine.clipboard _, _
        rw [(accept_admitted got).clipboard,(pack_unpack found).1]
        exact slot)

/-! ## The activation ledgers -/

/-- What a window routes with: the presented tree, the lifetimes, the gate of protected actions, the
ledger, the grab and the pointer, and the clock and host settings beside them. Only the ticket of a
field that waits for a paste is left out. -/
def routed (w : WindowState μ lim) :=
  ({w.host.route with pasting := none},w.host.clock,w.cfg.host)

/-- A window without the ticket of a field that waits for a paste. -/
def unticketed (w : WindowState μ lim) : WindowState μ lim := {w with host.route.pasting := none}

/-- What the host may change between two budgets, and what the grants of a restricted application may change in one:
only the tickets of fields that wait for a paste, and what is not named here (the slot, the grants). The rest of every
window is the same, with its ledger, its editors, its messages and what it waits for. So are the counter of the tokens,
the clock, the roster, what the program said (its model, the windows that it declared and their scale, and the commands
that wait), and whether there is something new to show. No message is forgotten, and no input that waits. -/
structure Keeps (m n : Machine σ μ ε ρ lim) : Prop where
  serial : n.state.serial = m.state.serial
  global : n.state.global = m.state.global
  roster : n.state.roster = m.state.roster
  windows : ∀ o : Owner, (n.state.windows[o]?).map unticketed = (m.state.windows[o]?).map unticketed
  host : n.state.cfg.host = m.state.cfg.host
  model : n.state.model = m.state.model
  declared : n.state.declared = m.state.declared
  scale : n.state.cfg.context.scale = m.state.cfg.context.scale
  waiting : n.waiting = m.waiting
  changed : n.changed = m.changed
  kept : m.Kept → n.Kept
  busy : m.busy = true → n.busy = true

theorem Keeps.clock (h : Keeps m t) : t.state.global.clock = m.state.global.clock := by rw [h.global]

/-- Everything that does not read a ticket is the same in each window. -/
theorem Keeps.at {α : Type} (h : Keeps m t) (f : WindowState μ lim → α) (blind : ∀ w, f (unticketed w) = f w) (o : Owner) :
    (t.state.windows[o]?).map f = (m.state.windows[o]?).map f := by
  have same := congrArg (Option.map f) (h.windows o)
  simpa only [Option.map_map,Function.comp_def,blind] using same

theorem Keeps.ledgers (h : Keeps m t) (o : Owner) : (t.state.windows[o]?).map (·.host.route.activation) =
    (m.state.windows[o]?).map (·.host.route.activation) := h.at _ (fun _ => rfl) o

theorem Keeps.routes (h : Keeps m t) (o : Owner) : (t.state.windows[o]?).map routed = (m.state.windows[o]?).map routed :=
  h.at _ (fun _ => rfl) o

/-- A stored window of either machine is one of the other, up to a ticket. -/
theorem Keeps.window (h : Keeps m t) {o : Owner} {w : WindowState μ lim} (new : t.state.windows[o]? = some w) :
    ∃ v, m.state.windows[o]? = some v ∧ unticketed w = unticketed v := by
  have same := h.windows o
  rw [new] at same
  obtain ⟨v,old,eq⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨v,old,eq.symm⟩

private theorem kept_of (windows : ∀ o : Owner, (t.state.windows[o]?).map unticketed = (m.state.windows[o]?).map unticketed)
    (todo : t.todo = m.todo) (kept : m.Kept) : t.Kept := by
  intro o w new more
  have same := windows o
  rw [new] at same
  obtain ⟨v,old,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have queue : (unticketed v).host.queue = (unticketed w).host.queue := by rw [eq]
  rw [todo]
  exact kept o v old fun none_ => more ((congrArg (·.items) queue).symm.trans none_)

theorem Keeps.of_state (same : t.state = m.state) (waiting : t.waiting = m.waiting := by rfl)
    (changed : t.changed = m.changed := by rfl) (todo : t.todo = m.todo := by rfl) : Keeps m t :=
  ⟨by rw [same],by rw [same],by rw [same],fun _ => by rw [same],by rw [same],by rw [same],by rw [same],by rw [same],
    waiting,changed,kept_of (fun _ => by rw [same]) todo,by unfold Machine.busy; rw [todo]; exact id⟩

/-- A machine without unfinished input may get one. -/
theorem Keeps.of_idle (idle : m.busy = false) (same : t.state = m.state) (waiting : t.waiting = m.waiting := by rfl)
    (changed : t.changed = m.changed := by rfl) : Keeps m t :=
  ⟨by rw [same],by rw [same],by rw [same],fun _ => by rw [same],by rw [same],by rw [same],by rw [same],by rw [same],
    waiting,changed,fun kept o w found more => absurd (kept.idle idle o w (by rw [← same]; exact found)) more,
    fun busy => by rw [idle] at busy; contradiction⟩

theorem Keeps.trans {u : Machine σ μ ε ρ lim} (a : Keeps m t) (b : Keeps t u) : Keeps m u :=
  ⟨b.serial.trans a.serial,b.global.trans a.global,b.roster.trans a.roster,
    fun o => (b.windows o).trans (a.windows o),b.host.trans a.host,b.model.trans a.model,b.declared.trans a.declared,
    b.scale.trans a.scale,b.waiting.trans a.waiting,b.changed.trans a.changed,b.kept ∘ a.kept,b.busy ∘ a.busy⟩

private theorem forget_keeps (m : Machine σ μ ε ρ lim) (c : Candidate) : Keeps m (forget m c) := by
  unfold forget
  repeat' split
  all_goals first | exact .of_state rfl | skip
  rename_i w _ found _
  have windows (o : Owner) : ((m.state.windows.insert c.target.window
      {w with host.route := w.host.route.answered})[o]?).map unticketed = (m.state.windows[o]?).map unticketed := by
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i same
      rw [← eq_of_beq same,found]
      rfl
    · rfl
  exact ⟨rfl,rfl,rfl,windows,rfl,rfl,rfl,rfl,rfl,rfl,kept_of windows rfl,id⟩

private theorem Session.drop_keeps (s : Session cfg σ μ ε ρ lim) (c : Candidate) :
    Keeps s.machine (s.drop c).machine :=
  (forget_keeps s.machine c).trans (.of_state rfl)

/-- Giving up a transfer changes no ledger. The slot is empty or as before. -/
theorem Session.retire_keeps (s : Session cfg σ μ ε ρ lim) (id : TransferId) :
    Keeps s.machine (s.retire id).machine ∧
      ((s.retire id).machine.clipboard = s.machine.clipboard ∨ (s.retire id).machine.clipboard = none) := by
  unfold Session.retire
  repeat' split
  all_goals first
    | exact ⟨.of_state rfl,.inl rfl⟩
    | exact ⟨s.drop_keeps _,.inr rfl⟩

/-- Nor does the check of the command in the slot. -/
theorem Session.prepare_keeps (s : Session cfg σ μ ε ρ lim) (now : Instant) :
    Keeps s.machine (s.prepare now).1.machine ∧
      ((s.prepare now).1.machine.clipboard = s.machine.clipboard ∨
        (s.prepare now).1.machine.clipboard = none) := by
  simp only [Session.prepare,Id.run,pure]
  repeat' split
  all_goals first
    | exact ⟨.of_state rfl,.inl rfl⟩
    | exact ⟨.of_state rfl,.inr rfl⟩

/-- Nor does the step that gives the command to the wire. -/
theorem Session.handoff_keeps (ok : s.handoff now c attempt = (next,action)) :
    Keeps s.machine next.machine ∧
      (next.machine.clipboard = s.machine.clipboard ∨ next.machine.clipboard = none) := by
  unfold Session.handoff at ok
  split at ok
  · cases ok; exact ⟨.of_state rfl,.inl rfl⟩
  split at ok
  · cases ok; exact ⟨s.drop_keeps _,.inr rfl⟩
  dsimp only at ok
  split at ok <;> cases ok
  · exact ⟨s.drop_keeps _,.inr rfl⟩
  · have same := fun bank => (Session.replace_eq s c bank).2
    exact ⟨.of_state (congrArg Machine.state (same _)) (congrArg Machine.waiting (same _))
        (congrArg Machine.changed (same _)) (congrArg Machine.todo (same _)),
      .inl (congrArg Machine.clipboard (same _))⟩

/-- Nor does the end of a transfer. A reply becomes an input, which a later budget takes. -/
theorem Session.complete_keeps (s : Session cfg σ μ ε ρ lim) (now : Instant) (id : TransferId)
    (terminal : Terminal) :
    Keeps s.machine (s.complete now id terminal).1.machine ∧
      ((s.complete now id terminal).1.machine.clipboard = s.machine.clipboard ∨
        (s.complete now id terminal).1.machine.clipboard = none) := by
  unfold Session.complete
  split
  · exact ⟨.of_state rfl,.inl rfl⟩
  rename_i idle
  split
  · exact ⟨.of_state rfl,.inl rfl⟩
  split
  · exact ⟨.of_state rfl,.inl rfl⟩
  split
  · exact ⟨s.drop_keeps _,.inr rfl⟩
  dsimp only
  unfold Session.settle
  split <;> first
    | exact ⟨.of_idle (by simpa using idle) rfl,.inr rfl⟩
    | exact ⟨s.drop_keeps _,.inr rfl⟩

/-- The last action of a budget changes no ledger and no event, and it never puts a privileged
command in the slot. -/
private theorem promote_keeps (s : Session cfg σ μ ε ρ lim) (out : Output μ ε) :
    Keeps s.machine (promote s out).1.machine ∧ (promote s out).2.events = out.events ∧
    ∀ o r token op, (promote s out).1.machine.clipboard = some (o,r) →
      r.request = .privileged token op → s.machine.clipboard = some (o,r) := by
  unfold promote
  split
  · exact ⟨.of_state rfl,rfl,fun _ _ _ _ h _ => h⟩
  split
  · exact ⟨.of_state rfl,rfl,fun _ _ _ _ h _ => h⟩
  rename_i c _
  split
  · exact ⟨forget_keeps _ c,rfl,fun _ _ _ _ h _ => (forget_same s.machine c).2.1.symm.trans h⟩
  · rename_i receipt ready
    split
    · exact ⟨.of_state rfl,rfl,fun _ _ _ _ h _ => h⟩
    · refine ⟨.of_state rfl,rfl,fun o r token op full ask => ?_⟩
      cases full
      simp only [available,bind,Option.bind_eq_some_iff] at ready
      obtain ⟨_,_,_,_,made⟩ := ready
      rcases Clipboard.Permissions.State.readSlot_class made with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;>
        contradiction

/-- The first part of a budget: one input, before any command. -/
def stageMachine (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : Machine σ μ ε ρ lim × Output μ ε :=
  match unpack? cfg m with
  | none => Restricted.stage (commands cfg) mode p m
  | some s =>
    let (next,out) := stageInput s p mode
    (next.machine,out)

/-- What one input did to the machine, for the ledgers. The window gets the ledger that the ordinary
runtime computes for this input, whatever the host reserved or refused for the clipboard. -/
structure Staged (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (part : Machine σ μ ε ρ lim × Output μ ε) : Prop where
  roster : part.1.state.roster = m.state.roster
  global : part.1.state.global = m.state.global
  slot : part.1.clipboard = m.clipboard
  idle : m.turn? = none → part.1.state = m.state ∧ part.2.events = []
  turn : ∀ o i w, m.turn? = some (o,i,w) →
    let incoming := Runtime.receiveInput p (m.single w) i
    ∃ updated, part.1.state.windows = m.state.windows.insert o updated ∧
      part.1.state.serial = updated.host.route.activation.issued ∧
      part.2.events = incoming.events.map (o,·) ∧
      updated.host.route.activation = incoming.state.route.activation

private theorem plain_staged (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : Staged p m (Restricted.stage cfg mode p m) := by
  unfold Restricted.stage
  cases todo : m.todo with
  | nil =>
    exact ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,fun o i w turn => by simp [Machine.turn?,todo] at turn⟩
  | cons x tail =>
    obtain ⟨o,i⟩ := x
    dsimp only
    cases found : m.state.windows[o]? with
    | none =>
      exact ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,fun _ _ _ turn => by simp [Machine.turn?,todo,found] at turn⟩
    | some w =>
      have cut := cutInput_spec cfg p (m.single w) i
      refine ⟨rfl,rfl,rfl,fun none => by simp [Machine.turn?,todo,found] at none,fun _ _ _ turn => ?_⟩
      simp only [Machine.turn?,todo,List.head?_cons,Option.bind_some,found,Option.map_some,
        Option.some.injEq,Prod.mk.injEq] at turn
      obtain ⟨rfl,rfl,rfl⟩ := turn
      exact ⟨_,rfl,rfl,congrArg (List.map (_,·)) cut.1,cut.2.1⟩

/-- Every budget starts so. -/
theorem stageMachine_staged (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : Staged p m (stageMachine cfg p m mode) := by
  unfold stageMachine
  split
  · exact plain_staged ..
  rename_i s found
  obtain ⟨rfl,_⟩ := pack_unpack found
  unfold stageInput
  dsimp only
  split
  · rename_i o raw tail todo
    split
    · exact plain_staged ..
    rename_i w found
    split
    · exact plain_staged ..
    refine ⟨rfl,rfl,rfl,fun none => by simp [Machine.turn?,todo,found] at none,fun _ _ _ turn => ?_⟩
    simp only [Machine.turn?,todo,List.head?_cons,Option.bind_some,found,Option.map_some,
      Option.some.injEq,Prod.mk.injEq] at turn
    obtain ⟨rfl,rfl,rfl⟩ := turn
    unfold route
    dsimp only
    refine ⟨_,rfl,rfl,?_,?_⟩
    · repeat' split
      all_goals rfl
    · repeat' split
      all_goals rfl
  · exact plain_staged ..

private theorem reads_out (incoming : Host.Output μ lim) :
    ((withoutReads incoming).writes : List (Cmd μ ε)) = incoming.writes := by
  simp only [withoutReads,Host.Output.writes]
  induction incoming.clips with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

/-- The first part of a scoped budget does with messages and commands what the class-only one does, and it
refuses a read that has no grant. -/
theorem stageMachine_took (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : History.Took mode p m (stageMachine cfg p m mode) := by
  unfold stageMachine
  split
  · exact stage_took ..
  rename_i s found
  obtain ⟨rfl,_⟩ := pack_unpack found
  unfold stageInput
  dsimp only
  split
  · rename_i o raw tail todo
    split
    · exact stage_took ..
    rename_i w found
    split
    · exact stage_took ..
    have turn : s.machine.turn? = some (o,.native raw,w) := by simp [Machine.turn?,todo,found]
    unfold route
    dsimp only
    -- The refusal is one more receipt behind those of the input.
    have refused {part : Machine σ μ ε ρ lim × Output μ ε} (h : History.Took mode p s.machine part) (cap : Capability)
        (read : cap = .fieldPaste ∨ cap = .clipboardRead) :
        History.Took mode p s.machine (part.1,refuse part.2 o cap) :=
      ⟨h.model,h.waiting,h.declared,h.cfg,h.slot,fun x mem => by
        simp only [refuse,Array.toList_push,List.mem_append,List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact h.refused x mem
        · exact ⟨cap,read,rfl⟩⟩
    have key (input : Host.Output μ lim) (first second : Bool)
        (writes : (input.writes : List (Cmd μ ε)) =
          (Runtime.receiveInput p (s.machine.single w) (.native raw)).writes) :
        let done := drainInput mode p {s.machine with todo := tail} o (.native raw) w input
        History.Took mode p s.machine (done.1,
          if first then refuse done.2 o .fieldPaste else if second then refuse done.2 o .clipboardRead else done.2) := by
      have plain := drained_took mode p s.machine tail o (.native raw) w turn input writes
      dsimp only
      split
      · exact refused plain _ (.inl rfl)
      split
      · exact refused plain _ (.inr rfl)
      · exact plain
    exact key _ _ _ (by split <;> exact reads_out _)
  · exact stage_took ..

-- What a paste asks for and what is read from the clipboard changes the ticket alone.
private theorem drained_same (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner)
    (e : HostInput μ ρ) (w : WindowState μ lim) (incoming input : Host.Output μ lim)
    (same : input = {incoming with state.route.pasting := input.state.route.pasting,clips := input.clips})
    (writes : (input.writes : List (Cmd μ ε)) = incoming.writes) :
    Keeps (drainInput mode p m o e w incoming).1 (drainInput mode p m o e w input).1 ∧
      (drainInput mode p m o e w input).2.processed = (drainInput mode p m o e w incoming).2.processed := by
  generalize input.state.route.pasting = ticket at same
  generalize input.clips = clips at same
  subst same
  have windows (q : Owner) : ((drainInput mode p m o e w {incoming with state.route.pasting := ticket,clips := clips}).1.state.windows[q]?).map unticketed =
      ((drainInput mode p m o e w incoming).1.state.windows[q]?).map unticketed := by
    unfold drainInput absorb
    simp only [writes,Std.HashMap.getElem?_insert]
    split <;> rfl
  have todo : (drainInput mode p m o e w {incoming with state.route.pasting := ticket,clips := clips}).1.todo =
      (drainInput mode p m o e w incoming).1.todo := rfl
  have messages : (Host.drain {incoming.state with route.pasting := ticket}).messages =
      (Host.drain incoming.state).messages := rfl
  have said : (drainInput mode p m o e w {incoming with state.route.pasting := ticket,clips := clips}).1.state.model =
        (drainInput mode p m o e w incoming).1.state.model ∧
      (drainInput mode p m o e w {incoming with state.route.pasting := ticket,clips := clips}).1.waiting =
        (drainInput mode p m o e w incoming).1.waiting := by
    have eq := drainInput_eq mode p m m.todo o e w
    dsimp only at eq
    rw [eq,eq]
    simp only [messages,writes,Machine.waiting,and_self]
  exact ⟨⟨rfl,rfl,rfl,windows,rfl,said.1,rfl,rfl,said.2,rfl,kept_of windows todo,id⟩,rfl⟩

private theorem stageMachine_same (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) :
    Keeps (Restricted.stage (commands cfg) mode p m).1 (stageMachine cfg p m mode).1 ∧
      (stageMachine cfg p m mode).2.processed = (Restricted.stage (commands cfg) mode p m).2.processed := by
  unfold stageMachine
  split
  · exact ⟨.of_state rfl,rfl⟩
  rename_i s found
  obtain ⟨rfl,_⟩ := pack_unpack found
  unfold stageInput
  dsimp only
  split
  · rename_i o raw tail todo
    split
    · exact ⟨.of_state rfl,rfl⟩
    rename_i w found
    split
    · exact ⟨.of_state rfl,rfl⟩
    rename_i allowed
    have none : deniedCut? (ρ := ρ) (commands cfg) (s.machine.single w) (.native raw) = none := by
      simpa using allowed
    have plain : Restricted.stage (commands cfg) mode p s.machine =
        drainInput mode p {s.machine with todo := tail} o (.native raw) w
          (Runtime.receiveInput p (s.machine.single w) (.native raw)) := by
      have same : cutInput (commands cfg) p (s.machine.single w) (.native raw) =
          Runtime.receiveInput p (s.machine.single w) (.native raw) := by
        unfold cutInput
        rw [none]
      unfold Restricted.stage
      simp only [todo,found,same]
    rw [plain]
    -- The scoped route drains the same input, with fewer clipboard reads.
    obtain ⟨input,eq,messages,same,writes⟩ : ∃ input : Host.Output μ lim,
        (Scoped.route s p mode {s.machine with todo := tail} o w raw).1.machine =
          (drainInput mode p {s.machine with todo := tail} o (.native raw) w input).1 ∧
        (Scoped.route s p mode {s.machine with todo := tail} o w raw).2.processed =
          (drainInput mode p {s.machine with todo := tail} o (.native raw) w input).2.processed ∧
        input = {Runtime.receiveInput p (s.machine.single w) (.native raw) with
          state.route.pasting := input.state.route.pasting,clips := input.clips} ∧
        (input.writes : List (Cmd μ ε)) =
          (Runtime.receiveInput p (s.machine.single w) (.native raw)).writes := by
      unfold Scoped.route
      refine ⟨_,rfl,?_,?_,?_⟩ <;> dsimp only
      · repeat' split
        all_goals rfl
      · split <;> rfl
      · split <;> exact reads_out _
    simp only [eq,messages]
    exact drained_same mode p _ o _ w _ input same writes
  · exact ⟨.of_state rfl,rfl⟩

/-- The input of a scoped budget leaves what the class-only budget leaves, up to the paste that the
host reserved or refused. So what is known of that budget holds here too. -/
theorem stageMachine_keeps (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) :
    Keeps (Restricted.stage (commands cfg) mode p m).1 (stageMachine cfg p m mode).1 := (stageMachine_same cfg p m mode).1

/-- The program gets the same messages. -/
theorem stageMachine_processed (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) :
    (stageMachine cfg p m mode).2.processed = (Restricted.stage (commands cfg) mode p m).2.processed :=
  (stageMachine_same cfg p m mode).2

/-- A budget is this first part, then the class-only commands and publication, then a last action
that changes no ledger. -/
theorem resumeMachine_budget (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) :
    let r := History.afterStage (some (commands cfg)) mode p (stageMachine cfg p m mode)
    let done := resumeMachine cfg p m mode
    Keeps r.1 done.1 ∧ done.2.events = r.2.events ∧
    ∀ o x token op, done.1.clipboard = some (o,x) → x.request = .privileged token op →
      r.1.clipboard = some (o,x) := by
  unfold resumeMachine stageMachine
  split
  · exact ⟨.of_state rfl,rfl,fun _ _ _ _ h _ => h⟩
  rename_i s _
  dsimp only
  rw [resume_eq]
  obtain ⟨same,events,slot⟩ :=
    promote_keeps {(stageInput s p mode).1 with machine := (drained s p mode).1} (drained s p mode).2
  exact ⟨same.trans (.of_state rfl),events,slot⟩

/-- What comes after its output tells the program nothing. -/
theorem resumeMachine_processed (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) : (resumeMachine cfg p m mode).2.processed =
      (History.afterStage (some (commands cfg)) mode p (stageMachine cfg p m mode)).2.processed := by
  have last (s : Session cfg σ μ ε ρ lim) (out : Output μ ε) : (promote s out).2.processed = out.processed := by
    unfold promote
    repeat' split
    all_goals rfl
  unfold resumeMachine stageMachine
  split
  · rfl
  dsimp only
  rw [resume_eq]
  exact last _ _

/-! ### No event of the display waits

`History.Calm` for a scoped session. The transfers and the scoped input keep it like the budgets of the other
runtimes. -/

open History (Calm)

private theorem Calm.empty {m : Machine σ μ ε ρ lim} (none_ : m.todo = []) : Calm m := by
  intro x mem; rw [none_] at mem; cases mem

/-- The first part of a scoped budget leaves no event. -/
theorem stageMachine_calm (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) (rest : Calm {m with todo := m.todo.tail}) : Calm (stageMachine cfg p m mode).1 := by
  unfold stageMachine
  split
  · exact History.stage_calm _ _ _ _ rest
  rename_i s found
  obtain ⟨rfl,_⟩ := pack_unpack found
  unfold stageInput
  dsimp only
  split
  · rename_i o raw tail todo
    split
    · exact History.stage_calm _ _ _ _ rest
    split
    · exact History.stage_calm _ _ _ _ rest
    rw [todo] at rest
    exact History.drainInput_calm _ _ _ _ _ _ _ rest
  · exact History.stage_calm _ _ _ _ rest

private theorem promote_calm (s : Session cfg σ μ ε ρ lim) (out : Output μ ε) (calm : Calm s.machine) :
    Calm (promote s out).1.machine := by
  unfold promote
  repeat' split
  all_goals first
    | exact calm
    | (rename_i c _ _ _; unfold Calm; rw [show ((cancel s c out).1.machine).todo = _ from (forget_same s.machine c).2.2]; exact calm)

/-- Nor does the whole budget. -/
theorem resumeMachine_calm (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) (rest : Calm {m with todo := m.todo.tail}) : Calm (resumeMachine cfg p m mode).1 := by
  have part := History.afterStage_calm (some (commands cfg)) mode p _ (stageMachine_calm cfg p m mode rest)
  unfold resumeMachine
  unfold stageMachine at part
  split
  · rename_i none_
    simp only [none_] at part
    exact part
  · rename_i s found
    simp only [found] at part
    dsimp only
    rw [resume_eq]
    exact promote_calm _ _ part

/-- The real start leaves none either. -/
theorem startMachine_calm {rc : Runtime.Config μ lim} {config : Config μ}
    (ok : startMachine cfg p rc config mode = .ok (m,out)) : Calm m := by
  simp only [startMachine,start,History.restricted_seed,bind,Except.bind,pure,Except.pure] at ok
  cases got : History.seed p rc true with
  | error => simp [got,Except.map] at ok
  | ok first =>
    simp only [got,Except.map] at ok
    cases ok
    have none_ := (History.seed_opened got).todo
    exact History.afterStage_calm (some (commands cfg)) mode p _
      (History.stage_calm _ _ _ first (Calm.empty (by simp only [none_,List.tail_nil])))

private theorem Session.drop_calm (s : Session cfg σ μ ε ρ lim) (c : Candidate) (calm : Calm s.machine) :
    Calm (s.drop c).machine := by
  unfold Calm
  rw [show (s.drop c).machine.todo = _ from (forget_same s.machine c).2.2]
  exact calm

/-- Giving up a transfer adds no event. -/
theorem Session.retire_calm (s : Session cfg σ μ ε ρ lim) (id : TransferId) (calm : Calm s.machine) :
    Calm (s.retire id).machine := by
  unfold Session.retire
  repeat' split
  all_goals first | exact calm | exact s.drop_calm _ calm

/-- Nor does the check of the command in the slot. -/
theorem Session.prepare_calm (s : Session cfg σ μ ε ρ lim) (now : Instant) (calm : Calm s.machine) :
    Calm (s.prepare now).1.machine := by
  simp only [Session.prepare,Id.run,pure]
  repeat' split
  all_goals exact calm

/-- Nor does the step that gives the command to the wire. -/
theorem Session.handoff_calm (ok : s.handoff now c attempt = (next,action)) (calm : Calm s.machine) :
    Calm next.machine := by
  unfold Session.handoff at ok
  split at ok
  · cases ok; exact calm
  split at ok
  · cases ok; exact s.drop_calm _ calm
  dsimp only at ok
  split at ok <;> cases ok
  · exact s.drop_calm _ calm
  · rw [(Session.replace_eq s c _).2]; exact calm

/-- The end of a transfer adds at most a message or a paste. -/
theorem Session.complete_calm (s : Session cfg σ μ ε ρ lim) (now : Instant) (id : TransferId)
    (terminal : Terminal) (calm : Calm s.machine) : Calm (s.complete now id terminal).1.machine := by
  unfold Session.complete
  split
  · exact calm
  split
  · exact calm
  split
  · exact calm
  split
  · exact s.drop_calm _ calm
  dsimp only
  unfold Session.settle
  split
  · intro x mem; cases List.mem_singleton.mp mem; exact fun _ no => nomatch no
  · intro x mem; cases List.mem_singleton.mp mem; exact fun _ no => nomatch no
  · exact Calm.empty rfl
  all_goals exact s.drop_calm _ calm

/-- An input is admitted first, and then its budget runs. The report is that of the budget, with the errors of the
admission in front. -/
theorem stepMachine_exact {input : Input μ ρ} (ok : stepMachine cfg p m input mode = .ok (t,out)) :
    m.busy = false ∧ ∃ u errors, accept m input = .ok (u,errors) ∧
      (resumeMachine cfg p u mode).1 = t ∧
      out = {(resumeMachine cfg p u mode).2 with
        errors := errors.toArray ++ (resumeMachine cfg p u mode).2.errors} := by
  cases found : unpack? cfg m with
  | none =>
    simp only [stepMachine,found] at ok
    have idle : m.busy = false := by
      cases busy : m.busy with
      | false => rfl
      | true =>
        simp only [Restricted.stepMachine,Restricted.step,busy,↓reduceIte,bind,Except.bind,
          throw,throwThe,MonadExceptOf.throw] at ok
        split at ok <;> try contradiction
        rename_i denied
        split at denied <;> contradiction
    obtain ⟨u,errors,a,got,_,eq,rfl⟩ := Restricted.stepMachine_resume ok
    have none : unpack? cfg u = none := by
      unfold unpack? at found ⊢
      rw [(accept_admitted got).scope,Option.map_eq_none_iff.mp found]; rfl
    refine ⟨idle,u,errors,got,?_⟩
    simp only [resumeMachine,none,eq,and_self]
  | some s =>
    obtain ⟨rfl,_⟩ := pack_unpack found
    simp only [stepMachine,found,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i done
    cases ok
    simp only [step,bind,Except.bind,pure,Except.pure] at done
    repeat (split at done <;> try contradiction)
    rename_i idle _ x got
    cases done
    obtain ⟨u,errors⟩ := x
    have here : unpack? cfg u = some {s with machine := u} := by
      obtain ⟨v,has,eq⟩ := Option.map_eq_some_iff.mp found
      unfold unpack?
      rw [(accept_admitted got).scope,has]
      rw [← eq]; rfl
    refine ⟨by simpa using idle,u,errors,got,?_⟩
    simp only [resumeMachine,here,and_self]

/-- `stepMachine_exact` for the events alone. -/
theorem stepMachine_budget {input : Input μ ρ} (ok : stepMachine cfg p m input mode = .ok (t,out)) :
    m.busy = false ∧ ∃ u errors, accept m input = .ok (u,errors) ∧
      (resumeMachine cfg p u mode).1 = t ∧ (resumeMachine cfg p u mode).2.events = out.events := by
  obtain ⟨idle,u,errors,got,next,report⟩ := stepMachine_exact ok
  exact ⟨idle,u,errors,got,next,by rw [report]⟩

/-- The launch is the first budget of the opened windows. -/
theorem startMachine_budget (ok : startMachine cfg p rc config mode = .ok (m,out)) :
    ∃ first, History.seed p rc true = .ok first ∧ Keeps (resumeMachine cfg p first mode).1 m ∧
      m.clipboard = (resumeMachine cfg p first mode).1.clipboard ∧
      out = (resumeMachine cfg p first mode).2 := by
  simp only [startMachine,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i begun
  cases ok
  obtain ⟨_,_,session,begun,same⟩ := start_history begun
  rw [History.restricted_seed] at begun
  cases found : History.seed p rc true with
  | error e => rw [found] at begun; contradiction
  | ok first =>
    rw [found] at begun
    have none : unpack? cfg first = none := by
      simp only [History.seed,bind,Except.bind,pure,Except.pure] at found
      repeat (split at found <;> try contradiction)
      cases found
      rfl
    have go : Restricted.resumeMachine (commands cfg) p first mode = (session.machine,_) :=
      congrArg (fun r => (r.1.machine,r.2)) (Except.ok.inj begun)
    refine ⟨first,rfl,?_⟩
    simp only [resumeMachine,none]
    rw [go]
    have state := congrArg Machine.state same
    have slot := congrArg Machine.clipboard same
    have waiting := congrArg Machine.waiting same
    have changed := congrArg Machine.changed same
    have todo := congrArg Machine.todo same
    exact ⟨.of_state state waiting changed todo,slot,rfl⟩

/-! ## The gesture behind a read -/

/-- The read that the host reserved or has under way, with the last instant at which it authorizes. An
ordinary or class-only machine has none. -/
def pendingRead (m : Machine σ μ ε ρ lim) : Option (Candidate × Instant) :=
  m.scope.bind (·.authority.pending)

/-- What the host decided about reads at launch: the mode, and the callback that it registered. -/
def readSettings (m : Machine σ μ ε ρ lim) : Option (Reads × Option (Recipient μ)) :=
  m.scope.map fun v => (v.reads,v.authority.registration)

/-- The serial that the next grant of a read gets. -/
def readCounter (m : Machine σ μ ε ρ lim) : Nat := (m.scope.map (·.authority.counter)).getD 0

/-- The decision of the host stands, and no read was granted. A grant may be gone. -/
structure Narrows (m n : Machine σ μ ε ρ lim) : Prop where
  settings : readSettings n = readSettings m
  pending : ∀ x, pendingRead n = some x → pendingRead m = some x
  counter : readCounter n = readCounter m

theorem Narrows.of_scope (same : t.scope = m.scope) : Narrows m t :=
  ⟨by simp only [readSettings,same],(fun _ h => by simpa only [pendingRead,same] using h),
    by simp only [readCounter,same]⟩

theorem Narrows.trans {u : Machine σ μ ε ρ lim} (a : Narrows m t) (b : Narrows t u) : Narrows m u :=
  ⟨b.settings.trans a.settings,fun x h => a.pending x (b.pending x h),b.counter.trans a.counter⟩

private theorem Session.replace_narrows {bank : Clipboard.Permissions.State μ lim}
    (keep : bank.registration = (s.bank c).registration ∧
      (∀ x, bank.pending = some x → (s.bank c).pending = some x) ∧ bank.counter = (s.bank c).counter) :
    Narrows s.pack (s.replaceBank c bank).pack := by
  unfold Session.bank at keep
  unfold Session.replaceBank
  split
  · exact ⟨rfl,(fun _ h => h),rfl⟩
  · rename_i id
    rw [id] at keep
    exact ⟨congrArg (fun r => some (s.config.reads,r)) keep.1,keep.2.1,keep.2.2⟩

private theorem Session.drop_narrows (s : Session cfg σ μ ε ρ lim) (c : Candidate) :
    Narrows s.pack (s.drop c).pack :=
  (Session.replace_narrows ((s.bank c).refuse_pending c.serial)).trans (.of_scope rfl)

/-- Giving up a transfer grants no read. -/
theorem Session.retire_narrows (s : Session cfg σ μ ε ρ lim) (id : TransferId) :
    Narrows s.pack (s.retire id).pack := by
  unfold Session.retire
  repeat' split
  all_goals first
    | exact ⟨rfl,(fun _ h => h),rfl⟩
    | exact s.drop_narrows _

/-- The read that was given up is gone. -/
theorem Session.retire_gone (held : s.current = some c) {serial : Nat} (read : identity c = .read serial)
    {d : Candidate} {deadline : Instant}
    (left : pendingRead (s.retire (identity c)).pack = some (d,deadline)) : d.serial ≠ serial := by
  have number : c.serial = serial := by
    unfold identity at read
    split at read <;> cases read
    all_goals rfl
  simp only [Session.retire,held,↓reduceIte] at left
  have left : ((s.bank c).refuse c.serial).pending = some (d,deadline) := by
    simp only [Session.drop,Session.replaceBank,read] at left
    exact left
  rw [← number]
  exact (s.bank c).refuse_gone c.serial left

/-- Giving up a transfer queues no input. -/
theorem Session.retire_todo (idle : s.machine.busy = false) (id : TransferId) :
    (s.retire id).machine.todo = [] := by
  have none : s.machine.todo = [] := by simpa [Machine.busy] using idle
  unfold Session.retire
  repeat' split
  all_goals first
    | exact none
    | exact (forget_same ..).2.2.trans none

/-- The check of the command in the slot leaves a grant that is there already. -/
theorem Session.prepare_held (held : s.current = some c) {choice : Selection}
    (done : s.prepare now = (next,choice)) (going : choice ≠ .idle) :
    next = s ∧ choice = .selected c ∧ s.machine.busy = false := by
  have full : s.machine.clipboard ≠ none := fun no => by simp [Session.current,no] at held
  simp only [Session.prepare,Id.run,pure] at done
  split at done
  · cases done; contradiction
  rename_i idle
  split at done
  · rw [held] at done
    cases done
    exact ⟨rfl,rfl,by simpa using idle⟩
  · rename_i no
    exact absurd (Option.eq_none_iff_forall_ne_some.mpr fun x h => no _ _ h) full

/-- Nor does the check of the command in the slot. -/
theorem Session.prepare_narrows (s : Session cfg σ μ ε ρ lim) (now : Instant) :
    Narrows s.pack (s.prepare now).1.pack := by
  simp only [Session.prepare,Id.run,pure]
  repeat' split
  all_goals exact ⟨rfl,(fun _ h => h),rfl⟩

/-- Nor does the step that gives the command to the wire. -/
theorem Session.handoff_narrows (ok : s.handoff now c attempt = (next,action)) :
    Narrows s.pack next.pack := by
  unfold Session.handoff at ok
  split at ok
  · cases ok; exact ⟨rfl,(fun _ h => h),rfl⟩
  split at ok
  · cases ok; exact s.drop_narrows _
  generalize result : Clipboard.Permissions.State.handoffInput .. = pair at ok
  obtain ⟨bank,act⟩ := pair
  have keep := Clipboard.Permissions.State.handoff_pending result
  cases act <;> cases ok
  all_goals first
    | exact s.drop_narrows _
    | exact Session.replace_narrows keep

/-- Nor does the end of a transfer. -/
theorem Session.complete_narrows (s : Session cfg σ μ ε ρ lim) (now : Instant) (id : TransferId)
    (terminal : Terminal) : Narrows s.pack (s.complete now id terminal).1.pack := by
  unfold Session.complete
  split
  · exact ⟨rfl,(fun _ h => h),rfl⟩
  split
  · exact ⟨rfl,(fun _ h => h),rfl⟩
  rename_i c _
  split
  · exact ⟨rfl,(fun _ h => h),rfl⟩
  split
  · exact s.drop_narrows _
  rename_i w _
  have keep := (s.bank c).refuse_pending c.serial
  dsimp only
  cases result : (s.bank c).complete ((s.atTime c.target.window now).live (s.machine.single w))
    (s.machine.single w).dispatchHost.route c.serial terminal
  rename_i bank answer
  have same : bank = (s.bank c).refuse c.serial := (congrArg Prod.fst result).symm
  subst same
  unfold Session.settle
  split <;> first
    | exact s.drop_narrows _
    | (rename_i eq; cases eq; exact (Session.replace_narrows keep).trans (.of_scope rfl))

private theorem promote_narrows (s : Session cfg σ μ ε ρ lim) (out : Output μ ε) :
    Narrows s.pack (promote s out).1.pack := by
  unfold promote
  repeat' split
  all_goals first
    | exact ⟨rfl,(fun _ h => h),rfl⟩
    | skip
  rename_i c _ _ _
  have keep := s.authority.refuse_pending c.serial
  exact ⟨congrArg (fun r => some (s.config.reads,r)) keep.1,keep.2.1,keep.2.2⟩

/-- Where a read can come from. A budget keeps the grant that there was, or there was none and its
input is the paste key of the window that the new grant names (`Asks`). The grant ends one activation
window after the time that the host had then. Its serial is the next one, which no grant had. -/
theorem resumeMachine_reads (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) :
    let n := (resumeMachine cfg p m mode).1
    readSettings n = readSettings m ∧ readCounter m ≤ readCounter n ∧
    ∀ c deadline, pendingRead n = some (c,deadline) →
      pendingRead m = some (c,deadline) ∨
      pendingRead m = none ∧ (c.serial = readCounter m ∧ c.serial < readCounter n) ∧ ∃ raw w reads recipient, readSettings m = some (reads,recipient) ∧
        m.turn? = some (c.target.window,.native raw,w) ∧
        m.state.roster.live c.target.window = true ∧
        deadline = max w.host.clock.now w.host.route.activation.now + lim.activationWindow ∧
        Asks reads recipient w.host.route
          (Runtime.receiveInput p (m.single w) (.native raw)).events c := by
  unfold resumeMachine
  split
  · have same := (History.resume_scope p m mode).2 (commands cfg)
    exact ⟨(Narrows.of_scope same).settings,Nat.le_of_eq (Narrows.of_scope same).counter.symm,fun c d h => .inl ((Narrows.of_scope same).pending _ h)⟩
  rename_i s found
  obtain ⟨here,packed⟩ := pack_unpack found
  have settings : readSettings m = some (s.config.reads,s.authority.registration) := by
    rw [← packed]; rfl
  have pending : pendingRead m = s.authority.pending := by rw [← packed]; rfl
  have counter : readCounter m = s.authority.counter := by rw [← packed]; rfl
  dsimp only
  -- After the input nothing grants a read.
  suffices staged : (stageInput s p mode).1.config = s.config ∧
      (stageInput s p mode).1.authority.registration = s.authority.registration ∧
      s.authority.counter ≤ (stageInput s p mode).1.authority.counter ∧
      ∀ c deadline, (stageInput s p mode).1.authority.pending = some (c,deadline) →
        s.authority.pending = some (c,deadline) ∨
        s.authority.pending = none ∧ (c.serial = s.authority.counter ∧
          c.serial < (stageInput s p mode).1.authority.counter) ∧ ∃ raw w, m.turn? = some (c.target.window,.native raw,w) ∧
          m.state.roster.live c.target.window = true ∧
          deadline = max w.host.clock.now w.host.route.activation.now + lim.activationWindow ∧
          Asks s.config.reads s.authority.registration w.host.route
            (Runtime.receiveInput p (m.single w) (.native raw)).events c by
    obtain ⟨config,callback,count,source⟩ := staged
    unfold resume
    dsimp only
    have last := fun (x : Machine σ μ ε ρ lim) (out : Output μ ε) =>
      promote_narrows (cfg := cfg) {(stageInput s p mode).1 with machine := x} out
    refine ⟨(last _ _).settings.trans ?_,by rw [(last _ _).counter,counter]; exact count,fun c d h => ?_⟩
    · rw [settings,← config,← callback]; rfl
    · rw [pending,settings,(last _ _).counter,counter]
      rcases source c d ((last _ _).pending _ h) with old | ⟨free,new,raw,w,rest⟩
      · exact .inl old
      · exact .inr ⟨free,new,raw,w,_,_,rfl,rest⟩
  unfold stageInput
  dsimp only
  split
  · rename_i o raw tail todo
    split
    · exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ h => .inl h⟩
    rename_i w stored
    split
    · exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ h => .inl h⟩
    unfold route
    dsimp only
    cases made : (s.authority.receiveNative (s.context o
        (({s.machine with todo := tail} : Machine σ μ ε ρ lim).single w).host.clock.now) p
        (({s.machine with todo := tail} : Machine σ μ ε ρ lim).single w) raw).2 with
    | none => exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ h => .inl h⟩
    | some x =>
      obtain ⟨bank,c⟩ := x
      obtain ⟨free,full,callback,target,live,asks,serial,more⟩ :=
        Clipboard.Permissions.State.receiveNative_asks made
      have grown : s.authority.counter < bank.counter := by omega
      refine ⟨rfl,callback,Nat.le_of_lt grown,fun d deadline h => ?_⟩
      cases Option.some.inj (full.symm.trans h)
      refine .inr ⟨free,⟨serial,Nat.lt_of_le_of_lt (Nat.le_of_eq serial) grown⟩,raw,w,?_⟩
      have window : c.target.window = o := congrArg Target.window target
      subst here
      refine ⟨?_,live,rfl,asks⟩
      rw [window]
      simp only [Machine.turn?,todo,List.head?_cons,Option.bind_some,stored,Option.map_some]
  · exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ h => .inl h⟩

/-- A launch grants nothing, and it fixes the decision of the host. -/
theorem startMachine_reads (ok : startMachine cfg p rc config mode = .ok (m,out)) :
    pendingRead m = none ∧ readSettings m = some (config.reads,config.recipient) := by
  simp only [startMachine,start,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i first
  repeat (split at first <;> try contradiction)
  cases first
  cases ok
  exact ⟨rfl,rfl⟩

/-- A read in the slot is the pending one. -/
theorem Session.Holds.read (h : s.Holds c) {serial : Nat} (kind : identity c = .read serial) :
    c.serial = serial ∧ ∃ deadline, pendingRead s.pack = some (c,deadline) := by
  have bank := h.bank
  simp only [Session.bank,kind] at bank
  refine ⟨?_,Clipboard.Permissions.State.holds_pending bank⟩
  unfold identity at kind
  split at kind <;> cases kind
  all_goals rfl

/-- An authorized read is the pending one, not after its deadline. Its class is in the profile. -/
theorem Session.Authorized.read (h : s.Authorized now c) {serial : Nat}
    (kind : identity c = .read serial) :
    ∃ deadline, pendingRead s.pack = some (c,deadline) ∧ now ≤ deadline ∧
      s.machine.state.roster.live c.target.window = true ∧
      ((∃ q, c.operation = .field q ∧ Capability.fieldPaste ∈ cfg.policy.grants) ∨
       ∃ r, c.operation = .application r ∧ Capability.clipboardRead ∈ cfg.policy.grants) := by
  obtain ⟨_,_,_,w,_,_,_,_,check,_,live,permits,_⟩ := h
  simp only [Session.bank,kind] at check
  obtain ⟨deadline,held,time⟩ := Clipboard.Permissions.State.check_pending check
  refine ⟨deadline,held,?_,live,?_⟩
  · refine Nat.le_trans ?_ time
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  · have granted {cap : Capability} (ok : (cfg.policy.check cap).isOk = true) :
        cap ∈ cfg.policy.grants := by
      unfold Capability.Policy.check at ok
      split at ok
      · assumption
      · contradiction
    cases op : c.operation with
    | write => simp [identity,op] at kind
    | field q =>
      rw [op] at permits
      simp only [Context.permits,Bool.and_eq_true] at permits
      exact .inl ⟨q,rfl,granted permits.2⟩
    | application r =>
      rw [op] at permits
      simp only [Context.permits,Bool.and_eq_true] at permits
      exact .inr ⟨r,rfl,granted permits.2⟩

section

open Clipboard.Permissions
variable {cfg : Profile} {s next : Session cfg σ μ ε ρ lim} {c : Candidate}

private theorem forget_tidy {m : Machine σ μ ε ρ lim} (h : m.Tidy) (c : Candidate) : (forget m c).Tidy := by
  unfold forget
  repeat' split
  all_goals first | exact h | skip
  rename_i w _ found _
  have own := h.stored _ w found
  refine h.other
    (h.stored.insert ⟨own.tree,own.front,own.capture,own.transitions,own.animation,own.corrections,own.layers⟩)
    ⟨h.listed.declared,h.listed.roster,Nat.le_trans (History.size_of_maps (fun x : WindowState μ lim => x.cfg.host) ?_)
      h.listed.windows,h.listed.todo,h.listed.added,h.listed.reopen,h.listed.pointed⟩ (.inl rfl) rfl rfl rfl
  intro o
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i same
    rw [← eq_of_beq same,found]
    rfl
  · rfl

private theorem Session.drop_tidy (h : s.machine.Tidy) (c : Candidate) : (s.drop c).machine.Tidy :=
  (forget_tidy h c).freed

/-- The input of a scoped budget. -/
private theorem stageMachine_tidy (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) (h : m.Tidy) :
    let part := (stageMachine cfg p m mode).1
    part.state.Stored ∧ part.Listed ∧ SlotFits lim part.clipboard ∧ (part.pastes.map (·.1)).Nodup ∧
      History.Calm part ∧ part.pastes.length ≤ lim.children + 1 := by
  have plain (m : Machine σ μ ε ρ lim) (h : m.Tidy) :
      let part := (Restricted.stage (commands cfg) mode p m).1
      part.state.Stored ∧ part.Listed ∧ SlotFits lim part.clipboard ∧ (part.pastes.map (·.1)).Nodup ∧
        History.Calm part ∧ part.pastes.length ≤ lim.children + 1 :=
    ⟨(stage_stored mode p m h.stored).2 _,History.stage_listed (some (commands cfg)) mode p m h.listed,
      History.stage_slotted (some (commands cfg)) p mode m ▸ h.slot,
      History.stage_asking (some (commands cfg)) p mode m ▸ History.asking_apart p m h.pastes,
      History.stage_calm (commands cfg) mode p m h.calm,
      History.stage_asking (some (commands cfg)) p mode m ▸ History.asking_few p h⟩
  dsimp only at plain ⊢
  unfold stageMachine
  split
  · exact plain m h
  rename_i s found
  obtain ⟨rfl,_⟩ := pack_unpack found
  unfold stageInput
  dsimp only
  split
  · rename_i o raw tail todo
    split
    · exact plain _ h
    rename_i w stored
    split
    · exact plain _ h
    unfold Scoped.route
    dsimp only
    exact ⟨drainInput_stored mode p {s.machine with todo := tail} o _ w _ h.stored (h.stored o w stored),
      History.drainInput_listed mode p s.machine o _ tail w _ todo stored h.listed,h.slot,
      History.queue_apart o _ h.pastes,History.drainInput_calm _ _ _ _ _ _ _ (by
        have calm := h.calm; rw [todo] at calm; exact calm),
      Nat.le_trans (History.queue_few ..) (Nat.succ_le_succ (h.room.2 fun calm =>
        calm (o,.native raw) (by rw [todo]; exact List.mem_cons_self) raw rfl))⟩
  · exact plain _ h

private theorem available_small {r : Commands.Receipt μ ε} (ok : available s c = some r) :
    Commands.bytes r.command = 0 := by
  simp only [available,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,made⟩ := ok
  simp only [Clipboard.Permissions.State.readSlot,bind,Option.bind_eq_some_iff] at made
  obtain ⟨_,_,_,_,made⟩ := made
  split at made <;> cases made <;> rfl

private theorem promote_tidy (s : Session cfg σ μ ε ρ lim) (out : Output μ ε) (h : s.machine.Tidy) :
    (promote s out).1.machine.Tidy := by
  unfold promote
  split
  · exact h
  split
  · exact h
  split
  · exact forget_tidy h _
  split
  · exact h
  · rename_i r made _
    refine ⟨h.stored,⟨h.listed.declared,h.listed.roster,h.listed.windows,h.listed.todo,h.listed.added,
      h.listed.reopen,h.listed.pointed⟩,fun x held => ?_,h.pastes,h.present,h.calm,h.room⟩
    cases held
    rw [available_small made]
    exact Nat.zero_le _

/-- The packed session keeps the same. -/
theorem Session.pack_tidy (h : s.machine.Tidy) : s.pack.Tidy :=
  h.other h.stored ⟨h.listed.declared,h.listed.roster,h.listed.windows,h.listed.todo,h.listed.added,
    h.listed.reopen,h.listed.pointed⟩ (.inl rfl) rfl rfl rfl

/-- The session in a machine keeps the same. -/
theorem Session.unpack_tidy {m : Machine σ μ ε ρ lim} (found : unpack? cfg m = some s) (h : m.Tidy) :
    s.machine.Tidy := by
  rw [← (pack_unpack found).1] at h
  exact h.other h.stored ⟨h.listed.declared,h.listed.roster,h.listed.windows,h.listed.todo,h.listed.added,
    h.listed.reopen,h.listed.pointed⟩ (.inl rfl) rfl rfl rfl

/-- A whole scoped budget. -/
theorem resumeMachine_tidy (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) (h : m.Tidy) : (resumeMachine cfg p m mode).1.Tidy := by
  obtain ⟨stored,listed,slot,apart,calm,few⟩ := stageMachine_tidy cfg p m mode h
  have part := History.afterStage_tidy (some (commands cfg)) mode p _ stored listed slot apart calm few
  unfold resumeMachine
  unfold stageMachine at part
  split
  · rename_i none_
    simp only [none_] at part
    exact part
  · rename_i s found
    simp only [found] at part
    dsimp only
    rw [resume_eq]
    exact Session.pack_tidy (promote_tidy (cfg := cfg) {(stageInput s p mode).1 with machine := (drained s p mode).1}
      (drained s p mode).2 part)

/-- The start of a scoped application. -/
theorem startMachine_tidy {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim} {config : Config μ}
    {mode : Runtime.Mode μ} {m : Machine σ μ ε ρ lim} {out : Output μ ε}
    (ok : startMachine cfg p rc config mode = .ok (m,out)) : m.Tidy := by
  simp only [startMachine,start,History.restricted_seed,bind,Except.bind,pure,Except.pure] at ok
  cases got : History.seed p rc true with
  | error => simp [got,Except.map] at ok
  | ok first =>
    simp only [got,Except.map] at ok
    cases ok
    have done := History.budget_tidy (some (commands cfg)) mode p first (History.seed_tidy got)
    have same : (Restricted.resume p {machine := first} mode).1.machine =
        (History.afterStage (some (commands cfg)) mode p (Restricted.stage (commands cfg) mode p first)).1 := rfl
    refine Session.pack_tidy ?_
    rw [same]
    exact done

/-- Giving up a transfer. -/
theorem Session.retire_tidy (h : s.machine.Tidy) (id : TransferId) : (s.retire id).machine.Tidy := by
  unfold Session.retire
  repeat' split
  all_goals first | exact h | exact Session.drop_tidy h _

/-- The check of the command in the slot. -/
theorem Session.prepare_tidy (h : s.machine.Tidy) (now : Instant) : (s.prepare now).1.machine.Tidy := by
  simp only [Session.prepare,Id.run,pure]
  repeat' split
  all_goals first | exact h | exact h.freed

/-- The handoff to the transport. -/
theorem Session.handoff_tidy {now : Instant} {attempt : Attempt} {action : Action}
    (ok : s.handoff now c attempt = (next,action)) (h : s.machine.Tidy) : next.machine.Tidy := by
  unfold Session.handoff at ok
  split at ok
  · cases ok; exact h
  split at ok
  · cases ok; exact Session.drop_tidy h _
  dsimp only at ok
  split at ok <;> cases ok
  · exact Session.drop_tidy h _
  · rw [(Session.replace_eq s c _).2]; exact h

/-- The end of a transfer. -/
theorem Session.complete_tidy {now : Instant} {id : TransferId} {terminal : Terminal} {reply : Reply}
    (done : s.complete now id terminal = (next,reply)) (h : s.machine.Tidy) : next.machine.Tidy := by
  have eq : next = (s.complete now id terminal).1 := by rw [done]
  rw [eq]
  clear done eq
  unfold Session.complete
  split
  · exact h
  rename_i idle
  split
  · exact h
  split
  · exact h
  split
  · exact Session.drop_tidy h _
  dsimp only
  unfold Session.settle
  split
  · exact h.freed.queued _ (fun _ no => nomatch no)
  · exact h.freed.queued _ (fun _ no => nomatch no)
  · refine ⟨h.stored,⟨h.listed.declared,h.listed.roster,h.listed.windows,Nat.zero_le _,h.listed.added,
      h.listed.reopen,h.listed.pointed⟩,(fun _ held => nomatch held),h.pastes,fun _ => h.present ?_,
      (fun _ mem => nomatch mem),h.room.1,fun no => (no fun _ mem => nomatch mem).elim⟩
    simpa using idle
  all_goals exact Session.drop_tidy h _


end

end Restricted.Scoped

/-! ## What a publication leaves besides the windows (review/PLAN.md §4b.turn) -/

namespace History

/-- Where the inputs come from that wait after a publication. -/
def Leftover (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (x : Owner × HostInput μ ρ) : Prop :=
  x.2 = .pump ∨
  (∃ y ∈ (selection p m).2.2.1.toList, x = (y.1.owner,.retry (paint mode (selection p m).2.2.2.isSome
    (m.changed && (selection p m).2.2.2.isNone) (windowSubs · (publicationSubs p m (selection p m).2.1 (selection p m).2.2.2)) y).retry)) ∨
  ∃ w, m.state.windows[x.1]? = some w ∧ x.2 = .retry (Runtime.shutdown w).retry

private theorem again_posted {o : Owner} {post : Runtime.Publication Unit μ lim} {x : Owner × HostInput μ ρ}
    (mem : x ∈ (again o post).toList) : x.2 = .pump ∨ x = (o,.retry post.retry) := by
  unfold again at mem
  repeat' split at mem
  all_goals first
    | (cases List.mem_singleton.mp mem; exact .inr rfl)
    | (cases List.mem_singleton.mp mem; exact .inl rfl)
    | cases mem

/-- **What a publication leaves besides the windows.** Each input that waits is a messageless one or brings back what a
published or a closed window could not place. If no command waited, none waits. The subscriptions stay or are the ones of the
publication, and the timers of the application send nothing new otherwise. The application gets no message. -/
theorem publication_leaves (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (a : Output μ ε) (busy : publicationIdle m = false) :
    let next := (publication profile mode p m a).1
    (∀ x ∈ next.todo, Leftover mode p m x) ∧ (m.waiting = [] → next.waiting = []) ∧
      (next.state.subscriptions = m.state.subscriptions ∨
        next.state.subscriptions = publicationSubs p m (selection p m).2.1 (selection p m).2.2.2) ∧
      (∀ (P : Handlers μ → Prop) (Q : μ → Prop), m.state.global.Every P Q →
        (∀ x ∈ publicationSubs p m (selection p m).2.1 (selection p m).2.2.2, x.Gives Q) → next.state.global.Every P Q) ∧
      next.state.declared = (selection p m).1 ∧ next.state.model = m.state.model ∧
      next.state.global.queue = m.state.global.queue := by
  intro next
  have flushed (n : Machine σ μ ε ρ lim) (b : Output μ ε) : (flushCommands profile n b).1.state.subscriptions =
      n.state.subscriptions ∧ (n.waiting = [] → (flushCommands profile n b).1.waiting = []) ∧
        (flushCommands profile n b).1.state.global = n.state.global ∧
        (flushCommands profile n b).1.state.declared = n.state.declared ∧
        (flushCommands profile n b).1.state.model = n.state.model := by
    cases profile with
    | none =>
      dsimp only [flushCommands]
      rw [flush_eq]
      obtain ⟨_,_,ran,_⟩ := issueAll_ran n.serializeClipboard ⟨n.state,n.clipboard,b⟩ n.waiting
      refine ⟨ran.subs,fun none_ => ?_,ran.global,ran.declared,ran.model⟩
      rw [none_]; rfl
    | some cfg =>
      dsimp only [flushCommands]
      rw [Restricted.checkedFlush_eq]
      obtain ⟨_,_,_,ran,_⟩ := Restricted.issue_ran cfg.policy n.serializeClipboard ⟨n.state,n.clipboard,b⟩ n.waiting
      refine ⟨ran.subs,fun none_ => ?_,ran.global,ran.declared,ran.model⟩
      rw [none_]; rfl
  have gone (os : List Owner) (b : Posting μ ε ρ lim) (h : ∀ x ∈ b.todo, Leftover mode p m x) :
      ∀ x ∈ (os.foldl (Posting.remove m.state.windows) b).todo, Leftover mode p m x := by
    induction os generalizing b with
    | nil => exact h
    | cons o os ih =>
      refine ih _ ?_
      unfold Posting.remove
      split
      · exact h
      · rename_i w there
        have : ∀ x ∈ (b.add o (Runtime.shutdown w)).todo, Leftover mode p m x := by
          intro x mem
          rcases List.mem_append.mp mem with mem | mem
          · rcases again_posted mem with pump | rfl
            · exact .inl pump
            · exact .inr (.inr ⟨w,there,rfl⟩)
          · exact h x mem
        dsimp only
        split <;> exact this
  have shown (xs : List (Slot μ × WindowState μ lim)) (own : ∀ y ∈ xs, y ∈ (selection p m).2.2.1.toList)
      (b : Posting μ ε ρ lim) (h : ∀ x ∈ b.todo, Leftover mode p m x) :
      ∀ x ∈ (xs.foldl (Posting.show mode (selection p m).2.2.2.isSome (m.changed && (selection p m).2.2.2.isNone)
        (windowSubs · (publicationSubs p m (selection p m).2.1 (selection p m).2.2.2))) b).todo, Leftover mode p m x := by
    induction xs generalizing b with
    | nil => exact h
    | cons y xs ih =>
      refine ih (fun z mem => own z (.tail _ mem)) _ ?_
      have : ∀ x ∈ (b.add y.1.owner (paint mode (selection p m).2.2.2.isSome (m.changed && (selection p m).2.2.2.isNone)
          (windowSubs · (publicationSubs p m (selection p m).2.1 (selection p m).2.2.2)) y)).todo, Leftover mode p m x := by
        intro x mem
        rcases List.mem_append.mp mem with mem | mem
        · rcases again_posted mem with pump | rfl
          · exact .inl pump
          · exact .inr (.inl ⟨y,own y (.head _),rfl⟩)
        · exact h x mem
      unfold Posting.show
      dsimp only
      split <;> exact this
  have all (out : Output μ ε) := shown _ (fun _ mem => mem) _ (gone (selection p m).2.1.removed {out} (by simp))
  simp only [Array.foldl_toList] at all
  unfold publicationIdle at busy
  revert next
  unfold publication
  rw [busy]
  simp only [Bool.false_eq_true,↓reduceIte]
  unfold publishWith
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  unfold publicationSubs selection at all ⊢
  generalize decide p m = r at all ⊢
  obtain ⟨ws,delta,slots,failed⟩ := r
  dsimp only at all ⊢
  generalize (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
    if (m.changed && failed.isNone || !m.added.isEmpty) = true then
      Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
    else m.state.subscriptions) = subs at all ⊢
  generalize hb : (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) ||
    !m.added.isEmpty) = true then register m.state subs else (m.state,[])) = base
  have heard : base.1.subscriptions = m.state.subscriptions ∨ base.1.subscriptions = subs := by
    rw [← hb]
    split
    · exact .inr rfl
    · exact .inl rfl
  have timers : ∀ (P : Handlers μ → Prop) (Q : μ → Prop), m.state.global.Every P Q → (∀ x ∈ subs, x.Gives Q) →
      base.1.global.Every P Q := by
    intro P Q every gives
    rw [← hb]
    split
    · exact register_every (P := fun _ => P) (Q := fun _ => Q) (fun _ => every) (fun x mem _ => gives x mem) ⟨.main,0⟩
    · exact every
  have model : base.1.model = m.state.model := by rw [← hb]; split <;> rfl
  have queue : base.1.global.queue = m.state.global.queue := by
    rw [← hb]
    split
    · unfold register; dsimp only; split <;> rfl
    · rfl
  obtain ⟨base,errs⟩ := base
  dsimp only at heard timers model queue ⊢
  generalize ({a with
    removed := if m.added.isEmpty then delta.removed else []
    added := m.added.filter delta.state.live ++ delta.added
    errors := a.errors ++ (failed.toList ++ errs).toArray} : Output μ ε) = out
  have all := all out
  generalize Array.foldl _ _ _ = done at all ⊢
  have todo : ∀ x ∈ done.todo.reverse, Leftover mode p m x := fun x mem => all x (List.mem_reverse.mp mem)
  split
  · split
    · exact ⟨todo,id,heard,timers,rfl,model,queue⟩
    split
    · exact ⟨fun x mem => by cases List.mem_singleton.mp mem; exact .inl rfl,id,heard,timers,rfl,model,queue⟩
    · refine ⟨fun x mem => todo x (by rw [flush_todo] at mem; exact mem),fun none_ => (flushed _ _).2.1 none_,?_,?_,(flushed _ _).2.2.2.1,
        (flushed _ _).2.2.2.2.trans model,(congrArg (·.queue) (flushed _ _).2.2.1).trans queue⟩
      · rw [(flushed _ _).1]
        exact heard
      · rw [(flushed _ _).2.2.1]
        exact timers
  · exact ⟨todo,id,heard,timers,rfl,model,queue⟩

/-- A window that was never drawn hears nothing, keeps nothing and has no messages. -/
def Unused (host : Host.Config μ lim) (w : WindowState μ lim) : Prop :=
  w.subscriptions = [] ∧ w.host.queue.items = #[] ∧ w.host.route.root = none ∧ w.cfg.host = host ∧
    ∀ (P : Handlers μ → Prop) (Q : μ → Prop), host.routing.Gives Q → Runtime.State.Every P Q w

/-- A selected window is the stored one, or a new one at an address that had none. -/
theorem selection_unused (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    ∀ x ∈ (selection p m).2.2.1.toList, m.state.windows[x.1.owner]? = some x.2 ∨
      (m.state.windows[x.1.owner]? = none ∧ Unused m.state.cfg.host x.2) :=
  decide_all p m
    (fun o w => m.state.windows[o]? = some w ∨ (m.state.windows[o]? = none ∧ Unused m.state.cfg.host w))
    (fun _ _ same miss => .inr ⟨miss,rfl,rfl,rfl,same,fun P Q given =>
      aged_every (P := fun _ => P) (Q := fun _ => Q) (o := ⟨.main,0⟩)
        (fresh_every (P := fun _ => P) (Q := fun _ => Q) (o := ⟨.main,0⟩) (same ▸ given) _ _) _⟩) (fun _ _ hit => .inl hit)

/-- So is every window of a launch before its first budget. -/
theorem seed_unused {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
    (ok : seed p cfg serialize = .ok m) :
    m.state.subscriptions = [] ∧ m.state.global.queue.items = #[] ∧ ∀ (o : Owner) w, m.state.windows[o]? = some w → Unused cfg.host w := by
  simp only [seed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i windows success
  cases ok
  exact ⟨rfl,rfl,openAll_fresh _ _ _ _ success (Unused cfg.host) (fun _ same => ⟨rfl,rfl,rfl,same,fun P Q given =>
    fresh_every (P := fun _ => P) (Q := fun _ => Q) (o := ⟨.main,0⟩) (same ▸ given) _ _⟩) (by simp)⟩

/-- Only a request to open a window again looks at the declaration. -/
theorem accept_declared {m t : Machine σ μ ε ρ lim} {input : Input μ ρ} {errors : List Error}
    (ok : accept m input = .ok (t,errors)) (ws : WindowSet μ) :
    (∃ key, input = .reopen key ∧ t = {m with reopen := [key]}) ∨
      accept {m with state.declared := ws} input = .ok ({t with state.declared := ws},errors) := by
  simp only [accept,bind,Except.bind,pure,Except.pure] at ok ⊢
  split at ok <;> try contradiction
  have aim (o : Owner) (e : HostInput μ ρ) : target {m with state.declared := ws} o e =
      (target m o e).map fun t => {t with state.declared := ws} := by
    unfold target; dsimp only; split <;> rfl
  cases input with
  | reopen key =>
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    exact .inl ⟨key,rfl,rfl⟩
  | assist o a =>
    cases ok
    refine .inr ?_
    have same : assist {m with state.declared := ws} o a = {assist m o a with state.declared := ws} := by
      have reply : assistReply {m with state.declared := ws} o a = assistReply m o a := rfl
      unfold assist
      rw [reply]
      split <;> rfl
    exact congrArg (fun t => Except.ok (t,[])) same
  | clock | appearance | pump | quit => cases ok; exact .inr rfl
  | pasted o ticket text =>
    refine .inr ?_
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    rename_i free
    rw [ite_eq_right free,aim]
    cases same : target m o (.pasted ticket text) <;> rw [same] at ok <;> cases ok
    rfl
  | _ =>
    refine .inr ?_
    dsimp only at ok ⊢
    rw [aim]
    generalize target m _ _ = r at ok ⊢
    cases r <;> cases ok
    rfl

/-- If no command waits, their turn changes nothing. -/
theorem flush_idle (profile : Option Restricted.Profile) {m : Machine σ μ ε ρ lim} (a : Output μ ε) (none_ : m.waiting = []) :
    flushCommands profile m a = ({m with pending := [],staged := [],weight := ⟨_,rfl⟩},a) := by
  cases profile with
  | none =>
    dsimp only [flushCommands]
    rw [flush_eq,none_]
    rfl
  | some cfg =>
    dsimp only [flushCommands]
    rw [Restricted.checkedFlush_eq,none_]
    rfl

/-- Each selected window has its own owner, with the key of its declaration. -/
theorem selection_apart (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    ((selection p m).2.2.1.toList.map (·.1.owner)).Nodup ∧
      ∀ x ∈ (selection p m).2.2.1.toList, x.1.window.key = x.1.owner.key :=
  ⟨(decide_spec p m).1,fun x mem => ((decide_spec p m).2.1 x mem).2⟩

/-- What an open window answers to an action of assistive technology: the view that is asked, its message or its request for the
keyboard, and the animation. -/
def answer (w : WindowState μ lim) (a : Assist) : Option (Lifecycle.Owner × A11y.Reply μ × Option Animation) :=
  if w.closing || w.closed then none else
  w.host.route.root.bind fun root =>
    let token := Lifecycle.Owner.mk a.expected.id a.birth
    if Lifecycle.owner? w.host.route.session token.id == some token then
      ((A11y.nodes root).find? (·.id == token.id)).bind fun node =>
        if A11y.describe w.host.route.focus w.accessibilityPolicy node == a.expected then
          (A11y.performTransaction root token.id a.request w.accessibilityPolicy).toOption.map (token,·)
        else none
    else none

/-- **What an action of assistive technology does to the machine**, by the answer of the window. -/
theorem accept_answer (m : Machine σ μ ε ρ lim) (o : Owner) (a : Assist) :
    accept m (.assist o a) = match m.state.roster.owners.head? with
      | none => .error (.notFound "application has exited")
      | some _ => .ok (match m.state.windows[o]?.filter (fun _ => !m.state.stopping && m.state.roster.live o) with
        | none => m
        | some w => match answer w a with
          | none => m
          | some (token,.message msg,animation) => {m with todo := [(o,.retry [⟨msg,some token,animation⟩])]}
          | some (_,.focus id,_) => {m with state.windows := m.state.windows.insert o {w with focus := some id,dirty := true}},[]) := by
  have whole : assistReply m o a = (m.state.windows[o]?.filter (fun _ => !m.state.stopping && m.state.roster.live o)).bind fun w =>
      (answer w a).map (w,·) := by
    unfold assistReply answer
    dsimp only
    cases m.state.windows[o]? with
    | none => split <;> rfl
    | some w =>
      cases idle : m.state.stopping || !m.state.roster.live o with
      | true =>
        have shut : (!m.state.stopping && m.state.roster.live o) = false := by
          cases a : m.state.stopping <;> cases b : m.state.roster.live o <;> simp [a,b] at idle ⊢
        simp [Option.filter,shut]
      | false =>
        have open_ : (!m.state.stopping && m.state.roster.live o) = true := by
          cases a : m.state.stopping <;> cases b : m.state.roster.live o <;> simp [a,b] at idle ⊢
        simp only [Option.filter,open_,↓reduceIte,Bool.false_eq_true,Option.bind_some]
        cases w.closing || w.closed with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte]
          cases w.host.route.root with
          | none => rfl
          | some root =>
            simp only [bind,Option.bind_some,guard]
            cases Lifecycle.owner? w.host.route.session a.expected.id == some ⟨a.expected.id,a.birth⟩ with
            | false => rfl
            | true =>
              simp only [↓reduceIte,pure,Option.bind_some]
              cases (A11y.nodes root).find? (·.id == a.expected.id) with
              | none => rfl
              | some node =>
                simp only [Option.bind_some]
                cases A11y.describe w.host.route.focus w.accessibilityPolicy node == a.expected with
                | false => rfl
                | true =>
                  simp only [↓reduceIte,Option.bind_some]
                  cases (A11y.performTransaction root a.expected.id a.request w.accessibilityPolicy).toOption <;> rfl
  unfold accept
  dsimp only
  cases m.state.roster.owners.head? with
  | none => rfl
  | some first =>
    refine congrArg (fun t => (Except.ok (t,[]) : Result (Machine σ μ ε ρ lim × List Error))) ?_
    unfold assist
    rw [whole]
    cases m.state.windows[o]?.filter (fun _ => !m.state.stopping && m.state.roster.live o) with
    | none => rfl
    | some w =>
      dsimp only [Option.bind_some]
      cases answer w a with
      | none => rfl
      | some r => obtain ⟨_,reply,_⟩ := r; cases reply <;> rfl

/-- What a declaration changes: the windows of a program that ends all close, and so does one that has asked for it. -/
def change (s : State σ μ lim) (declared : WindowSet μ) (reopen : List WindowKey) : Delta μ :=
  WindowRoster.reconcile s.roster (if s.stopping then s.declared else declared)
    {close := s.roster.owners.filter fun o => s.stopping || (s.windows[o]?.any (·.closing))
     reopen := if s.stopping then [] else reopen}

/-- The state of a window that has just been declared. It depends on the options of the declaration, not on its view. -/
def newborn (s : State σ μ lim) (options : WindowOptions) : Result (WindowState μ lim) :=
  (opening s.cfg {title := "",options,content := (pure ⟨⟩ : ViewM μ PUnit)}).map fun cfg =>
    aged s.outdated (fresh cfg s.global.clock.now s.appearance)

/-- **The windows after a declaration**, `selection` in other words: a window that stays keeps its state, and a new one is opened.
If the declaration or an opening is refused, everything stays as it was declared before. -/
theorem selection_eq (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    selection p m = match (do
        let ws ← if m.changed && !m.state.stopping then p.windows m.state.model lim m.state.cfg.context.scale else .ok m.state.declared
        let live ← (change m.state ws m.reopen).slots.mapM fun slot =>
          (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·)
        return (ws,live) : Result (WindowSet μ × List (Slot μ × WindowState μ lim))) with
      | .ok (ws,live) => (ws,change m.state ws m.reopen,live.toArray,none)
      | .error e => (m.state.declared,change m.state m.state.declared [],
          ((change m.state m.state.declared []).slots.filterMap fun slot => m.state.windows[slot.owner]?.map (slot,·)).toArray,
          some e) := by
  have one (slot : Slot μ) : (do
      let w ← match m.state.windows[slot.owner]? with
        | some prev => pure prev
        | none => do
          let cfg ← opening m.state.cfg slot.window
          pure (aged m.state.outdated (fresh cfg m.state.global.clock.now m.state.appearance))
      return (slot,w) : Result (Slot μ × WindowState μ lim)) =
        (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·) := by
    cases m.state.windows[slot.owner]? with
    | some => rfl
    | none =>
      have eq : newborn m.state slot.window.options =
        (opening m.state.cfg slot.window).map fun cfg =>
          aged m.state.outdated (fresh cfg m.state.global.clock.now m.state.appearance) := rfl
      dsimp only [Option.elim]
      rw [eq]
      cases opening m.state.cfg slot.window <;> rfl
  have all (d : Delta μ) : arrange m.state d = (d.slots.mapM fun slot =>
      (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·)).map List.toArray := by
    unfold arrange Delta.attach
    rw [List.mapM_map,← funext one]
    rfl
  have named (ws : WindowSet μ) (r : List WindowKey) : nextDelta m.state ws r = change m.state ws r := rfl
  have kept : (change m.state m.state.declared []).attach m.state.windows =
      (change m.state m.state.declared []).slots.map fun slot => (slot,m.state.windows[slot.owner]?) := rfl
  unfold selection decide candidate
  simp only [named,all,kept,List.filterMap_map]
  cases m.changed && !m.state.stopping with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
    cases (change m.state m.state.declared m.reopen).slots.mapM fun slot =>
      (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·) <;> rfl
  | true =>
    simp only [↓reduceIte,bind,Except.bind,pure,Except.pure]
    cases p.windows m.state.model lim m.state.cfg.context.scale with
    | error => rfl
    | ok ws =>
      dsimp only
      cases (change m.state ws m.reopen).slots.mapM fun slot =>
        (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·) <;> rfl

/-- What the application does when it hears other subscriptions: timers and frames start and stop. -/
def registering (s : State σ μ lim) (subs : List (Sub μ)) : State σ μ lim × List Error := register s subs

/-! ### A publication in the open -/

/-- What waits for the next turn when a window has been published: messages that found no place, or those in its queue. -/
def awaited (o : Owner) (post : Runtime.Publication Unit μ lim) : List (Owner × HostInput μ ρ) :=
  if !post.retry.isEmpty then [(o,.retry post.retry)]
  else if !post.state.host.queue.items.isEmpty then [(o,.pump)] else []

private theorem awaited_again (o : Owner) (post : Runtime.Publication Unit μ lim) :
    awaited (ρ := ρ) o post = (again o post).toList := by
  unfold awaited again; repeat' split
  all_goals rfl

/-- The windows that a publication ends, with what is left of each. -/
def departures (s : State σ μ lim) (d : Delta μ) : List (Owner × Runtime.Publication Unit μ lim) :=
  d.removed.filterMap fun o => s.windows[o]?.map fun w => (o,Runtime.shutdown w)

/-- The windows that a publication draws or keeps, each with its declaration. -/
def drawings (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (slots : Array (Slot μ × WindowState μ lim)) : List (Slot μ × Runtime.Publication Unit μ lim) :=
  slots.toList.map fun x => (x.1,paint mode failed changed native x)

/-- The picture of one of them, if it has a new one. -/
def pictured (x : Slot μ × Runtime.Publication Unit μ lim) : Option Frame :=
  if x.2.published then some ⟨x.1.owner,x.2.state.title,x.1.window.options,x.2.ops,x.2.state.host.route.focus⟩ else none

/-- The windows afterwards. One that ended stays only if it has something to say. -/
def housed (ρ : Type) (gone : List (Owner × Runtime.Publication Unit μ lim)) (drawn : List (Slot μ × Runtime.Publication Unit μ lim)) :
    Std.HashMap Owner (WindowState μ lim) :=
  drawn.foldl (fun ws x => ws.insert x.1.owner x.2.state)
    (gone.foldl (fun ws x => if (awaited (ρ := ρ) x.1 x.2).isEmpty then ws else ws.insert x.1 x.2.state) ∅)

private theorem removed_whole (old : Std.HashMap Owner (WindowState μ lim)) (os : List Owner) (a : Posting μ ε ρ lim) :
    let gone := os.filterMap fun o => old[o]?.map fun w => (o,Runtime.shutdown w)
    let b := os.foldl (Posting.remove old) a
    b.out = {a.out with
      errors := a.out.errors ++ (gone.flatMap (·.2.errors)).toArray
      cancelTasks := a.out.cancelTasks ++ (gone.flatMap fun x => x.2.cancelTasks.map (x.1,·)).toArray} ∧
    b.todo.reverse = a.todo.reverse ++ gone.flatMap (fun x => awaited x.1 x.2) ∧
    b.windows = gone.foldl (fun ws x => if (awaited (ρ := ρ) x.1 x.2).isEmpty then ws else ws.insert x.1 x.2.state) a.windows := by
  induction os generalizing a with
  | nil => simp
  | cons o os ih =>
    have rest := ih (a.remove old o)
    dsimp only at rest ⊢
    rw [List.foldl_cons]
    cases there : old[o]? with
    | none =>
      have same : a.remove old o = a := by unfold Posting.remove; rw [there]
      rw [same] at rest ⊢
      simpa [there] using rest
    | some w =>
      simp only [List.filterMap_cons,there,Option.map_some,List.flatMap_cons,List.foldl_cons]
      have one : (a.remove old o).out = notice a.out o (Runtime.shutdown w) ∧
          (a.remove old o).todo.reverse = a.todo.reverse ++ awaited o (Runtime.shutdown w) ∧
          (a.remove old o).windows = if (awaited (ρ := ρ) o (Runtime.shutdown w)).isEmpty then a.windows
            else a.windows.insert o (Runtime.shutdown w).state := by
        rw [awaited_again]
        unfold Posting.remove Posting.add
        rw [there]
        dsimp only
        cases again (ρ := ρ) o (Runtime.shutdown w) <;> simp
      obtain ⟨out,todo,windows⟩ := rest
      refine ⟨?_,?_,?_⟩
      · rw [out,one.1]; simp [notice]
      · rw [todo,one.2.1,List.append_assoc]
      · rw [windows,one.2.2]

private theorem drawn_whole (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (xs : List (Slot μ × WindowState μ lim)) (a : Posting μ ε ρ lim) :
    let drawn := xs.map fun x => (x.1,paint mode failed changed native x)
    let b := xs.foldl (Posting.show mode failed changed native) a
    b.out = {a.out with
      errors := a.out.errors ++ (drawn.flatMap (·.2.errors)).toArray
      cancelTasks := a.out.cancelTasks ++ (drawn.flatMap fun x => x.2.cancelTasks.map (x.1.owner,·)).toArray
      frames := a.out.frames ++ (drawn.filterMap pictured).toArray} ∧
    b.todo.reverse = a.todo.reverse ++ drawn.flatMap (fun x => awaited x.1.owner x.2) ∧
    b.windows = drawn.foldl (fun ws x => ws.insert x.1.owner x.2.state) a.windows := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (a.show mode failed changed native x)
    dsimp only at rest ⊢
    rw [List.foldl_cons]
    simp only [List.map_cons,List.flatMap_cons,List.foldl_cons,List.filterMap_cons]
    have one : (a.show mode failed changed native x).out = {notice a.out x.1.owner (paint mode failed changed native x) with
          frames := a.out.frames ++ (pictured (x.1,paint mode failed changed native x)).toArray} ∧
        (a.show mode failed changed native x).todo.reverse =
          a.todo.reverse ++ awaited x.1.owner (paint mode failed changed native x) ∧
        (a.show mode failed changed native x).windows = a.windows.insert x.1.owner (paint mode failed changed native x).state := by
      have eq : repaint mode failed changed native x.1.window x.2 = paint mode failed changed native x := rfl
      rw [awaited_again]
      unfold Posting.show Posting.add pictured
      dsimp only
      rw [eq]
      generalize paint mode failed changed native x = post
      cases post.published <;> cases again (ρ := ρ) x.1.owner post <;> simp [notice]
    obtain ⟨out,todo,windows⟩ := rest
    refine ⟨?_,?_,?_⟩
    · rw [out,one.1]
      cases pictured (x.1,paint mode failed changed native x) <;> simp [notice]
    · rw [todo,one.2.1,List.append_assoc]
    · rw [windows,one.2.2]

/-- **A publication, if no command waits**: the machine and the output, written with functions that a proof can use. The commands
are not carried out a second time, because there are none. -/
theorem publication_whole (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (a : Output μ ε) (waits : m.waiting = []) (busy : publicationIdle m = false) :
    let sel := selection p m
    let stopping := m.state.stopping || sel.2.1.slots.isEmpty
    let changed := m.changed && sel.2.2.2.isNone
    let subs := publicationSubs p m sel.2.1 sel.2.2.2
    let base := if changed || stopping || !m.added.isEmpty then registering m.state subs else (m.state,[])
    let gone := departures m.state sel.2.1
    let drawn := drawings mode sel.2.2.2.isSome changed (windowSubs · subs) sel.2.2.1
    publication profile mode p m a =
      ({m with
        state := {base.1 with declared := sel.1,roster := sel.2.1.state,windows := housed ρ gone drawn,stopping}
        todo := gone.flatMap (fun x => awaited x.1 x.2) ++ drawn.flatMap (fun x => awaited x.1.owner x.2)
        changed := false,reopen := [],added := []},
      {a with
        removed := if m.added.isEmpty then sel.2.1.removed else []
        added := m.added.filter sel.2.1.state.live ++ sel.2.1.added
        errors := a.errors ++ (sel.2.2.2.toList ++ base.2).toArray ++ (gone.flatMap (·.2.errors)).toArray ++
          (drawn.flatMap (·.2.errors)).toArray
        cancelTasks := a.cancelTasks ++ (gone.flatMap fun x => x.2.cancelTasks.map (x.1,·)).toArray ++
          (drawn.flatMap fun x => x.2.cancelTasks.map (x.1.owner,·)).toArray
        frames := a.frames ++ (drawn.filterMap pictured).toArray}) := by
  have none_ : m.pending = [] := (List.append_eq_nil_iff.mp waits).1
  have idle : quiet m = false := busy
  unfold publication publishWith
  rw [idle]
  simp only [Bool.false_eq_true,↓reduceIte,none_,List.head?_nil,Option.any_none,← Array.foldl_toList]
  have same : decide p m = selection p m := rfl
  rw [same]
  generalize selection p m = sel
  obtain ⟨ws,delta,slots,failed⟩ := sel
  dsimp only
  have subs : (if (m.state.stopping || delta.slots.isEmpty) = true then [] else
      if (m.changed && failed.isNone || !m.added.isEmpty) = true then Sub.resolve (fun _ => false) (p.subscriptions m.state.model)
      else m.state.subscriptions) = publicationSubs p m delta failed := rfl
  rw [subs]
  have reg : register m.state = registering m.state := rfl
  rw [reg]
  generalize (if (m.changed && failed.isNone || (m.state.stopping || delta.slots.isEmpty) || !m.added.isEmpty) = true then
    registering m.state (publicationSubs p m delta failed) else (m.state,[])) = base
  obtain ⟨base,errors⟩ := base
  dsimp only
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [(drawn_whole ..).2.1,(drawn_whole ..).2.2,(removed_whole ..).2.1,(removed_whole ..).2.2]
    rfl
  · rw [(drawn_whole ..).1,(removed_whole ..).1]
    rfl

/-- **Each window that is open after the declaration is selected**, also if the declaration was refused. -/
theorem selection_open (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (accounts : m.state.roster.Accounts m.state.declared)
    (stored : ∀ o, m.state.roster.live o = true → (m.state.windows[o]?).isSome = true) :
    ∀ o, (selection p m).2.1.state.live o = true → ∃ x ∈ (selection p m).2.2.1.toList, x.1.owner = o := by
  intro o
  have all := decide_owners p m
  revert all
  unfold selection decide
  cases candidate p m with
  | ok z =>
    intro all live
    obtain ⟨⟨ws,c,eq⟩,complete,_⟩ := all
    have live : z.2.1.state.live o = true := live
    have eq : z.2.1 = WindowRoster.reconcile m.state.roster ws c := eq
    rw [eq] at live
    obtain ⟨slot,mem,own⟩ := advance_live_slot _ _ _ _ live
    have complete : z.2.2.toList.map Prod.fst = z.2.1.slots := complete rfl
    rw [← eq,← complete] at mem
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp mem
    exact ⟨x,here,own⟩
  | error e =>
    intro all live
    have old : m.state.roster.live o = true := by
      refine State.Accounts.before (ws := m.state.declared) accounts (c := ⟨m.state.roster.owners.filter fun o =>
        m.state.stopping || (m.state.windows[o]?.any (·.closing)),if m.state.stopping then [] else []⟩) (by dsimp only; split <;> rfl) ?_
      have : (nextDelta m.state m.state.declared []).state.live o = true := live
      unfold nextDelta at this
      rw [ite_self] at this
      exact this
    obtain ⟨slot,mem,own⟩ := advance_live_slot _ _ _ _ (show (WindowRoster.reconcile _ _ _).state.live o = true from live)
    obtain ⟨w,there⟩ := Option.isSome_iff_exists.mp (stored o old)
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp (all.retained slot mem w (own ▸ there))
    exact ⟨x,here,own⟩

/-- **Each window that is open after a publication is there, and so is each for which an input waits.** -/
theorem publication_there (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε)
    (accounts : m.state.roster.Accounts m.state.declared)
    (stored : ∀ o, m.state.roster.live o = true → (m.state.windows[o]?).isSome = true) (waits : m.waiting = [])
    (busy : publicationIdle m = false) :
    let next := (publication profile .ordinary p m a).1
    (∀ o, next.state.roster.live o = true → (next.state.windows[o]?).isSome = true) ∧
      ∀ y ∈ next.todo, (next.state.windows[y.1]?).isSome = true := by
  have open_ := selection_open p m accounts stored
  rw [publication_whole profile .ordinary p m a waits busy]
  dsimp only
  generalize departures m.state (selection p m).2.1 = gone
  have slots : ∀ x ∈ (selection p m).2.2.1.toList, ∀ mode failed changed native,
      (x.1,paint mode failed changed native x) ∈ drawings mode failed changed native (selection p m).2.2.1 :=
    fun x mem _ _ _ _ => List.mem_map_of_mem (f := fun x => (x.1,paint _ _ _ _ x)) mem
  have slots := fun x mem => slots x mem .ordinary (selection p m).2.2.2.isSome (m.changed && (selection p m).2.2.2.isNone)
    (windowSubs · (publicationSubs p m (selection p m).2.1 (selection p m).2.2.2))
  generalize drawings _ _ _ _ _ = drawn at slots ⊢
  have more (xs : List (Slot μ × Runtime.Publication Unit μ lim)) (ws : Std.HashMap Owner (WindowState μ lim)) (o : Owner)
      (h : (ws[o]?).isSome = true ∨ ∃ x ∈ xs, x.1.owner = o) :
      ((xs.foldl (fun ws x => ws.insert x.1.owner x.2.state) ws)[o]?).isSome = true := by
    induction xs generalizing ws with
    | nil => exact h.elim id fun ⟨_,no,_⟩ => nomatch no
    | cons x xs ih =>
      refine ih _ ?_
      rw [Std.HashMap.getElem?_insert]
      by_cases eq : x.1.owner = o
      · left; simp [eq]
      · rw [ite_eq_right (by simpa using eq)]
        refine h.imp id fun ⟨y,mem,own⟩ => ⟨y,(List.mem_cons.mp mem).resolve_left fun e => eq (e ▸ own),own⟩
  have less (xs : List (Owner × Runtime.Publication Unit μ lim)) (ws : Std.HashMap Owner (WindowState μ lim)) (o : Owner)
      (h : (ws[o]?).isSome = true ∨ ∃ x ∈ xs, x.1 = o ∧ (awaited (ρ := ρ) x.1 x.2).isEmpty = false) :
      ((xs.foldl (fun ws x => if (awaited (ρ := ρ) x.1 x.2).isEmpty then ws else ws.insert x.1 x.2.state) ws)[o]?).isSome = true := by
    induction xs generalizing ws with
    | nil => exact h.elim id fun ⟨_,no,_⟩ => nomatch no
    | cons x xs ih =>
      refine ih _ ?_
      rcases h with h | ⟨y,mem,own,full⟩
      · left
        dsimp only
        split
        · exact h
        · rw [Std.HashMap.getElem?_insert]; split <;> first | rfl | exact h
      · rcases List.mem_cons.mp mem with rfl | mem
        · left; dsimp only; rw [full,ite_eq_right Bool.false_ne_true,Std.HashMap.getElem?_insert]; simp [own]
        · exact .inr ⟨y,mem,own,full⟩
  have own (o : Owner) (post : Runtime.Publication Unit μ lim) : ∀ y ∈ awaited (ρ := ρ) o post,
      y.1 = o ∧ (awaited (ρ := ρ) o post).isEmpty = false := by
    intro y mem
    refine ⟨?_,by cases e : awaited (ρ := ρ) o post <;> simp [e] at mem ⊢⟩
    unfold awaited at mem
    repeat' split at mem
    all_goals first | (cases List.mem_singleton.mp mem; rfl) | cases mem
  refine ⟨fun o live => more _ _ o (.inr ?_),fun y mem => ?_⟩
  · obtain ⟨x,mem,eq⟩ := open_ o live
    exact ⟨_,slots x mem,eq⟩
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x,here,inside⟩ := List.mem_flatMap.mp mem
      obtain ⟨eq,full⟩ := own _ _ y inside
      exact more _ _ _ (.inl (less _ _ _ (.inr ⟨x,here,eq.symm,full⟩)))
    · obtain ⟨x,here,inside⟩ := List.mem_flatMap.mp mem
      exact more _ _ _ (.inr ⟨x,here,(own _ _ y inside).1.symm⟩)

end History

/-! ## What a budget of a restricted application says and answers (Plan.md §4.7 V-5, V-10, §4.11 C-1)

`Turn` has this for a budget without a profile. A restricted one answers a command that the profile does not allow
with a refusal, which does not repeat the command. So the statements here keep the command beside its answer. -/

namespace Restricted

/-- One answer: the command, if it is the answer to one, with the window and the receipt. The other answers are for the
clipboard reads that a text field or the host asked for. -/
abbrev Answer (μ ε : Type) := Option (Cmd μ ε) × Owner × Commands.Receipt μ ε

/-- A command of a class that is allowed gets a receipt with that command, or it is refused. Any other command is refused
for its class. A read for a field or for the host is accepted only if the host allows its class. No refusal has anything
of the command in it. -/
def Answered (commands host : Capability.Policy) (x : Answer μ ε) : Prop :=
  match x.1 with
  | some c =>
    if Capability.command c ∈ commands.grants then x.2.2.command = c ∨ ∃ e, x.2.2 = denial e
    else x.2.2 = denial (reason (Capability.command c))
  | none =>
    (Capability.fieldPaste ∈ host.grants ∧ ∃ ticket, x.2.2.request = .fieldPaste ticket) ∨
    (Capability.clipboardRead ∈ host.grants ∧ ∃ receive, x.2.2.request = .clipboardRead receive) ∨
    ∃ cap, (cap = .fieldPaste ∨ cap = .clipboardRead) ∧ x.2.2 = denial (reason cap)

/-- One budget from `t` to `next`. The model is the update function applied to its messages. The declared windows
are those from before or those of the new model. The commands that are answered and those that still wait are those that
waited, then those of the keys for copy and cut, then those of the program. The host gets every answer once and in order, in
the report or in the slot. -/
structure Answers (commands host : Capability.Policy) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (t next : Machine σ μ ε ρ lim) (out : Output μ ε) : Prop where
  model : next.state.model = (folded mode p t.state.model out.processed).model
  declared : next.state.declared = t.state.declared ∨
    p.windows next.state.model lim next.state.cfg.context.scale = .ok next.state.declared
  scale : next.state.cfg.context.scale = t.state.cfg.context.scale
  answered : ∃ issued : List (Answer μ ε),
    issued.filterMap (·.1) ++ next.waiting.map Prod.snd =
      t.waiting.map Prod.snd ++ (t.fieldWrites p ++ (folded mode p t.state.model out.processed).commands) ∧
    (∀ x ∈ issued, Answered commands host x) ∧
    Delivered t.clipboard (issued.map Prod.snd) out.records.toList next.clipboard

private theorem middle_answers (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (part : Machine σ μ ε ρ lim × Output μ ε) :
    let b := History.beforeOutput (some cfg) mode p part
    b.1.state.model = part.1.state.model ∧ b.1.state.cfg = part.1.state.cfg ∧
    (b.1.state.declared = part.1.state.declared ∨
      p.windows part.1.state.model lim part.1.state.cfg.context.scale = .ok b.1.state.declared) ∧
    b.2.processed = part.2.processed ∧
    ∃ trace : List (Decision μ ε), ∃ rs, trace.map (fun x => (x.1,x.2.1)) ++ b.1.waiting = part.1.waiting ∧
      b.2.records.toList = part.2.records.toList ++ rs ∧
      Delivered part.1.clipboard (trace.map fun x => (x.1,x.2.2)) rs b.1.clipboard ∧
      ∀ x ∈ trace, Classified cfg.policy x := by
  unfold History.beforeOutput
  split
  · exact ⟨rfl,rfl,.inl rfl,rfl,[],[],rfl,by simp,.inl ⟨rfl,rfl⟩,by simp⟩
  have ran := History.issue_history (some cfg) part.1 part.2
  dsimp only
  generalize History.flushCommands (some cfg) part.1 part.2 = n at *
  obtain ⟨trace,rs,order,records,delivered,checked⟩ := ran.decisions
  have map := (History.publication_map (some cfg) mode p n.1 n.2).1
  have settings := History.publication_cfg (some cfg) mode p n.1 n.2
  have model : (History.publication (some cfg) mode p n.1 n.2).1.state.model = n.1.state.model := by
    cases idle : History.publicationIdle n.1 with
    | true =>
      have same := (History.publication_map (some cfg) mode p n.1 n.2).2
      rw [idle] at same
      simp only [↓reduceIte] at same
      rw [same]
    | false => exact (History.publication_leaves (some cfg) mode p n.1 n.2 idle).2.2.2.2.2.1
  have declared : (History.publication (some cfg) mode p n.1 n.2).1.state.declared = n.1.state.declared ∨
      p.windows n.1.state.model lim n.1.state.cfg.context.scale =
        .ok (History.publication (some cfg) mode p n.1 n.2).1.state.declared := by
    rcases History.publication_declared (some cfg) mode p n.1 n.2 with same | new
    · exact .inl same
    · rw [new]
      exact (History.selection_declared p n.1).2.symm
  refine ⟨model.trans ran.model,settings.trans ran.cfg,?_,map.processed.trans ran.processed,?_⟩
  · rw [ran.declared,ran.model,ran.cfg] at declared
    exact declared
  rcases map.drain with ⟨more,slot,waits⟩ | ⟨u,b,more,slot,waits,_,again⟩
  · exact ⟨trace,rs,by rw [waits]; exact order,by rw [more]; exact records,slot ▸ delivered,fun x mem => (checked x mem).1⟩
  · rw [again]
    obtain ⟨trace',rs',order',records',delivered',checked'⟩ := (History.issue_history (some cfg) u b).decisions
    refine ⟨trace ++ trace',rs ++ rs',?_,?_,?_,?_⟩
    · rw [List.map_append,List.append_assoc,order',waits]
      exact order
    · rw [records',more,records,List.append_assoc]
    · rw [List.map_append]
      exact delivered.trans (slot ▸ delivered')
    · intro x mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (checked x mem).1
      · exact (checked' x mem).1

private theorem redact_denied (e : Error) (o : Owner) :
    redact ((o,denial e) : Owner × Commands.Receipt μ ε) = (o,denial e) := rfl

private theorem redact_answered {commands host : Capability.Policy} {x : Answer μ ε} (h : Answered commands host x) :
    Answered commands host (x.1,redact x.2) := by
  obtain ⟨c,o,r⟩ := x
  by_cases no : ∃ e, r.request = .denied e
  · obtain ⟨e,no⟩ := no
    have eq : redact (o,r) = (o,denial e) := by simp only [redact,no]
    rw [eq]
    cases c with
    | some c =>
      by_cases grant : Capability.command c ∈ commands.grants
      · simp only [Answered,ite_eq_left grant]
        exact .inr ⟨e,rfl⟩
      · simp only [Answered,ite_eq_right grant] at h ⊢
        rw [h] at no; cases no; rfl
    | none =>
      simp only [Answered] at h ⊢
      rcases h with ⟨_,_,ask⟩ | ⟨_,_,ask⟩ | ⟨cap,read,eq⟩
      · rw [ask] at no; contradiction
      · rw [ask] at no; contradiction
      · rw [eq] at no; cases no; exact .inr (.inr ⟨cap,read,rfl⟩)
  · have eq : redact (o,r) = (o,r) := by
      unfold redact
      split
      · rename_i e ask
        exact absurd ⟨e,ask⟩ no
      · rfl
    rw [eq]
    exact h

private theorem redact_delivered {slot next : Option (Owner × Commands.Receipt μ ε)}
    {issued records : List (Owner × Commands.Receipt μ ε)} (h : Delivered slot issued records next) :
    Delivered slot (issued.map redact) (records.map redact) next := by
  rcases h with ⟨rfl,rfl⟩ | ⟨free,xs,r,ys,rfl,rfl,rfl,ok⟩
  · exact .inl ⟨rfl,rfl⟩
  · have same : redact r = r := by
      unfold redact
      split
      · rename_i e ask
        rw [ask] at ok
        contradiction
      · rfl
    exact .inr ⟨free,xs.map redact,r,ys.map redact,by simp [same],by simp,rfl,ok⟩

/-- Whatever a first part leaves to the commands, the rest of the budget answers it. -/
theorem Answers.after {cfg : Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {t : Machine σ μ ε ρ lim}
    {part : Machine σ μ ε ρ lim × Output μ ε} (took : History.Took mode p t part) :
    let r := History.afterStage (some cfg) mode p part
    Answers cfg.policy cfg.policy mode p t r.1 r.2 := by
  obtain ⟨model,settings,declared,processed,trace,rs,order,records,delivered,checked⟩ := middle_answers cfg mode p part
  -- The schedule of the frames changes neither the state nor an answer.
  let b := advanceWith (History.flushCommands (some cfg)) p mode part
  have still : b.1.state = (History.beforeOutput (some cfg) mode p part).1.state ∧
      b.1.waiting = (History.beforeOutput (some cfg) mode p part).1.waiting ∧
      b.1.clipboard = (History.beforeOutput (some cfg) mode p part).1.clipboard ∧
      b.2.records = (History.beforeOutput (some cfg) mode p part).2.records ∧
      b.2.processed = (History.beforeOutput (some cfg) mode p part).2.processed := by
    simp only [b,advanceWith,History.beforeOutput,History.publication]
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  -- Then come the pastes into text fields.
  have asks : ∃ clipboard pastes, ∃ new : List (Owner × Commands.Receipt μ ε), ∃ us,
      (checkedAsk cfg.policy b.1 b.2).1 = {b.1 with clipboard,pastes} ∧
      (checkedAsk cfg.policy b.1 b.2).2.processed = b.2.processed ∧
      (checkedAsk cfg.policy b.1 b.2).2.records.toList = b.2.records.toList ++ us ∧
      Delivered b.1.clipboard new us clipboard ∧ ∀ x ∈ new, Answered cfg.policy cfg.policy (none,x) := by
    by_cases grant : Capability.fieldPaste ∈ cfg.policy.grants
    · obtain ⟨clipboard,pastes,us,asked,eq,given,_⟩ := ask_spec b.1 b.2
      have same : checkedAsk cfg.policy b.1 b.2 = ask b.1 b.2 := by
        simp only [checkedAsk,Capability.Policy.check,ite_eq_left grant]
      rw [same,eq]
      refine ⟨clipboard,pastes,_,us.toList,rfl,rfl,by simp,given,fun x mem => ?_⟩
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
      exact .inl ⟨grant,y.2,rfl⟩
    · have denied := ask_denied cfg.policy b.1 b.2 grant
      have done : (checkedAsk cfg.policy b.1 b.2).2.processed = b.2.processed :=
        History.checkedAsk_processed cfg b.1 b.2
      dsimp only at denied
      obtain ⟨_,rest⟩ := denied
      split at rest
      · rw [rest]
        exact ⟨_,_,[],[],rfl,rfl,by simp,.inl ⟨rfl,rfl⟩,by simp⟩
      split at rest
      · rw [rest]
        exact ⟨_,_,[],[],rfl,rfl,by simp,.inl ⟨rfl,rfl⟩,by simp⟩
      · refine ⟨_,_,_,_,rest.1,done,rest.2,.inl ⟨rfl,rfl⟩,fun x mem => ?_⟩
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
        exact .inr (.inr ⟨_,.inl rfl,rfl⟩)
  obtain ⟨clipboard,pastes,new,us,last,done,told,given,reads⟩ := asks
  have goal : History.afterStage (some cfg) mode p part =
      ((checkedAsk cfg.policy b.1 b.2).1,release cfg (checkedAsk cfg.policy b.1 b.2).2) := rfl
  rw [goal,last]
  have ends : (release cfg (checkedAsk cfg.policy b.1 b.2).2).processed = part.2.processed :=
    done.trans (still.2.2.2.2.trans processed)
  obtain ⟨fresh,behind,commands,_⟩ := took.waiting
  have final : b.1.state.model = (folded mode p t.state.model part.2.processed).model := by
    rw [still.1,model]; exact took.model
  refine ⟨by rw [ends]; exact final,?_,?_,?_⟩
  · show b.1.state.declared = _ ∨ p.windows b.1.state.model _ b.1.state.cfg.context.scale = .ok b.1.state.declared
    rw [still.1,model,settings]
    rcases declared with same | new
    · exact .inl (same.trans took.declared)
    · exact .inr new
  · show b.1.state.cfg.context.scale = _
    rw [still.1,settings,took.cfg]
  -- The refusals of the input, the commands, the pastes.
  let whole : List (Answer μ ε) := part.2.records.toList.map (fun x => (none,x)) ++
    trace.map (fun x => (some x.2.1,x.1,x.2.2)) ++ new.map (fun x => (none,x))
  refine ⟨whole.map (fun x => (x.1,redact x.2)),?_,?_,?_⟩
  · have quiet (xs : List (Owner × Commands.Receipt μ ε)) :
        xs.filterMap (fun _ => (none : Option (Cmd μ ε))) = [] := by induction xs <;> simp_all
    show _ ++ b.1.waiting.map Prod.snd = _
    have all := congrArg (List.map Prod.snd) (order.trans behind)
    rw [ends,still.2.1,← commands,← List.map_append,← all]
    simp [whole,List.filterMap_map,Function.comp_def,quiet,List.filterMap_eq_map']
  · intro x mem
    obtain ⟨y,among,rfl⟩ := List.mem_map.mp mem
    refine redact_answered ?_
    rcases List.mem_append.mp among with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨z,here,rfl⟩ := List.mem_map.mp mem
        exact .inr (.inr (took.refused z here))
      · obtain ⟨z,here,rfl⟩ := List.mem_map.mp mem
        have ok := checked z here
        unfold Classified at ok
        by_cases grant : Capability.command z.2.1 ∈ cfg.policy.grants
        · simp only [ite_eq_left grant] at ok
          simp only [Answered,ite_eq_left grant]
          exact .inl ok
        · simp only [ite_eq_right grant] at ok
          simp only [Answered,ite_eq_right grant]
          exact ok
    · obtain ⟨z,here,rfl⟩ := List.mem_map.mp mem
      exact reads z here
  · have first : Delivered t.clipboard part.2.records.toList part.2.records.toList part.1.clipboard := .inl ⟨rfl,took.slot⟩
    have all := redact_delivered ((first.trans delivered).trans (still.2.2.1 ▸ given))
    have shown : (release cfg (checkedAsk cfg.policy b.1 b.2).2).records.toList =
        (part.2.records.toList ++ rs ++ us).map redact := by
      simp only [release,Array.toList_map,told,still.2.2.2.1,records]
    rw [shown]
    simpa [whole,Function.comp_def] using all

/-- What the host allows for its reads can be more than what the program may ask for. -/
theorem Answers.widen {commands host wide : Capability.Policy} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {t next : Machine σ μ ε ρ lim} {out : Output μ ε} (h : Answers commands host mode p t next out)
    (more : ∀ cap ∈ host.grants, cap ∈ wide.grants) : Answers commands wide mode p t next out :=
  {h with
    answered := by
      obtain ⟨issued,all,ok,given⟩ := h.answered
      refine ⟨issued,all,fun x mem => ?_,given⟩
      have ok := ok x mem
      unfold Answered at ok ⊢
      split at ok
      · exact ok
      · rcases ok with ⟨grant,ask⟩ | ⟨grant,ask⟩ | no
        · exact .inl ⟨more _ grant,ask⟩
        · exact .inr (.inl ⟨more _ grant,ask⟩)
        · exact .inr (.inr no)}

/-- One more answer that belongs to no command, and nothing else that the program can see. -/
private theorem Answers.add {commands host : Capability.Policy} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {t next last : Machine σ μ ε ρ lim} {out done : Output μ ε} (h : Answers commands host mode p t next out)
    (model : last.state.model = next.state.model) (declared : last.state.declared = next.state.declared)
    (scale : last.state.cfg.context.scale = next.state.cfg.context.scale) (waiting : last.waiting = next.waiting)
    (processed : done.processed = out.processed) (new rs : List (Owner × Commands.Receipt μ ε))
    (ok : ∀ x ∈ new, Answered commands host (none,x)) (records : done.records.toList = out.records.toList ++ rs)
    (given : Delivered next.clipboard new rs last.clipboard) : Answers commands host mode p t last done := by
  obtain ⟨issued,all,good,before⟩ := h.answered
  refine ⟨by rw [model,processed]; exact h.model,by rw [declared,model,scale]; exact h.declared,
    scale.trans h.scale,issued ++ new.map (none,·),?_,?_,?_⟩
  · have quiet (xs : List (Owner × Commands.Receipt μ ε)) :
        xs.filterMap (fun _ => (none : Option (Cmd μ ε))) = [] := by induction xs <;> simp_all
    rw [waiting,processed,← all]
    simp [List.filterMap_append,List.filterMap_map,Function.comp_def,quiet]
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact good x mem
    · obtain ⟨y,here,rfl⟩ := List.mem_map.mp mem
      exact ok y here
  · rw [records]
    simpa [Function.comp_def] using before.trans given

/-- A budget of an application that is restricted by classes. -/
theorem resumeMachine_answers (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    let r := resumeMachine cfg p m mode
    Answers cfg.policy cfg.policy mode p m r.1 r.2 :=
  Answers.after (stage_took cfg mode p m)

namespace Scoped

private theorem promote_answers {cfg : Profile} {commands : Capability.Policy} {mode : Runtime.Mode μ}
    {p : Program σ μ ε ρ} {t : Machine σ μ ε ρ lim} {s : Session cfg σ μ ε ρ lim} {out : Output μ ε}
    (h : Answers commands cfg.policy mode p t s.machine out) :
    Answers commands cfg.policy mode p t (promote s out).1.machine (promote s out).2 := by
  unfold promote
  split
  · exact h
  split
  · exact h
  rename_i c _
  split
  · have same := forget_keeps s.machine c
    refine h.add same.model same.declared same.scale same.waiting rfl [_] [_] ?_ (Array.toList_push ..)
      (.inl ⟨rfl,(forget_same s.machine c).2.1⟩)
    intro x mem
    cases List.mem_singleton.mp mem
    refine .inr (.inr ⟨_,?_,rfl⟩)
    split
    · exact .inl rfl
    · exact .inr rfl
  · rename_i receipt ready
    split
    · exact h
    rename_i go
    have free : s.machine.clipboard = none := by
      have go : s.blocked = false := by simpa using go
      simp only [Session.blocked,Bool.or_eq_false_iff] at go
      simpa using go.2
    simp only [available,bind,Option.bind_eq_some_iff] at ready
    obtain ⟨_,_,_,_,made⟩ := ready
    have kind := Clipboard.Permissions.State.readSlot_class made
    refine h.add (last := {s.machine with clipboard := some (c.target.window,receipt)}) rfl rfl rfl rfl rfl
      [(c.target.window,receipt)] [] ?_ (List.append_nil _).symm (.inr ⟨free,[],_,[],rfl,rfl,rfl,?_⟩)
    · intro x mem
      cases List.mem_singleton.mp mem
      rcases kind with ⟨grant,ticket,rfl⟩ | ⟨grant,receive,rfl⟩
      · exact .inl ⟨grant,ticket,rfl⟩
      · exact .inr (.inl ⟨grant,receive,rfl⟩)
    · rcases kind with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

/-- A budget of the default restricted launch. The program may ask for no read. The host may, for a text field or
for the program, if the profile allows that class. -/
theorem resumeMachine_answers (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    let r := resumeMachine cfg p m mode
    Answers (commands cfg).policy cfg.policy mode p m r.1 r.2 := by
  have wide : ∀ cap ∈ (commands cfg).policy.grants, cap ∈ cfg.policy.grants :=
    fun cap grant => ((commands_granted cfg cap).mp grant).1
  have took := stageMachine_took cfg p m mode
  unfold stageMachine at took
  unfold resumeMachine
  split at took
  · exact (Restricted.resumeMachine_answers (commands cfg) p m mode).widen wide
  · rename_i s _
    have base := (Answers.after (cfg := commands cfg) took).widen wide
    have last := promote_answers (s := {(stageInput s p mode).1 with machine := (drained s p mode).1}) base
    rw [resume_eq]
    exact ⟨last.model,last.declared,last.scale,last.answered⟩

end Scoped

end Restricted

end LeanGtk.Windows

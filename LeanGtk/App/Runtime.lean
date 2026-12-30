import LeanGtk.App.Fast.LayerFrame
import LeanGtk.App.Appearance
import LeanGtk.App.Frame
import LeanGtk.App.Animation
import LeanGtk.App.Host
import LeanGtk.Tree.Secrets
import LeanGtk.Widgets.WindowChrome

/-!
# Single-window runtime (Plan.md §3.3, §4.1 S-7, §4.7 V-5/V-9/V-10, §4.8 A-5 through A-7)

Use `Limits.WellFormed` limits for progress. Call `start` once. After each output, interpret accepted
receipts in order. The
effect and task arrays are projections for hosts using separate channels.
Pass `retryCommands` to the next step, including steps delivering acknowledgments,
completions or clock samples that free capacity. A blocked command by itself
cannot make progress by polling. Do not run a refused or deferred request.

Before fresh input, consult `Runtime.continuation`. Resubmit `.retry out.retry` if nonempty, otherwise use
`.pump` while the FIFO is nonempty. These are continuations of one input.
Publication waits for both to drain. A publication can itself enqueue a new
batch of lifecycle messages. Suffixes remain with the producer outside the
bounded state. Recheck the output after each step. Service paced wakes with
`.clock`, passing monotone nanoseconds. Use the Local variants throughout for
programs with retained local setters.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk
attribute [local csimp] Presentation.present_eq_dispatchPresent

/-- Native driver output. Wire bytes are reserved for the display backend. -/
structure HostOutput (μ ε : Type) where
  display : ByteArray := .empty
  present : Array PresentOp := #[]
  effects : Array (EffectId × ε) := #[]
  tasks : Array (TaskId × Task μ) := #[]
  cancelTasks : List TaskId := []
  records : List (Commands.Receipt μ ε) := []
  retryCommands : List (Cmd μ ε) := []
  retry : List (Host.Pending μ) := []
  events : List Event := []
  processed : List μ := []
  errors : List Error := []
  blockedSlots : List Nat := []
  published : Bool := false
  /-- The window has no view any more, only the picture on the screen, until the next frame (`Runtime.State.outlived`). -/
  withdrawn : Bool := false
  frame : Bool := false
  wakeAt : Option Instant := none
  exit : Option UInt32 := none
  /-- Those of the errors that only say why a command had no effect although its receipt accepts it:
  a drag without a held button, or a scroll to a node that is not there. A denied command has a
  receipt with the reason. -/
  refused : List Error := []
  /-- The mouse pointer over the window gets this shape from now on. `none` if it keeps its shape. A
  new window starts with the arrow. A host that cannot change the shape ignores this. -/
  pointer : Option PointerShape := none
  /-- The number and the text of the commands that this step added to those that waited. So a host can keep
  the load of the queue without counting it anew (`Runtime.Weight.next`). -/
  added : Commands.Load := {}

/-- Why single commands of this step were refused, denied receipts first. -/
def HostOutput.refusals {μ ε : Type} (out : HostOutput μ ε) : List Error :=
  Commands.denials out.records ++ out.refused

/-- The errors that are not the refusal of a command. A native driver ends with the first one. -/
def HostOutput.failures {μ ε : Type} (out : HostOutput μ ε) : List Error :=
  Commands.failures out.errors out.refusals

namespace Runtime

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Presentation parameters and dispatch policies for one window. -/
structure Config (μ : Type) (lim : Limits) where
  context : Snapshot.Context lim
  target : Presentation.Target
  host : Host.Config μ lim := {}
  /-- Animate hover, depression, focus and switch changes. Headless snapshots
  default to the immediate semantic state. X11 enables finite interactions. -/
  controlMotion : Bool := false
  /-- Host-provided identity. Never derive this from the document or window title. -/
  applicationName : String := "LeanGtk"

/-- Capture a painted subtree for a later departure only if it opted in.
The retained layout and animation targets already live in the window state. -/
structure TransitionSource where
  painted : PaintedTree
  scale : Scale
  clip : Option Rect
  insertion : NodeId → Option Transition.Pose := fun _ => none

private def needsCapture (r : Retained μ) : Bool :=
  r.props.transition.isSome || r.children.attach.any fun c => needsCapture c.val
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

/-- The display cache always obeys the configured surface limit. -/
structure Cache (lim : Limits) extends Presentation.Front where
  bounded : surface.Bounded lim
  /-- Certified opacity layers from this publication. -/
  layerCache : Layers.Cache := []
  capture : Option TransitionSource := none

/-- Whether the next view of a window can have a new text for its fields. The program has made a **fresh** view if it
was asked for one after its last message. A view is not fresh because it differs from the one before, and not old because it
is equal: a program that refuses an edit makes an equal view, and the field has to get its old text back.

A view that is not fresh changes no editor (`Route.present`). -/
inductive Renewal where
  /-- The view on the screen is the last thing that the program has said. The next one repeats it. -/
  | done
  /-- The program has said something since, and the window has not shown it yet. -/
  | due
  /-- The program could not make its windows after its last message. The declaration from before it is shown, and it stays
  out of date until the next one that succeeds. -/
  | failed
  deriving DecidableEq, Repr

/-- After messages for the program or for the local state of a view. -/
def Renewal.heard (r : Renewal) (some_ : Bool) : Renewal :=
  match r with
  | .failed => .failed
  | _ => if some_ then .due else r

/-- After a view has been shown. -/
def Renewal.shown : Renewal → Renewal
  | .due => .done
  | r => r

/-- A single evolving model. During a continuation, dispatch and subscriptions
still refer to the last published window. Local writes stage in the retained
tree, leaving the installed hit-test tree intact. -/
structure State (σ μ : Type) (lim : Limits) where
  cfg : Config μ lim
  /-- Previous geometry until the staged scale is successfully published. -/
  beforeScale : Option (Snapshot.Context lim) := none
  model : σ
  host : Host.State μ lim := {}
  /-- A command admitted during a partial update, before the next host input
  or publication. Keep the installed route intact while a batch drains. -/
  stagedDrag : DragDrop.State lim := none
  animation : WindowAnimation.State := {}
  /-- Installed offsets corrected by a changed viewport or motion preference.
  Apply before the next update without changing the certified retained frame. -/
  scrollFix : List (Lifecycle.Owner × Len) := []
  transitions : Transitions.State := {}
  tree : Option (Retained μ) := none
  front : Option (Cache lim) := none
  title : String := ""
  /-- What this window hears: the program's list at the last publication, resolved for this window
  (`Sub.resolve`). -/
  subscriptions : List (Sub μ) := []
  dirty : Bool := false
  /-- Whether the next view may give a field a new text. -/
  renewal : Renewal := .due
  focus : Option NodeId := none
  closing : Bool := false
  closed : Bool := false
  /-- The scale that the `.scale` subscriptions of this window were told last. `none` before the first
  view, while nobody hears it, and after the end. -/
  reported : Option Scale := none
  /-- The shape of the mouse pointer that the host was told last. `finish` keeps it for the only
  window of a driver. `Windows.Machine.pointed` does it for a window of a set. -/
  pointed : PointerShape := .arrow
  /-- The ticket of a paste into a text field that waits because commands before it wait. -/
  paste : Option Nat := none

/-- The shape that the view on the screen gives the mouse pointer now (`Route.shape`). A closed window
has the arrow. -/
def State.pointer (s : State σ μ lim) : PointerShape :=
  if s.closed then .arrow else Route.shape s.cfg.host.routing.accept s.host.route

/-- What a view of `s` tells the subscriptions `subs` about its scale: nothing if they know it. The
first view of a window always tells it. -/
def State.scaleNews (s : State σ μ lim) (subs : List (Sub μ)) : List μ :=
  if s.front.isSome && s.reported == some s.cfg.context.scale then []
  else Route.scale subs s.cfg.context.scale

/-- The input that tells a window's `.fullScreen` subscriptions a state reported by the system. These
are ordinary messages without a user action. Like other input it waits for the end of the input
before it. -/
def State.fullScreenInput (s : State σ μ lim) (on : Bool) : HostInput μ ρ :=
  .retry ((Route.fullScreen s.subscriptions on).map fun m => {message := m})

/-- The action classifiers mirror the current focus and secure-input policy. -/
def State.accessibilityPolicy (s : State σ μ lim) : A11y.Policy μ :=
  let routing := Host.routing s.cfg.host s.subscriptions
  ⟨routing.focusable,routing.secure⟩

/-- Accessibility describes the same committed geometry used by dispatch. -/
def State.accessibility (s : State σ μ lim) : Option A11y.Tree :=
  s.host.route.root.map fun root => A11y.derive root s.host.route.focus s.accessibilityPolicy

/-- Both policies share the same coordinator. Local writes go to the retained
store and only application messages call the program's update function. -/
inductive Mode : Type → Type 1 where
  | ordinary {α : Type} : Mode α
  | localState {α : Type} : Mode (LocalMsg α)

/-- Messages passed to update, preserving application order. -/
def Mode.application : Mode μ → List μ → List μ
  | .ordinary => id
  | .localState => Snapshot.application

/-- Reconcile the final view, expanding retained setters when present. -/
def Mode.prepare : Mode μ → Snapshot.Prepare μ
  | .ordinary => Snapshot.keyed
  | .localState => Snapshot.stateful

/-- Reject a failed portion of local edits as a unit and report its error. -/
def Mode.edit : Mode μ → Option (Retained μ) → List μ → Result (Option (Retained μ))
  | .ordinary => fun old _ => .ok old
  | .localState => Snapshot.edits

/-- Geometry changes use validated logical extents and the current device scale.
An exposure invalidates the backend copy even when the scene is unchanged. -/
def window (s : State σ μ lim) (e : Event) : State σ μ lim :=
  match e.raw with
  | .window (.resized size) =>
    let px := fun (l : Len) => (snap (l.toRat * s.cfg.context.scale.factor)).toNat
    {s with
      dirty := true, cfg.context.constraints := .tight size,
      cfg.target.w := px size.w, cfg.target.h := px size.h, cfg.target.force := true}
  | .window .expose | .window .mapped => {s with dirty := true, cfg.target.force := true}
  | .window .closed | .window .disconnected => {s with closing := true}
  | .window .closeRequested =>
    -- Programs observing window events choose whether to accept the request.
    let observed := s.subscriptions.any fun
      | .windowEvents _ => true
      | _ => false
    {s with closing := s.closing || !observed}
  | _ => s

/-- Give admitted commands to input or publication without replacing any
geometry or activation record. This also covers a command-only window step. -/
def State.dispatchHost (s : State σ μ lim) : Host.State μ lim :=
  {s.host with route := s.host.route.arm s.stagedDrag}

-- A monitor change preserves the device surface. Reject dimensions outside
-- the event coordinate range or impossible to represent on the Len grid.
private def scaleContext (s : State σ μ lim) (input : HostInput μ ρ) :
    Option (Snapshot.Context lim) × List Error := Id.run do
  let .scale scale := input | return (none,[])
  if scale == s.cfg.context.scale then return (none,[])
  let logical := fun n : Nat => Len.ofRat ((n : Rat) / scale.factor)
  let size : Size := ⟨logical s.cfg.target.w,logical s.cfg.target.h⟩
  if max size.w.units size.h.units > (lim.side : Int)*64 ||
      scale.edge size.w != s.cfg.target.w || scale.edge size.h != s.cfg.target.h then
    return (none,[.invalidArgument "unrepresentable monitor scale for window"])
  return (some {s.cfg.context with scale, constraints := .tight size},[])

/-- The logical size of a window laid out within these constraints, if they fix a largest one. -/
def extent (c : Constraints) : Option Size :=
  match c.maxW,c.maxH with
  | .finite w,.finite h => some ⟨w,h⟩
  | _,_ => none

/-- What a window with these subscriptions is told when its layout goes from the constraints `old` to
`new` without an event of the window system: `.resized` with the new logical size, unless it is the
old one. -/
def sizeNews (subs : List (Sub μ)) (old new : Constraints) : List μ :=
  if extent new == extent old then [] else
  match extent new with
  | some size => Route.subscribed subs ⟨.window (.resized size),false⟩ none
  | none => []

/-- The input as the window's program meets it. A change of the scale alone keeps the size in device
pixels, so the logical size is another one. The program hears it as `.resized` before the view with
the new scale is made. Every other input stays as it is. -/
def State.heed (s : State σ μ lim) (e : HostInput μ ρ) : HostInput μ ρ :=
  match e with
  | .scale _ =>
    match (scaleContext s e).1 with
    | none => e
    | some next =>
      match sizeNews s.subscriptions s.cfg.context.constraints next.constraints with
      | [] => e
      | news => .retry (news.map ({message := ·}))
  | _ => e

/-- What a window is told when a view with a new scale could not be made and its old geometry stays:
the old logical size again, if `heed` told it another one. The drivers that resize and scale in one
input stage the new scale on both sides and restore the geometry themselves. -/
def State.restoredNews (s : State σ μ lim) : List μ :=
  match s.beforeScale with
  | none => []
  | some old =>
    if old.scale == s.cfg.context.scale then []
    else sizeNews s.subscriptions s.cfg.context.constraints old.constraints

/-- The one validated batch admitted for this budget. A change of the scale alone brings
the new logical size (`State.heed`). -/
def receiveInput (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ) : Host.Output μ lim :=
  Host.input {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host s.dispatchHost (s.heed e)

/-- What the input itself refuses is among its errors. -/
theorem receiveInput_refused (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ) :
    (receiveInput p s e).refused.Sublist (receiveInput p s e).errors := Host.input_refused ..

/-- Arming a staged drag preserves the ledger, validation stream and scheduler sample. -/
theorem State.dispatchHost_activation (s : State σ μ lim) :
    s.dispatchHost.route.activation = s.host.route.activation ∧
    s.dispatchHost.route.stream = s.host.route.stream ∧
    s.dispatchHost.clock = s.host.clock :=
  ⟨rfl,rfl,rfl⟩

/-- Neither arming the drag nor substituting resize messages for a scale input
changes the sequence of ledger operations. This includes a failed scale conversion. -/
theorem State.heed_actions (s : State σ μ lim) (i : HostInput μ ρ) :
    Host.actions (ε := ε) s.dispatchHost (s.heed i) = Host.actions s.host i := by
  cases i with
  | scale value =>
    simp only [State.heed]
    split
    · rfl
    · split <;> rfl
  | _ => rfl

/-- The exact activation transition on the original input, before command issue. -/
theorem receiveInput_activation (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ) :
    (receiveInput p s i).state.route.activation =
      (Host.actions (ε := ε) s.host i).foldl (Activation.advance lim) s.host.route.activation := by
  rw [receiveInput,Host.input_activation,State.heed_actions,s.dispatchHost_activation.1]

/-- Only explicit clock inputs can advance the host sample. In particular a
retry on scale conversion cannot move the deadline for a gesture. -/
theorem receiveInput_now (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ) :
    (receiveInput p s i).state.clock.now =
      match i with
      | .clock t => max s.host.clock.now t
      | _ => s.host.clock.now := by
  cases i with
  | clock t => exact Host.clock_now s.cfg.host s.subscriptions s.dispatchHost t .grid
  | scale value =>
    simp only [receiveInput,State.heed]
    split
    · rfl
    · split <;> rfl
  | _ => rfl

/-- The update result and command decisions for this portion. -/
structure Work (σ μ ε : Type) (lim : Limits) where
  state : State σ μ lim
  processed : List μ
  issued : Commands.Output μ ε lim
  errors : List Error
  /-- Those of the errors that refuse a command with an accepting receipt. -/
  refused : List Error := []
  /-- The load of the commands that are new in this portion. -/
  added : Commands.Load := {}

/-- Host time remains uncapped for timers. The independent presentation clock
marks the terminal sample dirty even when it completes the final timeline.
Frames are due on the grid of the interval, unless the host drives them by its display. Tracks
are sampled at the host's own time. -/
def animate (s : State σ μ lim) (input : HostInput μ ρ)
    (accepted : List (μ × Option Animation)) (drive : Scheduler.Drive := .grid) :
    WindowAnimation.State × Bool :=
  let a := s.animation.accept accepted
  match input with
  | .clock now =>
    match drive.pace a.clock s.cfg.host.interval with
    | some pace => a.advance now pace s.cfg.host.frameCap
    | none => ({a with clock := a.clock.tick now},false)
  | .appearance value =>
    ({a with forceReduce := value.reduceMotion},a.forceReduce != value.reduceMotion)
  | _ => (a,false)

/-- Extract drag attempts only from issued privileged requests. A blocked
suffix or rejected token cannot supply a candidate. -/
def dragRequests (issued : Commands.Output μ ε lim) : List (UserActivation × String) :=
  issued.guarded.filterMap fun
    | (token,.startDrag text) => some (token,text)
    | _ => none

/-- Each candidate is an original command with a current activation record. -/
theorem dragRequests_guarded (h : Host.State μ lim) (cs : List (Cmd μ ε))
    (token : UserActivation) (text : String)
    (issued : (token,text) ∈ dragRequests (Commands.run h.route.activation h.route.session h.commands cs)) :
    Cmd.startDrag token text ∈ cs ∧ h.route.activation.accepts lim token := by
  obtain ⟨⟨t,op⟩,mem,eq⟩ := List.mem_filterMap.mp issued
  cases op <;> try contradiction
  cases eq
  exact Commands.guarded_source _ _ none _ _ _ _ mem

private def beginDrag (cfg : Host.Config μ lim) (h : Host.State μ lim)
    (pending : DragDrop.State lim) (text : String) : Result (DragDrop.State lim) := do
  if h.route.dragClaim.isSome then throw (.invalidArgument "drag already claimed this press")
  let some ctx := Route.context (Host.routing cfg []) h.route
    | throw (.invalidArgument "drag requires a presented window")
  DragDrop.start ctx h.route.grab pending text

-- A command-only update may follow another command before a presentation.
-- On a normal input the previous pending drag has already been handed to the
-- router. A release or cancellation must never resurrect it from staging.
private def stageDrags (s : State σ μ lim) (h : Host.State μ lim) (events : List Event)
    (issued : Commands.Output μ ε lim) : DragDrop.State lim × List Error := Id.run do
  let mut pending := if events.isEmpty && h.route.transfer.isNone then s.stagedDrag else none
  let mut errors := []
  for (_,text) in dragRequests issued do
    match beginDrag s.cfg.host h pending text with
    | .ok next => pending := next
    | .error err => errors := err :: errors
  return (pending,errors.reverse)

-- The errors that appear only because of the scroll commands of this portion.
private def scrollRefusals (s : State σ μ lim) (h : Host.State μ lim) (events : List Event)
    (issued : Commands.Output μ ε lim) (animation : WindowAnimation.State) (errors : List Error) :
    List Error :=
  if errors.isEmpty || issued.scrollRequests.isEmpty then [] else
  let alone := s.animation.scroll.update s.host.route h.route events []
    animation.clock.animation animation.forceReduce
  (Commands.failures errors alone.errors).filter Commands.refusable

/-- Restore installed geometry when a staged publication fails. -/
def State.rollbackScale (s : State σ μ lim) : State σ μ lim :=
  {s with cfg.context := s.beforeScale.getD s.cfg.context, beforeScale := none}

-- Consume the old state before invoking any application update. Keep this
-- boundary out of line so that the compiler releases the original record
-- before Snapshot.fold. The host metadata cannot retain the model field.
@[noinline] private def detach (s : State σ μ lim) : σ × State Unit μ lim :=
  (s.model, {s with model := ()})

/-- Run a prefix of the application command stream after retiring completed jobs.
The clipboard keys of a text field come before the commands that the program returns for the same event.
The last focus request wins and is resolved against the final focus scope. -/
def update (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (commands : List (Cmd μ ε))
    (input : HostInput μ ρ := .pump) (drive : Scheduler.Drive := .grid) : Work σ μ ε lim :=
  let portion := Host.drain incoming.state
  let messages := portion.messages
  let (model,s) := detach s
  let batch := Snapshot.fold p model (mode.application messages)
  let h := portion.state
  let fresh := incoming.writes ++ batch.commands
  let issued := Commands.run h.route.activation h.route.session h.commands (commands ++ fresh)
  let (stagedDrag,dragErrors) := stageDrags s h incoming.events issued
  let (tree,errors) := match mode.edit s.tree messages with
    | .ok t => (t,[])
    | .error err => (s.tree,[err])
  let animation := animate s input portion.transactions drive
  let scroll := s.animation.scroll.update s.host.route h.route incoming.events issued.scrollRequests
    animation.1.clock.animation animation.1.forceReduce
  -- Newer edits shadow the correction for the same live owner.
  let writes := {scroll with writes := scroll.writes ++ s.scrollFix}
  let tree := tree.map (writes.applyTo h.route.session)
  let w := incoming.events.foldl window s
  let request := issued.focusRequests.getLast? <|> w.focus
  let current := ControlInput.ofRoute h.route
  let controls := {current with focused := (request.bind h.route.scope.request) <|> current.focused}
  let (scaled,scaleErrors) := scaleContext w input
  let beforeScale := w.beforeScale <|> scaled.map (fun _ => w.cfg.context)
  let controls := if beforeScale.isSome then {controls with pressed := none} else controls
  let ctx := scaled.getD w.cfg.context
  let (env,reflow) := match input with
    | .appearance a => (a.install ctx.env,true)
    | _ => (ctx.env,false)
  let next : State σ μ lim := {w with
    beforeScale
    cfg.target.force := w.cfg.target.force || scaled.isSome
    animation := {animation.1 with scroll := scroll.state}, scrollFix := []
    model := batch.model, host := {h with commands := issued.state}, tree, stagedDrag
    cfg.context := {ctx with controls,env}
    dirty := w.dirty || reflow || scaled.isSome || stagedDrag.isSome || animation.2 || scroll.dirty || !messages.isEmpty || controls != w.cfg.context.controls
    renewal := w.renewal.heard (!messages.isEmpty)
    focus := request
    closing := w.closing || issued.quit || issued.closeWindow}
  { state := next, processed := messages, issued
    errors := errors ++ issued.errors ++ dragErrors ++ scroll.errors ++ scaleErrors
    refused := dragErrors.filter Commands.refusable ++
      scrollRefusals s h incoming.events issued animation.1 scroll.errors
    added := .of fresh }

private theorem scrollRefusals_sublist (s : State σ μ lim) (h : Host.State μ lim)
    (events : List Event) (issued : Commands.Output μ ε lim) (animation : WindowAnimation.State)
    (errors : List Error) :
    (scrollRefusals s h events issued animation errors).Sublist errors := by
  unfold scrollRefusals
  split
  · exact List.nil_sublist _
  · exact List.filter_sublist.trans (Commands.failures_sublist _ _)

/-- Refused commands are reported among the errors, once each and in the same order. -/
theorem update_refused (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (commands : List (Cmd μ ε)) (input : HostInput μ ρ)
    (drive : Scheduler.Drive) :
    let w := update mode p s incoming commands input drive
    (w.issued.errors ++ w.refused).Sublist w.errors := by
  dsimp only [update]
  rw [← List.append_assoc]
  exact (((List.sublist_append_right _ _).append List.filter_sublist).append
    (scrollRefusals_sublist ..)).trans (List.sublist_append_left _ _)

/-- A presentation or shutdown may produce a fresh batch of lifecycle messages. -/
structure Publication (σ μ : Type) (lim : Limits) where
  state : State σ μ lim
  retry : List (Host.Pending μ) := []
  cancelTasks : List TaskId := []
  errors : List Error := []
  blockedSlots : List Nat := []
  ops : Array PresentOp := #[]
  published : Bool := false
  /-- The view was taken away, because the new one could not be made (`withdrawFrame`). -/
  withdrawn : Bool := false

/-- Give a view the keyboard if the program asked for it. The request is answered once. -/
def applyFocus (s : State σ μ lim) : State σ μ lim × List Error :=
  match s.focus with
  | none => (s,[])
  | some id =>
    let r := Route.requestFocus (Host.routing s.cfg.host s.subscriptions) s.host.route id
    ({s with host.route := r.state, focus := none},r.errors)

/-- Candidate front, sampled snapshot and its corresponding animation state. -/
structure Rendered (σ μ ε : Type) (lim : Limits) extends Presentation.Output σ μ ε lim where
  layerCache : Layers.Cache
  animation : WindowAnimation.State
  transitions : Transitions.State
  capture : Option TransitionSource
  scrollFix : List (Lifecycle.Owner × Len)
  errors : List Error

/-- Preview the next lifetime roster without installing it or emitting lifecycle messages. -/
def prospective (s : State σ μ lim) (tree : Retained μ) : Lifecycle.Session μ :=
  Lifecycle.advance s.host.route.session (Lifecycle.roster (some tree))

/-- An unflattened projection paired with the transition composite. The
paint tree at the root of the composite is never used for future capture. -/
structure Prepared (σ μ ε : Type) (lim : Limits) where
  base : WindowAnimation.Output σ μ ε lim
  snapshot : Transactions.Snapshot
  layers : Transitions.State
  composition : Composition
  scroll : ScrollMotion.Output
  controls : WindowAnimation.ControlFrame

/-- What is drawn of the composition. -/
def Prepared.painted (a : Prepared σ μ ε lim) : PaintedTree := a.composition.tree

/-- Pair the matched layout and paint with its current sample attributes. -/
def Prepared.source (a : Prepared σ μ ε lim) (cfg : Snapshot.Context lim) :
    Transitions.Source μ lim :=
  {snapshot := a.snapshot,root := a.base.frame.layout.root,painted := a.controls.painted,
   scale := cfg.scale,clip := cfg.clip}

/-- Keep the clock armed through all finite motion, including interactions. -/
def Prepared.animation (a : Prepared σ μ ε lim) (s : State σ μ lim) : WindowAnimation.State :=
  {a.base.state with scroll := a.scroll.state,controls := a.controls.state}.armAll s.animation.clock a.layers

/-- Publish only live geometry to dispatch, accessibility and lifecycle. The tree carries the composition that is
drawn with it, so a protected button can be judged by what is really painted over it. -/
def Prepared.frame (a : Prepared σ μ ε lim) (s : State σ μ lim) : Snapshot.Frame σ μ ε lim :=
  let root := a.layers.live (a.source s.cfg.context) s.animation.clock.animation s.animation.forceReduce
  let painted := a.painted
  {a.base.frame with layout.root := {root with composition := some a.composition},painted,
                     displayList := painted.displayList,displayList_eq := rfl}

/-- Cache no ghost data. Preserve current entering transforms so an
interrupted entry can exit from exactly the previous presented pose. -/
def Prepared.capture (a : Prepared σ μ ε lim) (s : State σ μ lim) : Option TransitionSource :=
  if needsCapture a.base.frame.tree then
    let table := Transitions.poses a.layers a.snapshot s.animation.clock.animation s.animation.forceReduce
    some {painted := a.controls.painted,scale := s.cfg.context.scale,clip := s.cfg.context.clip,
          insertion := table.pose?}
  else none

/-- Device-space canvas for the entire composed frame. -/
def State.viewport (s : State σ μ lim) : IRect := ⟨0,0,s.cfg.target.w,s.cfg.target.h⟩

/-- The old model snapshot determines identity and trigger changes. The
installed root and its unflattened paint determine actual departure geometry. -/
private def State.selectTransitions (s : State σ μ lim) (src : Transitions.Source μ lim) :
    Result Transitions.State := do
  if s.animation.forceReduce then return {}
  let some prior := s.animation.targets | return {}
  let time := s.animation.clock.animation
  if let some c := s.front.bind Cache.capture then
    let some root := s.host.route.root | throw (.invalidArgument "missing previous transition layout")
    let old : Transitions.Source μ lim :=
      ⟨prior,root,c.painted,c.scale,c.clip,c.insertion⟩
    return ← Transitions.update old src s.transitions time s.animation.pending
  if !s.transitions.incoming.isEmpty || needsCapture src.root.source then
    return ← Transitions.insertions prior src s.transitions time s.animation.pending false
  return s.transitions

/-- Never install stale transitions, including after a clock jump or a
host preference change. The clock used for pruning also samples the frame. -/
def State.stageTransitions (s : State σ μ lim) (src : Transitions.Source μ lim) :
    Result Transitions.State := do
  let selected ← s.selectTransitions src
  return selected.advance s.animation.clock.animation s.animation.forceReduce

/-- Every installed departure has positive remaining duration. -/
theorem State.stageTransitions_ok (s : State σ μ lim) (src : Transitions.Source μ lim)
    (layers : Transitions.State) (h : s.stageTransitions src = .ok layers) :
    (s.animation.forceReduce = true → layers = {}) ∧
    ∀ g ∈ layers.ghosts, s.animation.clock.animation < g.motion.timeline.deadline := by
  simp only [stageTransitions,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  next selected _ =>
    cases h
    refine ⟨fun reduce => by simp [Transitions.State.advance,reduce],?_⟩
    intro g hg
    exact ((selected.mem_advance _ _ g).mp hg).2.2.2

/-- A moving group starts from its sampled attributes. Keep the model
snapshot untouched so interpolation never feeds back into target selection. -/
def State.sampled (s : State σ μ lim) (session : Lifecycle.Session μ)
    (base : WindowAnimation.Output σ μ ε lim) : Result Transactions.Snapshot := do
  if base.state.tracks.isEmpty || (s.transitions.incoming.isEmpty && !needsCapture base.frame.tree) then
    if let some target := base.state.targets then return target
  Transactions.snapshot session base.frame.layout.root s.cfg.context.controls

/-- Revalidate staged scroll motion against the same prospective session
and live geometry that will be installed. Only a corrected position needs
a further retained write. In particular, an in-flight transform may cause
the visible offset to differ without requiring another immediate redraw. -/
def State.repairScroll (s : State σ μ lim) (session : Lifecycle.Session μ)
    (root : LaidOut μ lim) : ScrollMotion.Output := Id.run do
  if s.animation.scroll.tracks.isEmpty then return {state := {}}
  let route := {s.host.route with session,root := some root,shapeless := false,shapeless_ok := by simp}
  let repaired := s.animation.scroll.repair route s.animation.clock.animation s.animation.forceReduce
  let nodes := Focus.nodes root
  let changes := repaired.writes.filter fun (owner,x) =>
    nodes.any fun t => t.id == owner.id && t.source.state != .int x.units
  return {repaired with writes := changes, dirty := !changes.isEmpty}

/-- Prepare one atomic publication including live and retiring paint. -/
def State.prepare (s : State σ μ lim) (target : Snapshot.Frame σ μ ε lim) :
    Result (Prepared σ μ ε lim) := do
  let session := prospective s target.tree
  let base ← s.animation.publish s.cfg.context session target
  let controls ← s.animation.controls.publish s.cfg.controlMotion s.animation.forceReduce
    s.animation.clock.animation session s.cfg.context target.layout.root base.frame
  let snapshot ← s.sampled session base
  let src : Transitions.Source μ lim :=
    {snapshot,root := base.frame.layout.root,painted := controls.painted,
     scale := s.cfg.context.scale,clip := s.cfg.context.clip}
  let layers ← s.stageTransitions src
  let composition ← layers.compose src s.animation.clock.animation s.viewport s.animation.forceReduce
  let scroll := if s.animation.scroll.tracks.isEmpty then {state := {}} else
    s.repairScroll session (layers.live src s.animation.clock.animation s.animation.forceReduce)
  return ⟨base,snapshot,layers,composition,scroll,controls⟩

/-- Successful preparation composes the matched projection, sampled
control paint, lifetime diff and paint submitted for presentation. -/
theorem State.prepare_ok (s : State σ μ lim) (target : Snapshot.Frame σ μ ε lim)
    (a : Prepared σ μ ε lim) (h : s.prepare target = .ok a) :
    s.animation.publish s.cfg.context (prospective s target.tree) target = .ok a.base ∧
    s.animation.controls.publish s.cfg.controlMotion s.animation.forceReduce
      s.animation.clock.animation (prospective s target.tree) s.cfg.context target.layout.root
      a.base.frame = .ok a.controls ∧
    s.sampled (prospective s target.tree) a.base = .ok a.snapshot ∧
    s.stageTransitions (a.source s.cfg.context) = .ok a.layers ∧
    a.layers.paint (a.source s.cfg.context) s.animation.clock.animation s.viewport
      s.animation.forceReduce = .ok a.painted := by
  unfold Transitions.State.paint
  simp only [prepare,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rename_i composed
  exact ⟨by assumption,by assumption,by assumption,by assumption,congrArg (Except.map Composition.tree) composed⟩

/-- The composition of a prepared frame. -/
theorem State.prepare_composes {s : State σ μ lim} {target : Snapshot.Frame σ μ ε lim} {a : Prepared σ μ ε lim}
    (h : s.prepare target = .ok a) : a.layers.compose (a.source s.cfg.context) s.animation.clock.animation s.viewport
      s.animation.forceReduce = .ok a.composition := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; assumption)

/-- The tree carries the composition of this drawing: in the drawing, nothing lies over a view that the composition shows. -/
def Carries (root : LaidOut μ lim) (d : DisplayList) : Prop :=
  ∃ v, root.composition = some v ∧ ∀ id, v.shows id = true → v.Bare d id

/-- A frame carries the composition that it draws. -/
theorem Prepared.frame_carries (a : Prepared σ μ ε lim) (s : State σ μ lim) :
    Carries (a.frame s).layout.root (a.frame s).displayList :=
  ⟨a.composition,rfl,fun _ ok => Composition.shows_bare ok⟩

/-- Derive a model target and rasterize its composited presentation. -/
def render (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) :
    Result (Rendered σ μ ε lim) := do
  let f ← Snapshot.buildWith mode.prepare s.cfg.context p s.tree ⟨s.model,[]⟩
  let a ← s.prepare f
  let old := (s.front.map Cache.layerCache).getD []
  let pair ← Presentation.layerPresent Presentation.dispatchPresent old s.cfg.target
    (s.front.map Cache.toFront) (a.frame s)
  return ⟨pair.1,pair.2,a.animation s,a.layers,a.capture s,a.scroll.writes,a.base.errors ++ a.controls.errors ++ a.scroll.errors⟩

/-- Recover the model and complete presented frame from successful rasterization. -/
theorem render_ok (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (f : Rendered σ μ ε lim) (ok : render mode p s = .ok f) :
    ∃ target a, Snapshot.buildWith mode.prepare s.cfg.context p s.tree ⟨s.model,[]⟩ = .ok target ∧
      s.prepare target = .ok a ∧
      Presentation.present s.cfg.target (s.front.map Cache.toFront) (a.frame s) = .ok f.toOutput ∧
      f.animation = a.animation s ∧ f.transitions = a.layers ∧ f.capture = a.capture s ∧
      f.scrollFix = a.scroll.writes ∧ f.errors = a.base.errors ++ a.controls.errors ++ a.scroll.errors := by
  simp only [render,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,_,by assumption,by assumption,
    Presentation.layerPresent_ok (congrFun (congrFun (congrFun (congrFun
      Presentation.present_eq_dispatchPresent σ) μ) ε) lim) (by assumption),rfl,rfl,rfl,rfl,rfl⟩

-- The only place where the runtime of a window reads the program's subscriptions. The one window of a
-- driver without `Windows` is `.main`. The list that `Windows` hands over has no `.inWindow` left.
/-- Put a picture on the screen and its view into the router. -/
def installFrame (p : Program σ μ ε ρ) (s : State σ μ lim)
    (f : Rendered σ μ ε lim) (bounded : f.front.surface.Bounded lim) :
    Publication σ μ lim :=
  let capture := f.capture
  let subs := Sub.resolve (· == .main) (p.subscriptions s.model)
  let ratio := s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor
  -- The scale goes first, so that a node that appears with this view already finds it in the model.
  let told := Host.enqueue s.dispatchHost (s.scaleNews subs)
  let moved := Host.rescale s.cfg.host s.subscriptions told.state ratio
  let h := Host.present s.cfg.host subs moved.state f.snapshot.layout.root (s.renewal == .due)
  let (next,errors) := applyFocus {s with
    beforeScale := none, host := h.state, stagedDrag := none, animation := f.animation, scrollFix := f.scrollFix, transitions := f.transitions, front := some ⟨f.front,bounded,f.layerCache,capture⟩, tree := some f.snapshot.tree
    subscriptions := subs, reported := if Route.hearsScale subs then some s.cfg.context.scale else none
    title := f.snapshot.title, dirty := false, renewal := s.renewal.shown, cfg.target.force := false}
  -- Layout can move the pointer target or repair focus. Schedule a new frame
  -- if the installed interaction state changed after compiling the last one.
  let stale := ControlInput.ofRoute next.host.route != next.cfg.context.controls
  { state := {next with dirty := stale || !f.scrollFix.isEmpty}, retry := told.retry ++ moved.retry ++ h.retry, errors := f.errors ++ moved.errors ++ h.errors ++ errors, ops := f.ops
    cancelTasks := h.cancelTasks, blockedSlots := h.blockedSlots, published := true }

/-- End a window lifetime, retaining the queued departure callbacks for the
next input budget even when its application continues in other windows. -/
def shutdown (s : State σ μ lim) : Publication σ μ lim :=
  let h := Host.close s.cfg.host s.host
  { state := {s.rollbackScale with
      host := h.state, stagedDrag := none, closed := true, closing := false, dirty := false, focus := none
      tree := none, front := none, animation := {}, scrollFix := [], transitions := {}, subscriptions := [], reported := none, cfg.target.force := false}
    errors := h.errors, cancelTasks := h.cancelTasks, retry := h.retry }

/-- Give up the staged view of a window and keep the one on the screen, with its geometry. If the
program was told the logical size of the new scale, it is told the old one again. -/
def State.keepView (s : State σ μ lim) : Publication σ μ lim :=
  let told := Host.enqueue s.host s.restoredNews
  {state := {s.rollbackScale with host := told.state,dirty := false,cfg.target.force := false}
   retry := told.retry}

-- The view that stays is out of date if a new one was due. Then the router has to know it (`Route.State.behind`).
/-- Keep the view on the screen because the new one cannot be drawn. -/
def failedFrame (s : State σ μ lim) (e : Error) : Publication σ μ lim :=
  let kept := s.keepView
  {kept with
    state := {kept.state with
      host.route.scrollTo := none
      host.route.behind := s.host.route.behind || s.renewal != .done
      transitions := {}, scrollFix := [], animation.scroll := {}, animation.controls := {},
      animation.tracks := [], animation.pending := none, animation.clock.lastFrame := none}
    errors := [e]}

/-- Take the old view away because the new one cannot be drawn. Only its picture stays on the screen. The window is then as if
it had been opened and its first view could not be drawn: events of the window still reach it, a new size or scale draws again,
and nothing else has a target. The departing views send their messages once. Without a view there is nothing to take away, so
a next failure sends none. -/
def withdrawFrame (s : State σ μ lim) (e : Error) : Publication σ μ lim :=
  let h := Host.withdraw s.cfg.host s.host s.restoredNews
  {state := {s.rollbackScale with
      host := h.state,stagedDrag := none,tree := none,front := s.front.map ({· with capture := none})
      animation := {s.animation with
        targets := none,scroll := {},controls := {},tracks := [],pending := none,clock.lastFrame := none}
      transitions := {},scrollFix := [],focus := none,dirty := false,cfg.target.force := false}
   retry := h.retry,cancelTasks := h.cancelTasks,errors := e :: h.errors,withdrawn := true}

/-- Whether the view on the screen has outlived a secret: the program has said something new, and a secret field of this view is
not in it any more. Then the text of that field and what was typed there must not stay.

If the new tree cannot be made, for example because a component fails, nobody knows which fields are gone. Then the answer is no
and the old view stays, with all its texts. -/
def State.outlived (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) : Bool :=
  s.renewal != .done && match s.tree,mode.prepare lim s.tree (p.scene s.model).content with
    | some old,.ok new => old.loses new
    | _,_ => false

/-- What is left if the new view cannot be drawn: the old view, or its picture alone. -/
def fallback (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error) : Publication σ μ lim :=
  if s.outlived mode p then withdrawFrame s e else failedFrame s e

/-- No new view is shown. -/
@[simp] theorem fallback_published (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error) :
    (fallback mode p s e).published = false := by unfold fallback; split <;> rfl

/-- The report says whether the view was taken away. -/
@[simp] theorem fallback_withdrawn (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error) :
    (fallback mode p s e).withdrawn = s.outlived mode p := by
  unfold fallback
  split <;> simp_all [withdrawFrame,failedFrame,State.keepView]

/-- Never publish an intermediate model. Failure preserves the previous front
and does not spin on a permanent layout error. Exposure or update can retry. -/
def publish (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) : Publication σ μ lim :=
  let s := w.state
  if !(incoming.retry.isEmpty && s.host.queue.items.isEmpty) then {state := s, retry := incoming.retry}
  else if s.closed || s.closing then shutdown s
  else if s.dirty || s.cfg.target.force then
    match ok : render mode p s with
    | .error e =>
      fallback mode p s e
    | .ok f => installFrame p s f (by
        obtain ⟨_,_,_,_,h,_⟩ := render_ok mode p s f ok
        exact (Presentation.present_ok _ _ _ _ h).2.2.2.2.1)
  else
    let (next,errors) := applyFocus s
    {state := next, errors}

private def bodyClip (chrome : WindowChrome) (clip : Option Rect) : Rect :=
  chrome.body ∩ clip.getD chrome.body

/-- The trusted bar of a window in full screen. -/
def State.chrome (s : State σ μ lim) : WindowChrome :=
  {size := ⟨s.cfg.context.constraints.minW,s.cfg.context.constraints.minH⟩
   identity := s.cfg.applicationName}

/-- What the bar of a window in full screen paints. -/
def State.bars (s : State σ μ lim) : Result PaintedTree := do
  let v : View Empty := s.chrome.bars
  let measured ← (build (← v.checked lim)).toLayout s.cfg.context.fonts
  (← measured.place (.tight s.chrome.size)).root.paint s.cfg.context.scale

/-- The dispatch root receives the same restriction as the outermost paint
pass, even when the content has moved or explicitly allows overflow. The bars
are painted over everything, so they come last in the composition. -/
def guardRoot (chrome : WindowChrome) (root : LaidOut μ lim) (bars : List DisplayList) : LaidOut μ lim :=
  {root with
    clip := some (bodyClip chrome root.clip)
    composition := root.composition.map fun v => {v with over := v.over ++ bars}}

private theorem allowsRoot {root node : LaidOut μ lim} {as : List (LaidOut μ lim)}
    (r : HitTarget.Route root node as) (p : Point)
    (h : HitTarget.Allows node p) (ha : ∀ a ∈ as, HitTarget.Allows a p) :
    HitTarget.Allows root p := by
  induction r with
  | self => exact h
  | child _ _ ih => exact ih (ha _ List.mem_cons_self) fun _ m => ha _ (List.mem_cons_of_mem _ m)

/-- No acceptance policy can make a live content node hittable in the strip. -/
theorem guardRoot_strip (chrome : WindowChrome) (root : LaidOut μ lim) (bars : List DisplayList)
    (p : Point) (accept : Retained μ → Bool) (hp : chrome.strip.contains p) :
    hitTest (guardRoot chrome root bars) p accept = none := by
  cases h : hitTest (guardRoot chrome root bars) p accept with
  | none => rfl
  | some n =>
    have e := ((HitTarget.hit_iff _ _ _ n).mp h).1
    have a := allowsRoot (HitTarget.route _ _ _ n h) p e.2.2.1 e.2.2.2
    have c := a.2.2.2.2.2.2 (bodyClip chrome root.clip) rfl
    exact False.elim (chrome.separate p ⟨hp,((GRect.contains_inter _ _ _).mp c).1⟩)

/-- Put every layer, including paint captured before entering full screen,
under the current body clip. The new outer group has no content opacity. -/
def guardPaint (chrome : WindowChrome) (scale : Scale) (viewport : IRect)
    (content bars : PaintedTree) : PaintedTree :=
  ⟨{content.root with
     frame := viewport, extent := viewport, clips := false, opacity := 255,
     own := [chrome.composite scale content.displayList bars.displayList], children := #[]},none⟩

/-- The actual submitted paint denotes just the trusted bars on strip pixels. -/
theorem guardPaint_strip (chrome : WindowChrome) (scale : Scale) (viewport : IRect)
    (content bars : PaintedTree) (p : Px) (dst : Rgba) (hv : viewport.contains ⟨p.1,p.2⟩)
    (hp : (scale.snapRectAt ⟨0,0⟩ chrome.strip).contains ⟨p.1,p.2⟩) :
    ⟦(guardPaint chrome scale viewport content bars).displayList⟧ p dst =
      ⟦bars.displayList⟧ p dst := by
  rw [PaintedTree.displayList_eq,DisplayList.denote_clip_rect]
  change (if viewport.contains ⟨p.1,p.2⟩ then
    ⟦DisplayList.container [chrome.composite scale content.displayList bars.displayList]⟧ p dst
    else dst) = _
  rw [Buf.ite_pos hv,DisplayList.denote_cons,DisplayList.denote_empty,chrome.composite_strip _ _ _ _ _ hp]

/-- With the bars over it, the drawing in full screen still shows every view that the composition shows. The canvas of the
content is inside the window and inside the part below the bars. -/
theorem guardPaint_bare (chrome : WindowChrome) (scale : Scale) (viewport : IRect) (v : Composition) (bars : PaintedTree)
    (room : ∀ p, v.canvas.contains p → viewport.contains p ∧ (scale.snapRectAt ⟨0,0⟩ chrome.body).contains p)
    {id : NodeId} (ok : ({v with over := v.over ++ [bars.displayList]} : Composition).shows id = true) :
    ({v with over := v.over ++ [bars.displayList]} : Composition).Bare
      (guardPaint chrome scale viewport v.tree bars).displayList id := by
  obtain ⟨still,path,t,at_,name,solid,draws⟩ := Composition.shows_draws ok
  refine ⟨still,path,t,at_,name,solid,fun p inside => ⟨(draws p inside).1,(draws p inside).2.1,(draws p inside).2.2.1,
    fun dst => ?_⟩⟩
  obtain ⟨c,eq⟩ := (draws p inside).2.2.2 dst
  refine ⟨c,Eq.trans ?_ eq⟩
  have here : v.canvas.contains ⟨p.1,p.2⟩ := (draws p inside).1
  have both := room _ here
  rw [PaintedTree.displayList_eq,DisplayList.denote_clip_rect]
  change (if viewport.contains ⟨p.1,p.2⟩ then
    ⟦DisplayList.container [chrome.composite scale v.tree.displayList bars.displayList]⟧ p dst else dst) = _
  rw [Buf.ite_pos both.1,DisplayList.denote_cons,DisplayList.denote_empty,WindowChrome.composite,DisplayList.denote_cons,
    DisplayList.denote_clip_rect,Buf.ite_pos both.2,v.tree_pixel here,← DisplayList.denote_append]
  rfl

-- Windows.opening and resize supply tight logical sizes. Restrict only the
-- layout context, leaving the actual target and next resize proposal intact.
private def fullScreen (mode : Mode μ) (p : Program Unit μ Empty Unit)
    (s : State Unit μ lim) : Result (Publication Unit μ lim) := do
  let ctx := s.cfg.context
  let chrome := s.chrome
  let body := {s with
    cfg.context.constraints := .tight ⟨chrome.body.width,chrome.body.height⟩
    cfg.context.origin := ⟨0,chrome.body.y0⟩
    cfg.context.clip := some (bodyClip chrome ctx.clip)}
  let f ← Snapshot.buildWith mode.prepare body.cfg.context p s.tree ⟨s.model,[]⟩
  let a ← body.prepare f
  let live := a.frame body
  let bars ← s.bars
  let painted := guardPaint chrome ctx.scale s.viewport live.painted bars
  painted.displayList.validate lim
  let frame := {live with
    layout.root := guardRoot chrome live.layout.root [bars.displayList],
    painted, displayList := painted.displayList, displayList_eq := rfl}
  match ok : Presentation.present s.cfg.target (s.front.map Cache.toFront) frame with
  | .error e => throw e
  | .ok front =>
    let result : Rendered Unit μ Empty lim :=
      ⟨front,[],a.animation body,a.layers,a.capture body,a.scroll.writes,
        a.base.errors ++ a.controls.errors ++ a.scroll.errors⟩
    return installFrame p s result (Presentation.present_ok _ _ _ _ ok).2.2.2.2.1

/-- Publish a slot after its coordinator has drained the complete shared input.
Only this validated scene and its native event subscriptions belong to the slot.
The application model, update function and periodic schedule stay with the caller. -/
def publishWindow (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) : Publication Unit μ lim :=
  let p : Program Unit μ Empty Unit := {
    init := ((),[]), update := fun _ _ => ((),[])
    scene := fun _ => {toWindowSpec := w}, subscriptions := fun _ => subs }
  let issued : Commands.Output μ Empty lim :=
    Commands.run s.host.route.activation s.host.route.session s.host.commands []
  -- Follow the requested flag. There is no separate WM acknowledgement
  -- in this input protocol. Entering is protected from the first publication.
  if w.options.fullScreen && s.host.queue.items.isEmpty && !s.closed && !s.closing &&
      (s.dirty || s.cfg.target.force) then
    match fullScreen mode p s with
    | .ok out => out
    | .error e => fallback mode p s e
  else publish mode p {state := s.host} ⟨s,[],issued,[],[],{}⟩

/-- Schedule actual remaining work. Pending commands wait on capacity changes. -/
def schedule (s : State σ μ lim) (retry : List (Host.Pending μ)) : Scheduler.Plan :=
  s.animation.planAll s.transitions (s.animation.clock.gridPace s.cfg.host.interval)
    (Host.plan s.cfg.host s.subscriptions s.host s.dirty (!retry.isEmpty))

/-- The paste into a text field that is open for the host: the one of this input, or the one that waited.
Only the newest counts, because the router has forgotten the others. -/
def openPaste (s : State σ μ lim) (incoming : Host.Output μ lim) : Option Nat :=
  incoming.reads.getLast? <|> s.paste

/-- Assemble the ordered host transcript and the next window state. A paste comes after all commands
that were there before it. So it waits while one of them waits. -/
def finish (incoming : Host.Output μ lim) (w : Work σ μ ε lim)
    (post : Publication σ μ lim) : State σ μ lim × HostOutput μ ε :=
  let plan := schedule post.state post.retry
  let issued := w.issued
  let done := post.state.closed && post.state.host.queue.items.isEmpty && post.retry.isEmpty &&
    issued.retry.isEmpty
  -- Asked last, so it is the answer for the view and the place that this step leaves behind, whether
  -- or not anything was drawn.
  let shape := post.state.pointer
  let told := post.state.closed || shape == post.state.pointed
  let paste := openPaste post.state incoming
  let (now,later) := if issued.retry.isEmpty then (paste.toList,none) else ([],paste)
  ({post.state with pointed := shape, paste := later},{
    present := post.ops, published := post.published, withdrawn := post.withdrawn
    effects := issued.effects.toArray, tasks := issued.tasks.toArray
    cancelTasks := incoming.cancelTasks ++ post.cancelTasks
    records := issued.records ++ now.map .paste, retryCommands := issued.retry, retry := post.retry
    processed := w.processed, events := incoming.events, errors := incoming.errors ++ w.errors ++ post.errors
    blockedSlots := incoming.blockedSlots ++ post.blockedSlots
    frame := plan.frame, wakeAt := plan.wakeAt, exit := if done then some 0 else none
    refused := incoming.refused ++ w.refused, pointer := if told then none else some shape
    added := w.added })

/-- One input or continuation and at most one budget of messages.
The optional commands are the caller's previously unissued suffix. -/
def stepWith (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (commands : List (Cmd μ ε) := []) : State σ μ lim × HostOutput μ ε :=
  let incoming := receiveInput p s e
  let w := update mode p s incoming commands e
  finish incoming w (publish mode p incoming w)

/-- Start from a separately supplied model and commands instead of retaining
the live model in Program.init. Supply a fresh model, keep only the returned
state, and avoid capturing it in subscriptions, views or commands (R-NES-4). -/
def startOwned (p : Program σ μ ε ρ) (cfg : Config μ lim) (model : σ)
    (commands : List (Cmd μ ε) := []) (mode : Mode μ := .ordinary) :
    State σ μ lim × HostOutput μ ε :=
  stepWith mode p {cfg,model,dirty := true} .pump commands

/-- Start with the program's initial model and initial commands exactly once. -/
def startWith (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim) :
    State σ μ lim × HostOutput μ ε :=
  let (model,commands) := p.init
  startOwned p cfg model commands mode

/-- Start an ordinary program and send its first frame to the host. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) : State σ μ lim × HostOutput μ ε :=
  startWith .ordinary p cfg

/-- Start a program containing typed local state. -/
def startLocal (p : Program σ (LocalMsg μ) ε ρ) (cfg : Config (LocalMsg μ) lim) :
    State σ (LocalMsg μ) lim × HostOutput (LocalMsg μ) ε :=
  startWith .localState p cfg

/-- Pure step for an ordinary program. -/
def step (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
    (commands : List (Cmd μ ε) := []) : State σ μ lim × HostOutput μ ε :=
  stepWith .ordinary p s e commands

/-- Pure step for a program containing typed local state. -/
def stepLocal (p : Program σ (LocalMsg μ) ε ρ) (s : State σ (LocalMsg μ) lim)
    (e : HostInput (LocalMsg μ) ρ) (commands : List (Cmd (LocalMsg μ) ε) := []) :
    State σ (LocalMsg μ) lim × HostOutput (LocalMsg μ) ε :=
  stepWith .localState p s e commands

/-- The producer must finish these continuations before taking fresh input.
Pass the previous output's command suffix on every step. Shutdown releases
command capacity, so a blocked suffix can resume immediately after closing. -/
def continuation (s : State σ μ lim) (out : HostOutput μ ε) : Option (HostInput μ ρ) :=
  if !out.retry.isEmpty then some (.retry out.retry)
  else if !s.host.queue.items.isEmpty || (s.closed && !out.retryCommands.isEmpty) then some .pump
  else none

private theorem focus_model (s : State σ μ lim) : (applyFocus s).1.model = s.model := by
  unfold applyFocus
  split <;> rfl

/-- Focus, presentation, failure and close preserve the model produced by update. -/
theorem publish_model (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) : (publish mode p incoming w).state.model = w.state.model := by
  simp only [publish]
  split
  · rfl
  split
  · rfl
  split
  · split
    · unfold fallback; split <;> rfl
    · simp only [installFrame,focus_model]
  · exact focus_model _

private theorem focus_paste (s : State σ μ lim) : (applyFocus s).1.paste = s.paste := by
  unfold applyFocus
  split <;> rfl

-- Only `finish` changes which paste waits.
private theorem publish_paste (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ) :
    (publish mode p incoming (update mode p s incoming cs e)).state.paste = s.paste := by
  have kept (events : List Event) (t : State Unit μ lim) : (events.foldl window t).paste = t.paste := by
    induction events generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      unfold window
      split <;> rfl
  have before : (update mode p s incoming cs e).state.paste = s.paste := kept incoming.events (detach s).2
  rw [← before]
  simp only [publish]
  split
  · rfl
  split
  · rfl
  split
  · split
    · unfold fallback; split <;> rfl
    · simp only [installFrame,focus_paste]
  · exact focus_paste _

/-- Exact records and waiting slot after publication and finish, whatever the router made of the input. A failed
frame or shutdown cannot change the command decisions. A pending field paste
appears once, at the end, only when no command is blocked. -/
theorem finish_receipts (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ) :
    let w := update mode p s incoming cs e
    let (next,out) := finish incoming w (publish mode p incoming w)
    out.retryCommands = w.issued.retry ∧
    out.records = w.issued.records ++
      (if w.issued.retry.isEmpty then (openPaste s incoming).toList else []).map .paste ∧
    next.paste = if w.issued.retry.isEmpty then none else openPaste s incoming := by
  let w := update mode p s incoming cs e
  let r := finish incoming w (publish mode p incoming w)
  have waits : openPaste (publish mode p incoming w).state incoming = openPaste s incoming := by
    unfold openPaste
    rw [publish_paste mode p s incoming cs e]
  refine ⟨rfl,?_,?_⟩
  · change r.2.records = w.issued.records ++
      (if w.issued.retry.isEmpty then (openPaste s incoming).toList else []).map .paste
    rw [← waits]
    show w.issued.records ++ (if w.issued.retry.isEmpty then _ else _ : List Nat × Option Nat).1.map .paste = _
    split <;> rfl
  · change r.1.paste = if w.issued.retry.isEmpty then none else openPaste s incoming
    rw [← waits]
    show (if w.issued.retry.isEmpty then _ else _ : List Nat × Option Nat).2 = _
    split <;> rfl

/-- The same for one step. -/
theorem step_receipts (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let incoming := receiveInput p s e
    let w := update mode p s incoming cs e
    let (next,out) := stepWith mode p s e cs
    out.retryCommands = w.issued.retry ∧
    out.records = w.issued.records ++
      (if w.issued.retry.isEmpty then (openPaste s incoming).toList else []).map .paste ∧
    next.paste = if w.issued.retry.isEmpty then none else openPaste s incoming :=
  finish_receipts mode p s (receiveInput p s e) cs e

/-! ### What waits for the host (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- The load of a queue of commands. The proof makes a stale count impossible. -/
abbrev Weight (commands : List (Cmd μ ε)) := {l : Commands.Load // l = .of commands}

/-- There is one count for a queue. -/
instance (commands : List (Cmd μ ε)) : Subsingleton (Weight commands) :=
  ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩

/-- The count from the queue itself. -/
def Weight.count (commands : List (Cmd μ ε)) : Weight commands := ⟨.of commands,rfl⟩

/-- The account of a step that got `waiting`: those and the added commands are the ones with a receipt and
the ones that wait now. -/
def Balanced (waiting : List (Cmd μ ε)) (out : HostOutput μ ε) : Prop :=
  (Commands.Load.of waiting).plus out.added =
    .of ((Commands.commanded out.records).map Commands.Receipt.command ++ out.retryCommands)

/-- Every budget is balanced, whatever the router made of the input. -/
theorem finish_balanced (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ) :
    let w := update mode p s incoming cs e
    Balanced cs (finish incoming w (publish mode p incoming w)).2 := by
  intro w
  let out := (finish incoming w (publish mode p incoming w)).2
  have retry : out.retryCommands = w.issued.retry := rfl
  have records : out.records = w.issued.records ++
      (if w.issued.retry.isEmpty then (openPaste s incoming).toList else []).map .paste :=
    (finish_receipts mode p s incoming cs e).2.1
  have own : ∀ r ∈ w.issued.records, r.request.ticket? = none :=
    fun r mem => Commands.run_ticket _ _ _ _ _ r mem
  have all : w.issued.commands = cs ++ (incoming.writes ++ (Snapshot.fold p (detach s).1
      (mode.application (Host.drain incoming.state).messages)).commands) := (Commands.transcript ..).1
  show (Commands.Load.of cs).plus w.added = .of (_ ++ out.retryCommands)
  rw [records,retry,Commands.commanded_append _ _ own]
  exact (Commands.Load.of_append ..).symm.trans (congrArg _ all.symm)

/-- So is every step. -/
theorem step_balanced (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
    (cs : List (Cmd μ ε)) : Balanced cs (stepWith mode p s e cs).2 :=
  finish_balanced mode p s (receiveInput p s e) cs e

/-- The load after a balanced step. Only what came and what was decided is counted, never what waits. -/
def Weight.next {waiting : List (Cmd μ ε)} (w : Weight waiting) {out : HostOutput μ ε}
    (balanced : Balanced waiting out) : Weight out.retryCommands :=
  ⟨(w.val.plus out.added).settle out.records,by
    rw [w.property,balanced,Commands.Load.settle_eq,Commands.Load.foldl_drop]⟩

/-- What the host of one window checks after every step, before it keeps the state or carries out the output:
the receipts of this step and the commands that wait, by number and text (`Limits.commands`,
`Limits.commandBytes`), and the user activations (`Limits.activations`). The messages that found no room in the
queue and the subscriptions (`Sub.total`) are at most `Limits.nodes` each, because every node of a view can send
some and no smaller limit has room for all of them. It is `Windows.Machine.allow` for one
window. Over a limit nothing is cut: the host refuses the whole step with the error. The program has
already built its lists by then, so this limits what is kept and not what an update function allocates. -/
def allow (s : State σ μ lim) (out : HostOutput μ ε) (weight : Weight out.retryCommands := .count _) :
    Result Unit :=
  Commands.Demand.check {
    load := out.records.foldl (fun l r => l.add r.command) weight.val
    activations := s.host.route.activation.size
    messages := out.retry.length
    subscriptions := Sub.total s.subscriptions} lim

/-- What the limits allow the host of one window to keep between two steps: the state, the commands that wait
and the messages that found no room in the queue. -/
structure Fits (s : State σ μ lim) (waiting : List (Cmd μ ε)) (left : List (Host.Pending μ)) : Prop where
  count : waiting.length ≤ lim.commands
  bytes : (waiting.map Commands.bytes).sum ≤ lim.commandBytes
  activations : s.host.route.activation.size ≤ lim.activations
  messages : left.length ≤ lim.nodes
  subscriptions : Sub.total s.subscriptions ≤ lim.nodes

/-- It fits also when nothing is left over. -/
theorem Fits.drained {s : State σ μ lim} {waiting : List (Cmd μ ε)} {left : List (Host.Pending μ)}
    (h : Fits s waiting left) : Fits s waiting [] :=
  {h with messages := Nat.zero_le _}

/-- The continuation of a step brings back exactly the messages that found no room. -/
theorem continuation_unread (s : State σ μ lim) (out : HostOutput μ ε) :
    HostInput.leftover (continuation (ρ := ρ) s out) = out.retry := by
  unfold continuation HostInput.leftover
  split
  · rfl
  · rename_i none
    have none : out.retry = [] := by simpa using none
    split <;> simp [none,HostInput.unread]

/-- When a step is allowed. -/
theorem allow_iff (s : State σ μ lim) (out : HostOutput μ ε) (w : Weight out.retryCommands) :
    allow s out w = .ok () ↔
      out.retryCommands.length + out.records.length ≤ lim.commands ∧
      (out.retryCommands.map Commands.bytes).sum +
        (out.records.map fun r => Commands.bytes r.command).sum ≤ lim.commandBytes ∧
      s.host.route.activation.size ≤ lim.activations ∧
      out.retry.length ≤ lim.nodes ∧ Sub.total s.subscriptions ≤ lim.nodes := by
  have load : out.records.foldl (fun l r => l.add r.command) w.val =
      ⟨out.retryCommands.length + out.records.length,(out.retryCommands.map Commands.bytes).sum +
        (out.records.map fun r => Commands.bytes r.command).sum⟩ := by
    have h := Commands.Load.foldl_add w.val (out.records.map (·.command))
    rw [List.foldl_map] at h
    rw [h,w.property]
    simp [Commands.Load.of,Function.comp_def]
  unfold allow
  rw [Commands.Demand.check_iff,load]

/-- What is allowed fits. -/
theorem allow_fits {s : State σ μ lim} {out : HostOutput μ ε} {w : Weight out.retryCommands}
    (ok : allow s out w = .ok ()) : Fits s out.retryCommands out.retry := by
  obtain ⟨a,b,c,d,e⟩ := (allow_iff s out w).mp ok
  exact ⟨by omega,by omega,c,d,e⟩

/-- A refusal is a limit error that says which limit, and it is right. -/
theorem allow_error {s : State σ μ lim} {out : HostOutput μ ε} {w : Weight out.retryCommands} {e : Error}
    (failed : allow s out w = .error e) :
    ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧ lim.get kind < n ∧
      (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations ∨ kind = .nodes) :=
  Commands.Demand.check_error failed

/-- `allow` with the one turn that no host refuses, so that no end fails for a limit: the one with the last
output. A turn after the window is gone is asked like any other. -/
def permit (s : State σ μ lim) (out : HostOutput μ ε) (weight : Weight out.retryCommands := .count _) :
    Result Unit :=
  if out.exit.isNone then allow s out weight else .ok ()

/-- When a turn is admitted. -/
theorem permit_iff (s : State σ μ lim) (out : HostOutput μ ε) (w : Weight out.retryCommands) :
    permit s out w = .ok () ↔ (out.exit = none → allow s out w = .ok ()) := by
  unfold permit
  cases out.exit <;> simp

/-- What is admitted before the last output fits. -/
theorem permit_fits {s : State σ μ lim} {out : HostOutput μ ε} {w : Weight out.retryCommands}
    (ok : permit s out w = .ok ()) (more : out.exit = none) :
    Fits s out.retryCommands out.retry := allow_fits ((permit_iff ..).mp ok more)

/-- A refusal is that of `allow`, before the last output. -/
theorem permit_error {s : State σ μ lim} {out : HostOutput μ ε} {w : Weight out.retryCommands}
    {e : Error} (failed : permit s out w = .error e) : out.exit = none ∧ allow s out w = .error e := by
  unfold permit at failed
  cases h : out.exit <;> simp_all

/-- Each receipt of a step is that of a command, or it is the open paste. -/
theorem step_records (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    ∀ r ∈ (stepWith mode p s e cs).2.records,
      r ∈ (update mode p s (receiveInput p s e) cs e).issued.records ∨
        ∃ ticket, openPaste s (receiveInput p s e) = some ticket ∧ r = .paste ticket := by
  intro r mem
  have waits : openPaste (publish mode p (receiveInput p s e)
      (update mode p s (receiveInput p s e) cs e)).state (receiveInput p s e) =
      openPaste s (receiveInput p s e) := by
    unfold openPaste
    rw [publish_paste mode p s _ cs e]
  rcases List.mem_append.mp mem with mem | mem
  · exact .inl mem
  · obtain ⟨ticket,here,rfl⟩ := List.mem_map.mp mem
    refine .inr ⟨ticket,?_,rfl⟩
    rw [← waits]
    change ticket ∈ (if (update mode p s (receiveInput p s e) cs e).issued.retry.isEmpty then _ else _ :
      List Nat × Option Nat).1 at here
    split at here
    · exact Option.mem_toList.mp here
    · cases here

/-- The step implements the reference left fold. Issued commands followed by
the deferred suffix recover all earlier retries, then what the keys for copy and cut in a text field ask
for, then all new commands of the program, in order. A paste into a text field is no command. Its request
comes last, once no command waits. -/
theorem step_order (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let result := stepWith mode p s e cs
    let out := result.2
    let batch := (mode.application out.processed).foldl (Snapshot.update p) ⟨s.model,[]⟩
    result.1.model = batch.model ∧
    (∃ issued, (∀ r ∈ issued, r.request.ticket? = none) ∧
      (if out.retryCommands.isEmpty then
        out.records = issued ++ (openPaste s (receiveInput p s e)).toList.map .paste ∧ result.1.paste = none
       else out.records = issued ∧ result.1.paste = openPaste s (receiveInput p s e)) ∧
      issued.map Commands.Receipt.command ++ out.retryCommands =
        cs ++ ((receiveInput p s e).writes ++ batch.commands)) ∧
    out.effects.toList = out.records.filterMap (fun r => Commands.effect? r.request) ∧
    out.tasks.toList = out.records.filterMap (fun r => Commands.task? r.request) ∧
    out.effects.toList.map Prod.snd =
      (out.records.map Commands.Receipt.command).filterMap Commands.appEffect := by
  let incoming := receiveInput p s e
  let w := update mode p s incoming cs e
  let h := (Host.drain incoming.state).state
  let batch := Snapshot.fold p s.model (mode.application w.processed)
  have t := Commands.transcript h.route.activation h.route.session none h.commands
    (cs ++ (incoming.writes ++ batch.commands))
  have a := Commands.host_order h.route.activation h.route.session none h.commands
    (cs ++ (incoming.writes ++ batch.commands))
  change (publish mode p incoming w).state.model =
    ((mode.application w.processed).foldl (Snapshot.update p) ⟨s.model,[]⟩).model ∧
    (∃ issued, (∀ r ∈ issued, r.request.ticket? = none) ∧
      (if w.issued.retry.isEmpty then
        (stepWith mode p s e cs).2.records = issued ++ (openPaste s incoming).toList.map .paste ∧
          (stepWith mode p s e cs).1.paste = none
       else (stepWith mode p s e cs).2.records = issued ∧
          (stepWith mode p s e cs).1.paste = openPaste s incoming) ∧
      issued.map Commands.Receipt.command ++ w.issued.retry = cs ++ (incoming.writes ++
        ((mode.application w.processed).foldl (Snapshot.update p) ⟨s.model,[]⟩).commands)) ∧
    w.issued.effects.toArray.toList = _ ∧
    w.issued.tasks.toArray.toList = _ ∧
    w.issued.effects.toArray.toList.map Prod.snd = _
  have made : (stepWith mode p s e cs).2.records = w.issued.records ++
      (if w.issued.retry.isEmpty then (openPaste s incoming).toList else []).map .paste :=
    (step_receipts mode p s e cs).2.1
  have later : (stepWith mode p s e cs).1.paste =
      if w.issued.retry.isEmpty then none else openPaste s incoming :=
    (step_receipts mode p s e cs).2.2
  have none (β : Type) (f : Commands.Receipt μ ε → Option β) (h : ∀ t, f (.paste t) = none) (ts : List Nat) :
      (ts.map Commands.Receipt.paste).filterMap f = [] := by
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [List.map_cons,List.filterMap_cons,h,ih]
  rw [publish_model,← Snapshot.fold_eq, List.toList_toArray,List.toList_toArray,made,later]
  refine ⟨rfl,⟨w.issued.records,Commands.run_ticket _ _ _ _ _,?_,t.1⟩,?_,?_,?_⟩
  · split <;> simp
  · rw [List.filterMap_append,none _ _ fun _ => rfl,List.append_nil]; rfl
  · rw [List.filterMap_append,none _ _ fun _ => rfl,List.append_nil]; rfl
  · rw [List.map_append,List.filterMap_append,List.filterMap_map (l := List.map _ _),
      none _ _ fun _ => rfl,List.append_nil]
    exact a.2.2

/-- The queue after admission partitions exactly at the configured message
budget. Revoked callbacks consume a slot without reaching the program. -/
theorem step_budget (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let incoming := receiveInput p s e
    let part := Host.drain incoming.state
    let out := (stepWith mode p s e cs).2
    out.processed = part.messages ∧ out.processed.length ≤ lim.msgsPerFrame ∧
    (mode.application out.processed).length ≤ lim.msgsPerFrame ∧
    part.items.toList ++ part.state.queue.items.toList = incoming.state.queue.items.toList := by
  have ord := Host.drain_order (receiveInput p s e).state
  refine ⟨rfl,ord.2,?_,ord.1⟩
  cases mode with
  | ordinary => exact ord.2
  | localState => exact Nat.le_trans (List.length_filter_le ..) ord.2

/-- As long as this input has any work left, keep the exact pending suffix
and queue, the previous display and the same live routing tree. -/
theorem step_defer (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let incoming := receiveInput p s e
    let part := Host.drain incoming.state
    let result := stepWith mode p s e cs
    (!(incoming.retry.isEmpty && part.state.queue.items.isEmpty)) →
      result.2.published = false ∧ result.2.present = #[] ∧
      result.1.host.queue = part.state.queue ∧ result.2.retry = incoming.retry ∧
      result.1.host.route = incoming.state.route ∧ result.1.front = s.front := by
  let incoming := receiveInput p s e
  let w := update mode p s incoming cs e
  intro original part result pending
  have more : (!(incoming.retry.isEmpty && w.state.host.queue.items.isEmpty)) = true := pending
  have held : ∀ t : State Unit μ lim, (incoming.events.foldl window t).front = t.front := by
    intro t
    clear pending more
    generalize incoming.events = events
    induction events generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      unfold window
      split <;> rfl
  have h : publish mode p incoming w = {state := w.state, retry := incoming.retry} := by
    simp only [publish,more,↓reduceIte]
  dsimp only [result,stepWith,finish]
  rw [show publish mode p (receiveInput p s e) (update mode p s (receiveInput p s e) cs e) = _ from h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,held (detach s).2⟩

/-- A deferred publication retains the most recent explicit request, even
when a later portion contains only plain messages. -/
theorem step_pending (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let incoming := receiveInput p s e
    let part := Host.drain incoming.state
    let next := (stepWith mode p s e cs).1
    (!(incoming.retry.isEmpty && part.state.queue.items.isEmpty)) →
      next.animation.pending = (s.animation.accept part.transactions).pending := by
  intro incoming part next more
  let w := update mode p s incoming cs e
  have h : publish mode p incoming w = {state := w.state, retry := incoming.retry} := by
    have hm : (!(incoming.retry.isEmpty && w.state.host.queue.items.isEmpty)) = true := more
    simp only [publish,hm,↓reduceIte]
  change (publish mode p incoming w).state.animation.pending = _
  rw [h]
  change (animate (detach s).2 e part.transactions).1.pending = _
  cases e <;> rfl

/-- A window asks for a frame exactly when it is dirty, has messages or something moves. Without
timer and gesture deadlines it asks for no wake either. -/
theorem schedule_demand (n : State σ μ lim) (r : List (Host.Pending μ)) :
    (schedule n r).frame = (n.dirty || (!r.isEmpty || !n.host.queue.items.isEmpty) ||
      Host.animation n.subscriptions ||
      Scheduler.running n.animation.clock (n.animation.allDeadlines n.transitions)) ∧
    ((schedule n r).frame = false → n.host.commands.timers.deadline = none →
      Route.deadline n.host.route = none → (schedule n r).wakeAt = none) := by
  unfold schedule WindowAnimation.State.planAll Scheduler.planTracks
  split
  · rename_i active
    simp [active]
  rename_i inactive
  simp only [Bool.not_eq_true] at inactive
  simp only [inactive,Bool.or_false]
  unfold Host.plan
  split
  · constructor
    · rfl
    · simp only [Scheduler.plan,Bool.or_eq_false_iff]
      rintro ⟨⟨dirty,pending⟩,anim⟩ deadline _
      simp [deadline,dirty,pending,anim]
  · constructor
    · rfl
    · rename_i t h
      intro _ _ impossible
      rw [impossible] at h
      contradiction

/-- Exact demand after processing. An idle app schedules neither a frame nor
a wake unless a timer or a gesture has its own deadline. -/
theorem step_schedule (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let (next,out) := stepWith mode p s e cs
    out.frame = (next.dirty || (!out.retry.isEmpty || !next.host.queue.items.isEmpty) ||
      Host.animation next.subscriptions ||
      Scheduler.running next.animation.clock (next.animation.allDeadlines next.transitions)) ∧
    (out.frame = false → next.host.commands.timers.deadline = none →
      Route.deadline next.host.route = none → out.wakeAt = none) :=
  schedule_demand _ _

/-- The step stores only bounded queues, timers, pending requests and front bytes. -/
theorem step_bounds (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let n := (stepWith mode p s e cs).1
    n.host.queue.items.size ≤ lim.eventQueue ∧
    n.host.commands.timers.entries.length ≤ lim.eventQueue ∧
    n.host.commands.jobs.length ≤ lim.eventQueue ∧
    n.host.commands.effects.length ≤ lim.eventQueue ∧
    ∀ b, n.front = some b → b.surface.bytes.size = 4 * b.surface.w * b.surface.h ∧
      b.surface.bytes.size ≤ 4 * lim.side * lim.side := by
  let n := (stepWith mode p s e cs).1
  exact ⟨n.host.queue.bounded,n.host.commands.timers.bounded,n.host.commands.jobsBound,
    n.host.commands.effectsBound,fun b _ => Surface.size_le_of_bounded b.bounded⟩

/-- Installing an explicit focus command preserves the published presentation. -/
private theorem focus_root (s : State σ μ lim) :
    (applyFocus s).1.host.route.root = s.host.route.root := by
  unfold applyFocus
  split
  · rfl
  · exact Route.requestFocus_root _ _ _

private theorem focus_registration (s : State σ μ lim) :
    (applyFocus s).1.host.route.scope = s.host.route.scope ∧
    (applyFocus s).1.host.route.session = s.host.route.session := by
  unfold applyFocus
  split
  · exact ⟨rfl,rfl⟩
  · exact Route.requestFocus_registration _ _ _

private theorem focus_presentation (st : State σ μ lim) :
    (applyFocus st).1.title = st.title ∧ (applyFocus st).1.tree = st.tree ∧
    (applyFocus st).1.front = st.front ∧ (applyFocus st).1.animation = st.animation ∧
    (applyFocus st).1.transitions = st.transitions := by
  unfold applyFocus
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- A publication after all messages installs one prepared frame of the staged model: the tree for
input, the title, the pixels and the native operations all belong to it. -/
theorem publish_snapshot (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) :
    let post := publish mode p incoming w
    post.published →
      (incoming.retry.isEmpty && w.state.host.queue.items.isEmpty) = true ∧
      ∃ (f : Snapshot.Frame σ μ ε lim) (a : Prepared σ μ ε lim),
        Snapshot.buildWith mode.prepare w.state.cfg.context p w.state.tree
          ⟨post.state.model,[]⟩ = .ok f ∧
        w.state.prepare f = .ok a ∧
        post.state.animation = a.animation w.state ∧ post.state.transitions = a.layers ∧
        post.state.host.route.root = some (a.frame w.state).layout.root ∧
        post.state.host.route.scope = Focus.Scope.ofTree (a.frame w.state).layout.root
          (Host.routing w.state.cfg.host (p.subscriptions w.state.model)).focusable ∧
        post.state.host.route.session =
          (Lifecycle.step w.state.host.route.session (some (a.frame w.state).layout.root.source)).1 ∧
        post.state.title = (p.scene post.state.model).title ∧ post.state.tree = some f.tree ∧
        ∃ b, post.state.front = some b ∧ b.capture = a.capture w.state ∧
          b.surface = Presentation.fresh w.state.cfg.target (a.frame w.state).displayList ∧
          post.ops = Presentation.upload w.state.cfg.target.format b.surface
            (Presentation.dirty w.state.cfg.target (w.state.front.map Cache.toFront)
              (a.frame w.state).displayList) := by
  intro post
  have model := publish_model mode p incoming w
  unfold post
  rw [model]
  simp only [publish]
  split
  · intro h; contradiction
  next settled =>
    split
    · intro h; contradiction
    split
    · split
      · intro h; rw [fallback_published] at h; contradiction
      next out ok =>
        intro _
        have valid : (incoming.retry.isEmpty && w.state.host.queue.items.isEmpty) = true := by
          simpa using settled
        refine ⟨valid,?_⟩
        obtain ⟨f,a,built,animated,accepted,ha,ht,hc,_⟩ := render_ok mode p w.state out ok
        have info := Presentation.present_ok _ _ _ _ accepted
        have scene := Snapshot.buildWith_ok _ _ _ _ _ _ built
        obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ (w.state.prepare_ok f a animated).1
        obtain ⟨_,tree,title,_,_⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
        simp only [installFrame,(focus_presentation _).1,(focus_presentation _).2.1,(focus_presentation _).2.2.1,
          (focus_presentation _).2.2.2.1,(focus_presentation _).2.2.2.2,focus_root,
          (focus_registration _).1,(focus_registration _).2,
          Host.present_root,(Host.present_registration _ _ _ _).1,
          (Host.present_registration _ _ _ _).2,(Host.rescale_preserves _ _ _ _).2.1,info.1]
        refine ⟨f,a,built,animated,ha,ht,rfl,rfl,rfl,title.trans scene.2.1,congrArg some tree,_,rfl,hc,
          info.2.2.2.1,?_⟩
        simp only [info.2.2.2.2.2.2.2,info.2.2.2.1,info.2.2.2.2.2.2.1]
    · intro h; contradiction

/-- Publication certifies a single scene from the staged model, the resulting
layout and paint, and the exact native operations for its reference pixels. -/
theorem step_snapshot (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let incoming := receiveInput p s e
    let w := update mode p s incoming cs e
    let (n,out) := stepWith mode p s e cs
    out.published →
      incoming.take.2.settled ∧
      ∃ (f : Snapshot.Frame σ μ ε lim) (a : Prepared σ μ ε lim),
        Snapshot.buildWith mode.prepare w.state.cfg.context p w.state.tree
          ⟨n.model,[]⟩ = .ok f ∧
        w.state.prepare f = .ok a ∧
        n.animation = a.animation w.state ∧ n.transitions = a.layers ∧
        n.host.route.root = some (a.frame w.state).layout.root ∧
        n.host.route.scope = Focus.Scope.ofTree (a.frame w.state).layout.root
          (Host.routing w.state.cfg.host (p.subscriptions w.state.model)).focusable ∧
        n.host.route.session =
          (Lifecycle.step w.state.host.route.session (some (a.frame w.state).layout.root.source)).1 ∧
        n.title = (p.scene n.model).title ∧ n.tree = some f.tree ∧
        ∃ b, n.front = some b ∧ b.capture = a.capture w.state ∧
          b.surface = Presentation.fresh w.state.cfg.target (a.frame w.state).displayList ∧
          out.present = Presentation.upload w.state.cfg.target.format b.surface
            (Presentation.dirty w.state.cfg.target (w.state.front.map Cache.toFront)
              (a.frame w.state).displayList) :=
  publish_snapshot mode p (receiveInput p s e) (update mode p s (receiveInput p s e) cs e)

/-- The program that draws one declared window of the shared model. -/
def windowProgram (w : WindowSpec μ) (subs : List (Sub μ)) : Program Unit μ Empty Unit where
  init := ((),[])
  update := fun _ _ => ((),[])
  scene := fun _ => {toWindowSpec := w}
  subscriptions := fun _ => subs

/-- What one drawn window shows and what it reacts to. In full screen a trusted bar lies over the
content, and the content is cut to the part below it, for paint and for input alike. -/
structure WindowFrame (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ))
    (post : Publication Unit μ lim) where
  /-- The state that was drawn: `s`, or in full screen `s` with the room below the bar. -/
  drawn : State Unit μ lim
  target : Snapshot.Frame Unit μ Empty lim
  prepared : Prepared Unit μ Empty lim
  built : Snapshot.buildWith mode.prepare drawn.cfg.context (windowProgram w subs) s.tree ⟨s.model,[]⟩ = .ok target
  animated : drawn.prepare target = .ok prepared
  /-- The tree for input and the painted content before the bar is added. -/
  root : LaidOut μ lim
  paint : DisplayList
  content : (drawn = s ∧ root = (prepared.frame drawn).layout.root ∧ paint = (prepared.frame drawn).displayList) ∨
    (w.options.fullScreen = true ∧ ∃ (chrome : WindowChrome) (bars : PaintedTree),
      root = guardRoot chrome (prepared.frame drawn).layout.root [bars.displayList] ∧
      paint = (guardPaint chrome s.cfg.context.scale s.viewport (prepared.frame drawn).painted bars).displayList)
  installed : post.state.host.route.root = some root
  /-- What is drawn over a view, the bar too, is known to the router. -/
  carries : Carries root paint
  /-- The bar takes room, but the scale stays. -/
  scale : drawn.cfg.context.scale = s.cfg.context.scale
  title : post.state.title = w.title
  front : ∃ b, post.state.front = some b ∧ b.surface = Presentation.fresh s.cfg.target paint ∧
    post.ops = Presentation.upload s.cfg.target.format b.surface
      (Presentation.dirty s.cfg.target (s.front.map Cache.toFront) paint)

private theorem fullScreen_frame (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (post : Publication Unit μ lim) (full : w.options.fullScreen = true)
    (h : fullScreen mode (windowProgram w subs) s = .ok post) :
    Nonempty (WindowFrame mode s w subs post) := by
  simp only [fullScreen,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i f built
  split at h <;> try contradiction
  rename_i a prepared
  split at h <;> try contradiction
  rename_i bars _
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i accepted
  cases h
  have info := Presentation.present_ok _ _ _ _ accepted
  have scene := Snapshot.buildWith_ok _ _ _ _ _ _ built
  obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ (State.prepare_ok _ f a prepared).1
  obtain ⟨_,_,title,_,_⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
  exact ⟨{
    drawn := _,target := f,prepared := a,built,animated := prepared
    root := _,paint := _,content := .inr ⟨full,_,bars,rfl,rfl⟩
    installed := by
      simp only [installFrame,focus_root,Host.present_root,info.1]
      rfl
    carries := by
      refine ⟨_,rfl,fun id ok => guardPaint_bare _ _ _ a.composition bars (fun q inside => ?_) ok⟩
      rw [Transitions.State.compose_canvas (State.prepare_composes prepared)] at inside
      have both := (GRect.contains_inter ..).mp inside
      exact ⟨both.1,Scale.snapRectAt_subset _ _ (fun _ h => ((GRect.contains_inter ..).mp h).1) _ both.2⟩
    scale := rfl
    title := by
      simp only [installFrame,(focus_presentation _).1,info.1]
      exact title.trans scene.2.1
    front := by
      refine ⟨_,by simp only [installFrame,(focus_presentation _).2.2.1]; rfl,info.2.2.2.1,?_⟩
      simp only [installFrame,info.2.2.2.2.2.2.2,info.2.2.2.1,info.2.2.2.2.2.2.1] }⟩

/-- Every frame of a window comes from its own declaration, and the tree that the next input is
tested against is the one that was drawn. -/
theorem publishWindow_frame (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = true) :
    Nonempty (WindowFrame mode s w subs (publishWindow mode s w subs)) := by
  unfold publishWindow at *
  dsimp only at *
  split at h
  · rename_i full
    rw [ite_eq_left full]
    simp only [Bool.and_eq_true] at full
    split at h
    · rename_i post ok
      exact fullScreen_frame mode s w subs post full.1.1.1.1 ok
    · rw [fallback_published] at h; contradiction
  · rename_i plain
    rw [ite_eq_right plain]
    obtain ⟨_,f,a,built,prepared,_,_,root,_,_,title,_,b,front,_,surface,ops⟩ := publish_snapshot _ _ _ _ h
    exact ⟨{
      drawn := s,target := f,prepared := a,built,animated := prepared
      root := _,paint := _,content := .inl ⟨rfl,rfl,rfl⟩
      installed := root,carries := a.frame_carries s,scale := rfl,title,front := ⟨b,front,surface,ops⟩ }⟩

private theorem focus_subs (s : State σ μ lim) :
    (applyFocus s).1.subscriptions = s.subscriptions := by
  unfold applyFocus
  split <;> rfl

/-- Input, messages and commands leave the subscriptions of the last publication installed. -/
theorem update_subs (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ)
    (drive : Scheduler.Drive) :
    (update mode p s incoming cs e drive).state.subscriptions = s.subscriptions := by
  have kept (events : List Event) (t : State Unit μ lim) :
      (events.foldl window t).subscriptions = t.subscriptions := by
    induction events generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      unfold window
      split <;> rfl
  exact kept incoming.events (detach s).2

/-- A turn of the messages hears the program out: if one message was processed, the next view may have new texts. -/
theorem update_renewal (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (incoming : Host.Output μ lim)
    (cs : List (Cmd μ ε)) (input : HostInput μ ρ) (drive : Scheduler.Drive) :
    let w := update mode p s incoming cs input drive
    w.state.renewal = s.renewal.heard (!w.processed.isEmpty) := by
  have kept (events : List Event) (t : State Unit μ lim) : (events.foldl window t).renewal = t.renewal := by
    induction events generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      unfold window
      repeat' split
      all_goals rfl
  exact congrArg (Renewal.heard · _) (kept _ _)

/-- After a message the window has to be drawn. A turn of the messages takes back no reason to draw. -/
theorem update_dirty (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (incoming : Host.Output μ lim)
    (cs : List (Cmd μ ε)) (input : HostInput μ ρ) (drive : Scheduler.Drive) :
    let w := update mode p s incoming cs input drive
    s.dirty = true ∨ w.processed.isEmpty = false → w.state.dirty = true := by
  have kept (events : List Event) (t : State Unit μ lim) (old : t.dirty = true) : (events.foldl window t).dirty = true := by
    induction events generalizing t with
    | nil => exact old
    | cons x xs ih =>
      rw [List.foldl_cons]
      refine ih _ ?_
      unfold window
      repeat' split
      all_goals first | exact old | rfl
  intro w why
  change (_ || _ || _ || _ || _ || _ || !w.processed.isEmpty || _) = true
  rcases why with old | some_
  · have := kept incoming.events (detach s).2 old
    simp only [Bool.or_eq_true]
    repeat apply Or.inl
    exact this
  · simp [some_]

/-- Nor do they change the host settings, and so the policy of protected actions. -/
theorem update_host (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ)
    (drive : Scheduler.Drive) :
    (update mode p s incoming cs e drive).state.cfg.host = s.cfg.host := by
  have kept (events : List Event) (t : State Unit μ lim) :
      (events.foldl window t).cfg.host = t.cfg.host := by
    induction events generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      unfold window
      split <;> rfl
  have scaled (t : State Unit μ lim) (c : Snapshot.Context lim) :
      ({t with cfg.context := c} : State Unit μ lim).cfg.host = t.cfg.host := rfl
  exact kept incoming.events (detach s).2

/-- A publication installs the program's list for the published model, resolved for `.main`. Without
a publication the old list stays, and a closed window hears nothing. -/
theorem publish_subs (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) :
    let post := publish mode p incoming w
    if post.published then
      post.state.subscriptions = Sub.resolve (· == .main) (p.subscriptions post.state.model)
    else post.state.subscriptions = w.state.subscriptions ∨ post.state.subscriptions = [] := by
  intro post
  have model := publish_model mode p incoming w
  unfold post
  rw [model]
  simp only [publish]
  split
  · exact .inl rfl
  split
  · exact .inr rfl
  split
  · split
    · unfold fallback; split <;> exact .inl rfl
    · simp only [installFrame,focus_subs,↓reduceIte]
  · exact .inl (focus_subs _)

/-- `publish_subs` for a slot of a window set. -/
theorem publishWindow_subs (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) :
    let post := publishWindow mode s w subs
    if post.published then post.state.subscriptions = Sub.resolve (· == .main) subs
    else post.state.subscriptions = s.subscriptions ∨ post.state.subscriptions = [] := by
  dsimp only [publishWindow]
  split
  · split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      simp only [installFrame,focus_subs,↓reduceIte]
    · unfold fallback; split <;> exact .inl rfl
  · exact publish_subs ..

/-- The other messages of a publication, behind the scale: first those of a gesture that a change of
the scale ends, then those of the views that appear, change or go. They do not depend on `.scale`. -/
def State.lifecycleNews (s : State σ μ lim) (subs : List (Sub μ)) (root : LaidOut μ lim) :
    List (Host.Pending μ) :=
  let ratio := s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor
  let cancelled := match ratio with
    | none => []
    | some k => (Route.rescale (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route k).emissions
  let route := (Host.rescale s.cfg.host s.subscriptions s.dispatchHost ratio).state.route
  (cancelled ++ (Route.present (Host.routing s.cfg.host subs) route s.host.clock.now root).emissions).map
    fun x => ⟨x.1,none,x.2⟩

/-- What a published view of `s` leaves behind for the subscriptions `subs`: the messages to come,
and which scale the window has told. -/
structure Told (s : State σ μ lim) (subs : List (Sub μ)) (post : Publication σ μ lim) : Prop where
  scale : post.state.cfg.context.scale = s.cfg.context.scale
  front : post.state.front.isSome
  reported : post.state.reported = if Route.hearsScale subs then some s.cfg.context.scale else none
  queue : ∃ root, post.state.host.route.root = some root ∧
    post.state.host.queue.items.toList ++ post.retry = s.host.queue.items.toList ++
      ((s.scaleNews subs).map ({message := ·}) ++ s.lifecycleNews subs root)

private theorem focus_told (s : State σ μ lim) :
    (applyFocus s).1.cfg = s.cfg ∧ (applyFocus s).1.front = s.front ∧
    (applyFocus s).1.reported = s.reported ∧ (applyFocus s).1.host.queue = s.host.queue := by
  unfold applyFocus
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem installFrame_told (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) :
    Told s (Sub.resolve (· == .main) (p.subscriptions s.model)) (installFrame p s f bounded) where
  scale := by simp only [installFrame,(focus_told _).1]
  front := by simp only [installFrame,(focus_told _).2.1,Option.isSome_some]
  reported := by simp only [installFrame,(focus_told _).2.2.1]
  queue := by
    refine ⟨f.snapshot.layout.root,?_,?_⟩
    · simp only [installFrame,focus_root,Host.present_root]
    · simp only [installFrame,(focus_told _).2.2.2]
      exact Host.present_queue ..

/-- Every publication of a single window tells the scale of its view, or need not. -/
theorem publish_told (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (h : (publish mode p incoming w).published = true) :
    Told w.state (Sub.resolve (· == .main) (p.subscriptions w.state.model)) (publish mode p incoming w) := by
  revert h
  simp only [publish]
  split
  · exact nofun
  split
  · exact nofun
  split
  · split
    · rw [fallback_published]; exact nofun
    · exact fun _ => installFrame_told ..
  · exact nofun

/-- `publish_told` for a slot of a window set, in full screen too. -/
theorem publishWindow_told (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = true) :
    Told s (Sub.resolve (· == .main) subs) (publishWindow mode s w subs) := by
  unfold publishWindow at h ⊢
  dsimp only at h ⊢
  split
  · rename_i full
    rw [ite_eq_left full] at h
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact installFrame_told (windowProgram w subs) s _ _
    · rename_i bad
      rw [bad] at h
      simp only [fallback_published] at h; contradiction
  · rename_i plain
    rw [ite_eq_right plain] at h
    exact publish_told _ _ _ _ h

/-- A window of a set is only drawn when none of its messages waits. -/
theorem publishWindow_settled (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = true) :
    s.host.queue.items = #[] := by
  unfold publishWindow at h
  dsimp only at h
  split at h
  · rename_i full
    simp only [Bool.and_eq_true,Array.isEmpty_iff] at full
    exact full.1.1.1.2
  · have := (publish_snapshot _ _ _ _ h).1
    simpa using this

/-- Without a published view the told scale stays, together with the view before, or the window has
ended and nothing is left of either. -/
theorem publish_untold (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (h : (publish mode p incoming w).published = false) :
    let next := (publish mode p incoming w).state
    (next.reported = w.state.reported ∧ next.front.map Cache.toFront = w.state.front.map Cache.toFront ∧
        ((publish mode p incoming w).withdrawn = false → next.front = w.state.front)) ∨
      (next.reported = none ∧ next.front = none) := by
  revert h
  simp only [publish]
  split
  · exact fun _ => .inl ⟨rfl,rfl,fun _ => rfl⟩
  split
  · exact fun _ => .inr ⟨rfl,rfl⟩
  split
  · split
    · unfold fallback
      split
      · exact fun _ => .inl ⟨rfl,by simp only [withdrawFrame,Option.map_map]; rfl,nofun⟩
      · exact fun _ => .inl ⟨rfl,rfl,fun _ => rfl⟩
    · exact nofun
  · exact fun _ => .inl ⟨(focus_told _).2.2.1,congrArg _ (focus_told _).2.1,fun _ => (focus_told _).2.1⟩

/-- Input, messages and commands leave the told scale and the view on the screen as they are. -/
theorem update_told (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ)
    (drive : Scheduler.Drive) :
    (update mode p s incoming cs e drive).state.reported = s.reported ∧
    (update mode p s incoming cs e drive).state.front = s.front := by
  have kept (events : List Event) (t : State Unit μ lim) :
      (events.foldl window t).reported = t.reported ∧ (events.foldl window t).front = t.front := by
    induction events generalizing t with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      rw [List.foldl_cons,(ih _).1,(ih _).2]
      unfold window
      split <;> exact ⟨rfl,rfl⟩
  exact kept incoming.events (detach s).2

/-- Without somebody to tell, an input with a scale stays as it is. -/
theorem heed_silent (s : State σ μ lim) (value : Scale)
    (none : ∀ new, sizeNews s.subscriptions s.cfg.context.constraints new = []) :
    s.heed (.scale value : HostInput μ ρ) = .scale value := by
  simp only [State.heed,none]
  split <;> rfl

/-- The scale that the window has is no news. -/
theorem heed_same (s : State σ μ lim) {value : Scale} (same : value = s.cfg.context.scale) :
    s.heed (.scale value : HostInput μ ρ) = .scale value := by
  subst same
  simp [State.heed,scaleContext,Id.run,pure]

/-- What is left by a window that has to draw and cannot do it. Apart from what concerns scrolling and animation, its state is
that of `State.keepView`. If the view was taken away, its picture stays, and the messages of the departing views wait behind
those of `State.keepView`. -/
structure Failed (s : State σ μ lim) (post : Publication σ μ lim) : Prop where
  cfg : post.state.cfg = s.keepView.state.cfg
  scale : post.state.beforeScale = s.keepView.state.beforeScale
  picture : post.state.front.map Cache.toFront = s.front.map Cache.toFront
  waits : s.keepView.state.host.queue.items.toList ++ s.keepView.retry <+: post.state.host.queue.items.toList ++ post.retry
  kept : post.withdrawn = false → post.state.front = s.front ∧ post.state.host.queue = s.keepView.state.host.queue ∧
    post.retry = s.keepView.retry

private theorem fallback_failed (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error) :
    Failed s (fallback mode p s e) := by
  unfold fallback
  split
  · refine ⟨rfl,rfl,by simp only [withdrawFrame,Option.map_map]; rfl,?_,nofun⟩
    simp only [withdrawFrame,Host.withdraw_order,State.keepView,Host.enqueue]
    rw [Host.offer_order]
    exact List.prefix_append _ _
  · exact ⟨rfl,rfl,rfl,List.prefix_refl _,fun _ => ⟨rfl,rfl,rfl⟩⟩

/-- A step that has to draw and cannot do it. -/
theorem publish_failed (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (retry : incoming.retry = []) (queue : w.state.host.queue.items = #[])
    (closed : w.state.closed = false) (closing : w.state.closing = false)
    (due : (w.state.dirty || w.state.cfg.target.force) = true)
    (failed : (publish mode p incoming w).published = false) :
    Failed w.state (publish mode p incoming w) := by
  revert failed
  simp only [publish,retry,queue,closed,closing,due]
  split
  · contradiction
  split
  · contradiction
  split
  · split
    · exact fun _ => fallback_failed ..
    · exact nofun
  · contradiction

/-- `publish_failed` for a slot of a window set, in full screen too. -/
theorem publishWindow_failed (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (queue : s.host.queue.items = #[]) (closed : s.closed = false)
    (closing : s.closing = false) (due : (s.dirty || s.cfg.target.force) = true)
    (failed : (publishWindow mode s w subs).published = false) :
    Failed s (publishWindow mode s w subs) := by
  unfold publishWindow at failed ⊢
  dsimp only at failed ⊢
  split
  · rename_i full
    rw [ite_eq_left full] at failed
    split
    · rename_i post ok
      rw [ok] at failed
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      contradiction
    · exact fallback_failed ..
  · rename_i plain
    rw [ite_eq_right plain] at failed
    exact publish_failed _ _ _ _ rfl queue closed closing due failed

/-- What an input with a scale does to the geometry, and what the window is told of it. -/
theorem receive_scale (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (value : Scale)
    (cs : List (Cmd μ ε)) (drive : Scheduler.Drive) :
    let told := receiveInput p s (.scale value)
    let drawn := (update mode p s told cs (.scale value) drive).state
    told = Host.enqueue s.dispatchHost
      (sizeNews s.subscriptions s.cfg.context.constraints drawn.cfg.context.constraints) ∧
    drawn.cfg.target.w = s.cfg.target.w ∧ drawn.cfg.target.h = s.cfg.target.h ∧
    ((drawn.cfg.context.scale = s.cfg.context.scale ∧
        drawn.cfg.context.constraints = s.cfg.context.constraints) ∨
      (drawn.cfg.context.scale = value ∧ ∃ size : Size,
        drawn.cfg.context.constraints = .tight size ∧
        value.edge size.w = s.cfg.target.w ∧ value.edge size.h = s.cfg.target.h)) := by
  intro told drawn
  have quiet : told = Host.enqueue s.dispatchHost
      (match (scaleContext s (.scale value : HostInput μ ρ)).1 with
        | none => []
        | some next => sizeNews s.subscriptions s.cfg.context.constraints next.constraints) := by
    simp only [told,receiveInput,State.heed]
    split
    · exact (Host.enqueue_nil _).symm
    · split
      · rename_i none
        rw [none]
        exact (Host.enqueue_nil _).symm
      · rfl
  have events : told.events = [] := congrArg Host.Output.events quiet
  have context : drawn.cfg.context.scale =
        ((scaleContext s (.scale value : HostInput μ ρ)).1.getD s.cfg.context).scale ∧
      drawn.cfg.context.constraints =
        ((scaleContext s (.scale value : HostInput μ ρ)).1.getD s.cfg.context).constraints ∧
      drawn.cfg.target.w = s.cfg.target.w ∧ drawn.cfg.target.h = s.cfg.target.h := by
    simp only [drawn,update,events,List.foldl_nil]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨scale,constraints,w,h⟩ := context
  rw [scale,constraints]
  refine ⟨?_,w,h,?_⟩
  · rw [quiet]
    cases (scaleContext s (.scale value : HostInput μ ρ)).1 with
    | none => simp [sizeNews]
    | some next => rfl
  · simp only [scaleContext,Id.run,pure]
    split
    · exact .inl ⟨rfl,rfl⟩
    split
    · exact .inl ⟨rfl,rfl⟩
    · rename_i fits
      simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at fits
      exact .inr ⟨rfl,_,rfl,fits.1.2,fits.2⟩

private theorem focus_pointer (s : State σ μ lim) :
    (applyFocus s).1.pointed = s.pointed ∧
    (s.host.route.Anchored → (applyFocus s).1.host.route.Anchored) := by
  unfold applyFocus
  split
  · exact ⟨rfl,id⟩
  · exact ⟨rfl,Route.requestFocus_anchored _ _ _⟩

private theorem installFrame_anchored (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) :
    (installFrame p s f bounded).state.host.route.Anchored := by
  simp only [installFrame]
  exact (focus_pointer _).2 (Host.present_anchored _ _ _ _)

/-- No publication and no shutdown changes the shape that the host was told last. Only `finish` does. -/
theorem publish_pointed (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) : (publish mode p incoming w).state.pointed = w.state.pointed := by
  simp only [publish]
  split
  · rfl
  split
  · rfl
  split
  · split
    · unfold fallback; split <;> rfl
    · simp only [installFrame,(focus_pointer _).1]
  · exact (focus_pointer _).1

/-- Input, messages and commands do not change it either. -/
theorem update_pointed (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ)
    (drive : Scheduler.Drive) :
    (update mode p s incoming cs e drive).state.pointed = s.pointed := by
  have kept (events : List Event) (t : State Unit μ lim) :
      (events.foldl window t).pointed = t.pointed := by
    induction events generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      unfold window
      split <;> rfl
  exact kept incoming.events (detach s).2

/-- Input and messages keep the owner of a grab in the presented tree. -/
theorem update_anchored (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (cs : List (Cmd μ ε)) (e : HostInput μ ρ) (drive : Scheduler.Drive)
    (h : s.host.route.Anchored) :
    (update mode p s (receiveInput p s e) cs e drive).state.host.route.Anchored :=
  Host.input_anchored _ _ _ s.dispatchHost (s.heed e) h

/-- A publication does so too. A published view needs nothing from the state before. -/
theorem publish_anchored (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (h : (publish mode p incoming w).published = true ∨ w.state.host.route.Anchored) :
    (publish mode p incoming w).state.host.route.Anchored := by
  revert h
  simp only [publish]
  split
  · exact fun h => h.resolve_left nofun
  split
  · exact fun _ => Route.close_anchored _ _
  split
  · split
    · unfold fallback; split
      · exact fun _ _ held => by cases held
      · exact fun h => h.resolve_left nofun
    · exact fun _ => installFrame_anchored _ _ _ _
  · exact fun h => (focus_pointer _).2 (h.resolve_left nofun)

/-- `publish_anchored` for a slot of a window set, in full screen too. -/
theorem publishWindow_anchored (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ))
    (h : (publishWindow mode s w subs).published = true ∨ s.host.route.Anchored) :
    (publishWindow mode s w subs).state.host.route.Anchored := by
  revert h
  unfold publishWindow
  dsimp only
  split
  · split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact fun _ => installFrame_anchored _ _ _ _
    · unfold fallback; split
      · exact fun _ _ held => by cases held
      · exact fun h => h.resolve_left nofun
  · exact publish_anchored _ _ _ _

/-- Resuming a partial batch with positive capacities strictly decreases the
number of pending entries until this input settles. This includes stale jobs. -/
theorem step_progress (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (xs : List (Host.Pending μ)) (cs : List (Cmd μ ε))
    (capacity : 0 < lim.eventQueue) (budget : 0 < lim.msgsPerFrame) :
    let o := Host.offer s.host xs
    let result := stepWith mode p s (.retry xs) cs
    (!(o.retry.isEmpty && (Host.drain o.state).state.queue.items.isEmpty)) →
      result.1.host.queue.items.size + result.2.retry.length <
        s.host.queue.items.size + xs.length := by
  intro o result more
  have kept := step_defer mode p s (.retry xs) cs more
  have split := Host.partition s.host xs
  have total := congrArg List.length split.1
  change ((Host.drain o.state).items.toList ++
    (Host.drain o.state).state.queue.items.toList ++ o.retry).length = _ at total
  simp only [List.length_append,Array.length_toList] at total
  have count : (Host.drain o.state).items.size =
      min lim.msgsPerFrame o.state.queue.items.size :=
    (o.state.queue.drain_spec lim.msgsPerFrame).1
  have ord := congrArg List.length (Host.drain_order o.state).1
  simp only [List.length_append,Array.length_toList] at ord
  have sz : 0 < o.state.queue.items.size := by
    by_cases empty : o.retry = []
    · simp [empty,Array.isEmpty] at more
      have nz : (Host.drain o.state).state.queue.items.size ≠ 0 := by simpa using more
      omega
    · have full : o.state.queue.items.size = lim.eventQueue := split.2 empty
      omega
  have queue : result.1.host.queue = (Host.drain o.state).state.queue := kept.2.2.1
  have retry : result.2.retry = o.retry := kept.2.2.2.1
  rw [queue,retry]
  omega

private theorem focus_activation (s : State σ μ lim) :
    (applyFocus s).1.host.clock.now = s.host.clock.now ∧
    (applyFocus s).1.host.route.activation = s.host.route.activation := by
  unfold applyFocus
  split
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,Route.requestFocus_activation _ _ _⟩

/-- Closing retains the ledger for any remaining departure work and
does not feed an additional sample to the expiry check. -/
theorem shutdown_activation (s : State σ μ lim) :
    (shutdown s).state.host.clock.now = s.host.clock.now ∧
    (shutdown s).state.host.route.activation = s.host.route.activation :=
  ⟨Host.close_now _ _,rfl⟩

private theorem installFrame_activation (p : Program σ μ ε ρ) (s : State σ μ lim)
    (f : Rendered σ μ ε lim) (bounded : f.front.surface.Bounded lim) :
    (installFrame p s f bounded).state.host.clock.now = s.host.clock.now ∧
    (installFrame p s f bounded).state.host.route.activation =
      s.host.route.activation.tick lim s.host.clock.now := by
  simp only [installFrame,(focus_activation _).1,(focus_activation _).2,
    Host.present_now,Host.present_activation,Host.rescale_now,(Host.rescale_preserves ..).1]
  exact ⟨rfl,rfl⟩

/-- Exactly one sample reaches the ledger on a committed frame. Failed
rendering, shutdown, focus-only updates and deferred work preserve it.
The host's current clock reading is retained in every case. -/
theorem publish_activation (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) :
    let post := publish mode p incoming w
    post.state.host.clock.now = w.state.host.clock.now ∧
    post.state.host.route.activation = if post.published then
      w.state.host.route.activation.tick lim w.state.host.clock.now else w.state.host.route.activation := by
  simp only [publish]
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact shutdown_activation _
  split
  · split
    · unfold fallback; split <;> exact ⟨rfl,rfl⟩
    · exact installFrame_activation _ _ _ _
  · exact focus_activation _

/-- The same clock and ledger equation for a real multi-window slot,
including successful and failed protected fullscreen composition. -/
theorem publishWindow_activation (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) :
    let post := publishWindow mode s w subs
    post.state.host.clock.now = s.host.clock.now ∧
    post.state.host.route.activation = if post.published then
      s.host.route.activation.tick lim s.host.clock.now else s.host.route.activation := by
  simp only [publishWindow]
  split
  · split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact installFrame_activation _ _ _ _
    · unfold fallback; split <;> exact ⟨rfl,rfl⟩
  · exact publish_activation _ _ _ _

/-- Validation occurs before application update or any changes of geometry. -/
theorem receive_stream (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ) :
    let input := receiveInput p s i
    Validator.Valid lim s.host.route.stream input.events input.state.route.stream :=
  Host.input_stream {p with subscriptions := fun _ => s.subscriptions}
    s.model s.cfg.host s.dispatchHost (s.heed i)

private theorem focus_stream (s : State σ μ lim) :
    (applyFocus s).1.host.route.stream = s.host.route.stream := by
  unfold applyFocus
  split
  · rfl
  · exact Route.requestFocus_stream _ _ _

/-- Reproject the two retained coordinates on a successful scale publication. -/
def scaledStream (s : State σ μ lim) (stream : Validator.State) : Validator.State :=
  let ratio := s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor
  (ratio.map fun k => Route.rescaledStream lim k stream).getD stream

private theorem install_stream (p : Program σ μ ε ρ) (s : State σ μ lim)
    (f : Rendered σ μ ε lim) (bounded : f.front.surface.Bounded lim) :
    (installFrame p s f bounded).state.host.route.stream = scaledStream s s.host.route.stream := by
  simp only [installFrame,focus_stream,Host.present_stream,Host.rescale_stream]
  rfl

/-- The validator stream after publication, driven by backlog, closure and
the publication bit. A failed render does not apply the proposed scale. -/
def publishedStream (incoming : Host.Output μ lim) (w : Work σ μ ε lim)
    (published : Bool) (stream : Validator.State) : Validator.State :=
  if !(incoming.retry.isEmpty && w.state.host.queue.items.isEmpty) then stream
  else if w.state.closed || w.state.closing then {}
  else if published then scaledStream w.state stream
  else stream

/-- Exhaustive stream behavior for the actual publisher, including the
empty stream after shutdown and the projection on installation. -/
theorem publish_stream (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) :
    let post := publish mode p incoming w
    post.state.host.route.stream =
      publishedStream incoming w post.published w.state.host.route.stream := by
  simp only [publish,publishedStream]
  split
  · rfl
  split
  · rfl
  split
  · split
    · unfold fallback; split <;> rfl
    · exact install_stream _ _ _ _
  · exact focus_stream _

/-- The final stream is determined by folding the validated report,
then applying exactly the publisher's geometry or closure action. -/
theorem step_stream (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) :
    let input := receiveInput p s i
    let w := update mode p s input cs i
    let (next,out) := stepWith mode p s i cs
    Validator.Valid lim s.host.route.stream out.events input.state.route.stream ∧
    next.host.route.stream =
      publishedStream input w out.published (out.events.foldl Validator.State.advance s.host.route.stream) := by
  intro input w
  have valid := receive_stream p s i
  refine ⟨valid,?_⟩
  change (publish mode p input w).state.host.route.stream =
    publishedStream input w (publish mode p input w).published
      (input.events.foldl Validator.State.advance s.host.route.stream)
  rw [publish_stream,show input.events.foldl Validator.State.advance s.host.route.stream =
    input.state.route.stream from valid.state]
  rfl

/-! ## The presented tree between two publications (Plan.md §4.6 H-1, §4.7 V-5)

Only a published view installs a tree and only the end of the window removes it. Input, messages,
scrolling, animation, a staged change of the scale and a view that could not be made keep the tree
and the session of the last publication, whatever the stored model and geometry are by then. -/

/-- One portion of input keeps the presented tree and its registered lifetimes. Only an event of the
display can be a sample for the monitor of protected actions. -/
theorem receiveInput_shows (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ) :
    Route.Shows (receiveInput p s e).state.route s.host.route ∧
      ((∀ raw, e ≠ .native raw) → (receiveInput p s e).state.route.gate = s.host.route.gate) := by
  have h := Host.input_shows {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host
    s.dispatchHost (s.heed e)
  refine ⟨h.1.trans (Route.State.arm_shows ..).1,fun other => h.2 ?_⟩
  intro raw eq
  cases e with
  | scale value =>
    simp only [State.heed] at eq
    repeat' split at eq
    all_goals cases eq
  | native raw => exact other raw rfl
  | _ => cases eq

/-- An input of a window marks each new editor if the view is out of date, and no other. -/
theorem receiveInput_marks (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ) :
    (receiveInput p s e).state.route.Marks s.host.route :=
  Host.input_marks {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host s.dispatchHost (s.heed e)

/-- Messages, commands, local edits, scroll motion, animation and a staged scale leave the whole
routing state as the input left it. -/
theorem update_route (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ)
    (drive : Scheduler.Drive) :
    (update mode p s incoming cs e drive).state.host.route = incoming.state.route := rfl

/-- A publisher that is asked now ends this window instead of drawing it. -/
def State.ending (s : State σ μ lim) : Bool :=
  s.host.queue.items.isEmpty && (s.closed || s.closing)

/-- What a call of the publisher without a published view did to the presented tree. It took the tree away, because it ended the
window or withdrew the view (`gone`), or it kept the tree, its lifetimes and the monitor of protected actions. -/
def Unpublished (gone : Bool) (s post : State σ μ lim) : Prop :=
  if gone then
    post.host.route.root = none ∧
      post.host.route.session = (Lifecycle.step s.host.route.session none).1
  else Route.Shows post.host.route s.host.route ∧ post.host.route.gate = s.host.route.gate

/-- The end of a window removes its tree and closes every lifetime. -/
theorem shutdown_shows (s : State σ μ lim) : Unpublished true s (shutdown s).state :=
  Host.close_route ..

/-- Giving up a staged view keeps the presented tree, also when the old geometry comes back. -/
theorem keepView_shows (s : State σ μ lim) : Unpublished false s s.keepView.state :=
  ⟨.refl _,rfl⟩

private theorem focus_shows (s : State σ μ lim) : Unpublished false s (applyFocus s).1 := by
  unfold applyFocus
  split
  · exact ⟨.refl _,rfl⟩
  · exact Route.requestFocus_shows ..

private theorem failed_shows (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error) :
    Unpublished (fallback mode p s e).withdrawn s (fallback mode p s e).state := by
  unfold fallback
  split
  · exact ⟨rfl,rfl⟩
  · exact ⟨⟨rfl,rfl⟩,rfl⟩

private theorem shutdown_withdrawn (s : State σ μ lim) : (shutdown s).withdrawn = false := rfl

/-- Without a published view the tree stays or the window has ended. This covers waiting messages, a
view that could not be made, a change of the focus alone and the end of the window. -/
theorem publish_kept (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (h : (publish mode p incoming w).published = false) :
    Unpublished (incoming.retry.isEmpty && w.state.ending || (publish mode p incoming w).withdrawn) w.state
      (publish mode p incoming w).state := by
  revert h
  simp only [publish]
  split
  · rename_i waits
    intro _
    have open' : (incoming.retry.isEmpty && w.state.ending) = false := by
      simp only [State.ending]
      cases a : incoming.retry.isEmpty <;> cases b : w.state.host.queue.items.isEmpty <;>
        simp [a,b] at waits ⊢
    rw [open']
    exact ⟨.refl _,rfl⟩
  rename_i settled
  have settled : incoming.retry.isEmpty = true ∧ w.state.host.queue.items.isEmpty = true := by
    simpa using settled
  split
  · rename_i ends
    intro _
    have over : (incoming.retry.isEmpty && w.state.ending) = true := by
      simp only [State.ending,settled.1,settled.2,ends,Bool.and_self]
    rw [over]
    exact shutdown_shows _
  rename_i open'
  have stays : (incoming.retry.isEmpty && w.state.ending) = false := by
    simp only [State.ending,settled.1,settled.2,Bool.true_and]
    simpa using open'
  rw [stays]
  split
  · split
    · exact fun _ => by rw [Bool.false_or]; exact failed_shows ..
    · exact nofun
  · exact fun _ => focus_shows _

/-- The state from which a declared window is drawn. In full screen the content gets the room below
the bar, so its layout has other constraints than the stored ones. -/
def State.framed (s : State Unit μ lim) (w : WindowSpec μ) : State Unit μ lim :=
  if w.options.fullScreen then
    {s with
      cfg.context.constraints := .tight ⟨s.chrome.body.width,s.chrome.body.height⟩
      cfg.context.origin := ⟨0,s.chrome.body.y0⟩
      cfg.context.clip := some (bodyClip s.chrome s.cfg.context.clip)}
  else s

/-- The tree for input of a drawn window. In full screen the bar takes no input for the content, and it is painted over
the content. -/
def State.bounded (s : State Unit μ lim) (w : WindowSpec μ) (root : LaidOut μ lim) : LaidOut μ lim :=
  if w.options.fullScreen then guardRoot s.chrome root (s.bars.toOption.toList.map PaintedTree.displayList) else root

/-- A published window presents exactly the tree that was made from its declaration and the state
handed to the publisher, and its session advances by this one tree. `publishWindow_frame` speaks of
some drawn state. This names it. -/
theorem publishWindow_installed (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = true) :
    s.ending = false ∧ ∃ (f : Snapshot.Frame Unit μ Empty lim) (a : Prepared Unit μ Empty lim),
      Snapshot.buildWith mode.prepare (s.framed w).cfg.context (windowProgram w subs) s.tree
        ⟨s.model,[]⟩ = .ok f ∧
      (s.framed w).prepare f = .ok a ∧
      let root := s.bounded w (a.frame (s.framed w)).layout.root
      (publishWindow mode s w subs).state.host.route.root = some root ∧
      (publishWindow mode s w subs).state.host.route.session =
        (Lifecycle.step s.host.route.session (some root.source)).1 ∧
      (publishWindow mode s w subs).state.tree = some f.tree := by
  unfold publishWindow at h ⊢
  dsimp only at h ⊢
  split
  · rename_i full
    rw [ite_eq_left full] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at full
    refine ⟨by simp [State.ending,full.1.1.2,full.1.2],?_⟩
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      rename_i f built
      split at ok <;> try contradiction
      rename_i a prepared
      split at ok <;> try contradiction
      rename_i bars barred
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i accepted
      cases ok
      have info := Presentation.present_ok _ _ _ _ accepted
      simp only [State.framed,State.bounded,full.1.1.1.1,↓reduceIte,barred,Except.toOption,Option.toList_some,
        List.map_cons,List.map_nil]
      refine ⟨f,a,built,prepared,?_⟩
      simp only [installFrame,focus_root,(focus_registration _).2,Host.present_root,
        (Host.present_registration _ _ _ _).2,(Host.rescale_preserves _ _ _ _).2.1,(focus_presentation _).2.1,info.1]
      refine ⟨trivial,rfl,congrArg some ?_⟩
      obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ (State.prepare_ok _ f a prepared).1
      obtain ⟨_,tree,_⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
      exact tree
    · rename_i bad
      rw [bad] at h
      simp only [fallback_published] at h; contradiction
  · rename_i plain
    rw [ite_eq_right plain] at h
    obtain ⟨settled,f,a,built,prepared,_,_,root,_,session,_,tree,_⟩ := publish_snapshot _ _ _ _ h
    have ordinary : w.options.fullScreen = false ∧ s.ending = false := by
      revert h
      simp only [publish]
      split
      · exact nofun
      split
      · exact nofun
      rename_i open'
      split
      · rename_i draw
        intro _
        simp only [List.isEmpty_nil,Bool.true_and] at settled
        simp only [Bool.not_eq_true,Bool.or_eq_false_iff] at open'
        constructor
        · cases full : w.options.fullScreen with
          | false => rfl
          | true =>
            exfalso
            apply plain
            simp only [full,settled,open'.1,open'.2,Bool.not_false,Bool.and_self,Bool.true_and]
            exact draw
        · simp [State.ending,open'.1,open'.2]
      · exact nofun
    refine ⟨ordinary.2,f,a,?_⟩
    simp only [State.framed,State.bounded,ordinary.1,Bool.false_eq_true,↓reduceIte]
    exact ⟨built,prepared,root,session,tree⟩

/-- `publish_kept` for a slot of a window set, in full screen too. -/
theorem publishWindow_kept (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = false) :
    Unpublished (s.ending || (publishWindow mode s w subs).withdrawn) s (publishWindow mode s w subs).state := by
  unfold publishWindow at h ⊢
  dsimp only at h ⊢
  split
  · rename_i full
    rw [ite_eq_left full] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at full
    rw [show s.ending = false by simp [State.ending,full.1.1.2,full.1.2]]
    split
    · rename_i post ok
      rw [ok] at h
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      contradiction
    · rw [Bool.false_or]; exact failed_shows ..
  · rename_i plain
    rw [ite_eq_right plain] at h
    have kept := publish_kept _ _ _ _ h
    simpa only [List.isEmpty_nil,Bool.true_and] using kept

/-- When a view is withdrawn: something had to be drawn, it could not be, and the old view has outlived a secret field. -/
theorem publish_withdrawn (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim) (w : Work σ μ ε lim) :
    (publish mode p incoming w).withdrawn = (incoming.retry.isEmpty && w.state.host.queue.items.isEmpty &&
      !(w.state.closed || w.state.closing) && (w.state.dirty || w.state.cfg.target.force) &&
      !(publish mode p incoming w).published && w.state.outlived mode p) := by
  simp only [publish]
  split
  · rename_i h; simp only [Bool.not_eq_true'] at h; rw [h]; rfl
  rename_i h
  simp only [Bool.not_eq_true',Bool.not_eq_false] at h
  rw [h]
  split
  · rename_i h; rw [h]; rfl
  rename_i h
  simp only [Bool.not_eq_true] at h
  rw [h]
  split
  · rename_i h
    rw [h]
    split
    · simp
    · rfl
  · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl

/-- The same for a slot of a window set. -/
theorem publishWindow_withdrawn (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ)) :
    (publishWindow mode s w subs).withdrawn = (s.host.queue.items.isEmpty && !(s.closed || s.closing) &&
      (s.dirty || s.cfg.target.force) && !(publishWindow mode s w subs).published &&
      s.outlived mode (windowProgram w subs)) := by
  unfold publishWindow
  dsimp only
  split
  · rename_i now
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at now
    obtain ⟨⟨⟨⟨_,empty⟩,closed⟩,closing⟩,due⟩ := now
    rw [empty,closed,closing,due]
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      rfl
    · simp only [fallback_withdrawn,fallback_published]; rfl
  · have := publish_withdrawn mode (windowProgram w subs) {state := s.host} ⟨s,[],
      (Commands.run s.host.route.activation s.host.route.session s.host.commands [] : Commands.Output μ Empty lim),[],[],{}⟩
    simp only [List.isEmpty_nil,Bool.true_and] at this
    exact this

/-- What is left of a window whose view was withdrawn. -/
structure State.Withdrawn (s post : State σ μ lim) : Prop where
  /-- No view is left: not for input, and not for the next frame. -/
  views : post.host.route.root = none ∧ post.tree = none ∧ post.stagedDrag = none
  /-- No text field has a text, and nothing is held. -/
  fields : post.host.route.editor = none ∧ post.host.route.grab = none ∧ post.focus = none
  /-- The picture on the screen stays, and nothing of the view behind it. -/
  picture : post.front.map Cache.toFront = s.front.map Cache.toFront ∧ post.front.bind Cache.capture = none ∧
    post.animation.targets = none
  /-- The window stays open, with the same model and subscriptions. -/
  window : post.closed = s.closed ∧ post.closing = s.closing ∧ post.model = s.model ∧ post.subscriptions = s.subscriptions
  /-- It waits for a new view as before, and does not try the same one again by itself. -/
  waits : post.renewal = s.renewal ∧ post.host.route.behind = true ∧ post.dirty = false

private theorem fallback_left (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error)
    (yes : (fallback mode p s e).withdrawn = true) : s.Withdrawn (fallback mode p s e).state := by
  rw [fallback_withdrawn] at yes
  unfold fallback
  rw [ite_eq_left yes]
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨?_,?_,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩
  · simp only [withdrawFrame,Option.map_map]; rfl
  · simp only [withdrawFrame]; cases s.front <;> rfl

/-- What a withdrawal leaves. -/
theorem publish_left (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim) (w : Work σ μ ε lim)
    (yes : (publish mode p incoming w).withdrawn = true) : w.state.Withdrawn (publish mode p incoming w).state := by
  revert yes
  simp only [publish]
  split
  · exact nofun
  split
  · exact nofun
  split
  · split
    · exact fun yes => fallback_left _ _ _ _ yes
    · exact nofun
  · exact nofun

/-- The same for a slot of a window set. -/
theorem publishWindow_left (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ))
    (yes : (publishWindow mode s w subs).withdrawn = true) : s.Withdrawn (publishWindow mode s w subs).state := by
  revert yes
  unfold publishWindow
  dsimp only
  split
  · split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact nofun
    · exact fun yes => fallback_left _ _ _ _ yes
  · exact publish_left mode (windowProgram w subs) {state := s.host} ⟨s,[],
      (Commands.run s.host.route.activation s.host.route.session s.host.commands [] : Commands.Output μ Empty lim),[],[],{}⟩

/-- A view has outlived a secret field if a new one is due, its tree can be made, and the field is not in it. -/
theorem State.outlived_iff (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) : s.outlived mode p = true ↔
    s.renewal ≠ .done ∧ ∃ old new, s.tree = some old ∧ mode.prepare lim s.tree (p.scene s.model).content = .ok new ∧
      ∃ i ∈ old.secrets, i ∉ new.secrets := by
  unfold State.outlived
  generalize mode.prepare lim s.tree (p.scene s.model).content = next
  cases s.tree <;> cases next <;> simp [Retained.loses_iff,bne_iff_ne]

/-- A window without a new view waits for one as before. -/
theorem publishWindow_waits (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = false) :
    (publishWindow mode s w subs).state.renewal = s.renewal := by
  have back (t : State Unit μ lim) : t.rollbackScale.renewal = t.renewal := rfl
  revert h
  unfold publishWindow
  dsimp only
  split
  · split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact nofun
    · unfold fallback; split <;> exact fun _ => back _
  · simp only [publish]
    split
    · exact fun _ => rfl
    split
    · exact fun _ => back _
    split
    · split
      · unfold fallback; split <;> exact fun _ => back _
      · exact nofun
    · intro _
      unfold applyFocus
      split <;> rfl

/-- What a window without a new view does to its text field: nothing, or the field goes with its view, or a request for the
focus moves the keyboard. The view goes too, or it stays, and then the window has not ended and its view was not withdrawn. -/
theorem publishWindow_line (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = false) :
    let q := (publishWindow mode s w subs).state
    (q.host.route.editor = none ∨ q.host.route.editor = s.host.route.editor ∨
      ∃ cfg id, q.host.route = (Route.requestFocus cfg s.host.route id).state) ∧
    (q.tree = none ∧ q.host.route.root = none ∧ q.host.route.editor = none ∧
      q.host.route.session = (Lifecycle.step s.host.route.session none).1 ∨ q.tree = s.tree ∧ (publishWindow mode s w subs).withdrawn = false ∧
      (s.host.queue.items.isEmpty = true → (s.closed || s.closing) = false)) := by
  have failed (p : Program Unit μ Empty Unit) (e : Error) (open_ : (s.closed || s.closing) = false) : let q := (fallback mode p s e).state
      (q.host.route.editor = none ∨ q.host.route.editor = s.host.route.editor ∨
        ∃ cfg id, q.host.route = (Route.requestFocus cfg s.host.route id).state) ∧
      (q.tree = none ∧ q.host.route.root = none ∧ q.host.route.editor = none ∧
      q.host.route.session = (Lifecycle.step s.host.route.session none).1 ∨ q.tree = s.tree ∧ (fallback mode p s e).withdrawn = false ∧
        (s.host.queue.items.isEmpty = true → (s.closed || s.closing) = false)) := by
    unfold fallback; split
    · exact ⟨.inl rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨.inr (.inl rfl),.inr ⟨rfl,rfl,fun _ => open_⟩⟩
  revert h
  unfold publishWindow
  dsimp only
  split
  · rename_i now
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at now
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact nofun
    · exact fun _ => failed _ _ (by rw [now.1.1.2,now.1.2]; rfl)
  · simp only [publish]
    split
    · rename_i waits
      exact fun _ => ⟨.inr (.inl rfl),.inr ⟨rfl,rfl,fun none_ => by simp [none_] at waits⟩⟩
    split
    · exact fun _ => ⟨.inl rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    rename_i open_
    have open_ : (s.closed || s.closing) = false := by simpa using open_
    split
    · split
      · exact fun _ => failed _ _ open_
      · exact nofun
    · intro _
      unfold applyFocus
      split
      · exact ⟨.inr (.inl rfl),.inr ⟨rfl,rfl,fun _ => open_⟩⟩
      · exact ⟨.inr (.inr ⟨_,_,rfl⟩),.inr ⟨rfl,rfl,fun _ => open_⟩⟩

/-- **A window without a new view.** Every editor keeps its mark, and a new one gets it if the view on the screen was out of date
before. If a view was wanted, the router knows afterwards whether the one on the screen is out of date. -/
theorem publishWindow_tags (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (publishWindow mode s w subs).published = false) :
    let q := (publishWindow mode s w subs).state.host.route
    q.Tags s.host.route ∧ (s.host.queue.items = #[] → s.dirty = true → q.root = none ∨ s.renewal = .done ∨ q.behind = true) := by
  have failed (p : Program Unit μ Empty Unit) (e : Error) : let q := (fallback mode p s e).state.host.route
      q.Tags s.host.route ∧ (s.host.queue.items = #[] → s.dirty = true → q.root = none ∨ s.renewal = .done ∨ q.behind = true) := by
    unfold fallback
    split
    · exact ⟨Host.withdraw_tags ..,fun _ _ => .inl rfl⟩
    refine ⟨⟨fun old => ?_,fun ed here => .inl ⟨ed,here,rfl,rfl⟩⟩,fun _ _ => .inr ?_⟩
    · change (s.host.route.behind || _) = true
      rw [old]; rfl
    · change _ ∨ (s.host.route.behind || s.renewal != .done) = true
      cases s.renewal <;> simp
  revert h
  unfold publishWindow
  dsimp only
  split
  · split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact nofun
    · exact fun _ => failed _ _
  · simp only [publish]
    split
    · rename_i more
      exact fun _ => ⟨(Route.State.Marks.refl _).tags,fun none_ => absurd more (by simp [none_])⟩
    split
    · intro _
      have ended := (shutdown_shows s)
      refine ⟨?_,fun _ _ => .inl ended.1⟩
      simp only [shutdown]
      exact Host.close_tags ..
    split
    · split
      · exact fun _ => failed _ _
      · exact nofun
    · rename_i calm
      intro _
      refine ⟨?_,fun _ dirty => absurd dirty (by simp only [Bool.or_eq_true,not_or] at calm; exact calm.1)⟩
      unfold applyFocus
      split
      · exact (Route.State.Marks.refl _).tags
      · exact (Route.requestFocus_marks ..).tags

/-! ## What a publication tells the monitor of protected actions (Plan.md §4.6 H-8) -/

/-- The change of the scale that the next published view brings, if one is staged. -/
def State.rescaling (s : State σ μ lim) : Option Rat :=
  s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor

/-- What one call of the publisher did to the monitor and the pointer of a window. A published view is
one observation of its tree, after a reset if the scale changed. The end of the window is one without a
pointer. Everything else is none. The last part is about the hold of the pointer. A published view ends it or
leaves it with its approved press, and then nothing lies over a protected holder and it shows the texts of its press. -/
def Watched (published ended : Bool) (s post : State σ μ lim) : Prop :=
  post.cfg.host = s.cfg.host ∧
  let cfg := Host.routing s.cfg.host []
  let r := s.host.route
  let q := post.host.route
  if published then ∃ root, q.root = some root ∧
    let at' := s.rescaling.elim r.pointer fun k => r.pointer.map (Route.rescaledPoint lim k)
    q.watch = Route.seen cfg (some {root, session := q.session, accept := s.cfg.host.routing.accept})
      (r.activation.tick lim s.host.clock.now).now
      (if s.rescaling.isSome then {} else r.gate,at') at'
      ∧ (q.grab = none ∨ q.hold = r.hold ∧ ∀ k, Grab.token r.grab = some k →
        (k.owner.id.secureDefault || s.cfg.host.routing.secure k.owner.id) = true →
          ∀ p, r.pressed = some p → SecureAction.Stands root k.owner.id p)
  else if ended then
    q.watch = Route.seen cfg (Route.context cfg r) r.activation.now r.watch none ∧ q.grab = none
  else q.watch = r.watch ∧ q.hold = r.hold

private theorem focus_watch (s : State σ μ lim) :
    ((applyFocus s).1.host.route.watch = s.host.route.watch ∧
      (applyFocus s).1.host.route.hold = s.host.route.hold) ∧ (applyFocus s).1.cfg = s.cfg := by
  refine ⟨?_,(focus_told s).1⟩
  unfold applyFocus
  split
  · exact ⟨rfl,rfl⟩
  · exact ⟨Prod.ext (Route.requestFocus_shows ..).2 ((Route.quiet_pointer (Host.routing _ _) _).1 _),
      (Route.quiet_hold (Host.routing _ _) _).1 _⟩

private theorem installFrame_watch (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) (ended : Bool) :
    Watched true ended s (installFrame p s f bounded).state := by
  refine ⟨by simp only [installFrame,(focus_watch _).2],f.snapshot.layout.root,?_,?_,?_⟩
  · simp only [installFrame,focus_root,Host.present_root]
  · simp only [installFrame,(focus_watch _).1.1,(focus_registration _).2,Host.present_watch,
      (Host.present_registration _ _ _ _).2,Host.rescale_watch,Host.rescale_now,
      (Host.rescale_preserves _ _ _ _).1,(Host.rescale_preserves _ _ _ _).2.1]
    rw [show (Host.rescale s.cfg.host s.subscriptions _ _).state.route.pointer = _ from
      congrArg Prod.snd (Host.rescale_watch ..)]
    rfl
  · have hold := Host.present_hold (fresh := s.renewal == .due) s.cfg.host s.subscriptions (Sub.resolve (· == .main) (p.subscriptions s.model))
      (Host.enqueue s.dispatchHost (s.scaleNews (Sub.resolve (· == .main) (p.subscriptions s.model)))).state
      s.rescaling f.snapshot.layout.root
    dsimp only at hold
    have focus := fun t : State σ μ lim => (focus_watch t).1.2
    rcases hold with gone | ⟨same,over⟩
    · left
      simp only [installFrame]
      refine Option.map_eq_none_iff.mp ((congrArg (·.1.1) (focus _)).trans ?_)
      exact congrArg Grab.token gone
    · right
      refine ⟨?_,over⟩
      simp only [installFrame,focus]
      exact same

/-- The end of a window, also of one that waits for its last callbacks. -/
theorem shutdown_watch (s : State σ μ lim) : Watched false true s (shutdown s).state :=
  ⟨rfl,Host.close_watch ..,Host.close_grab ..⟩

private theorem failed_watch (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error) :
    Watched (fallback mode p s e).published (fallback mode p s e).withdrawn s (fallback mode p s e).state := by
  unfold fallback
  split
  · exact ⟨rfl,Host.withdraw_watch ..,(Host.withdraw_grab ..).1⟩
  · exact ⟨rfl,rfl,rfl⟩

/-- Every branch of the publisher of a single window. -/
theorem publish_watch (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) :
    let post := publish mode p incoming w
    Watched post.published (incoming.retry.isEmpty && w.state.ending || post.withdrawn) w.state post.state := by
  simp only [publish]
  split
  · rename_i waits
    have open' : (incoming.retry.isEmpty && w.state.ending) = false := by
      simp only [State.ending]
      cases a : incoming.retry.isEmpty <;> cases b : w.state.host.queue.items.isEmpty <;>
        simp [a,b] at waits ⊢
    rw [open']
    exact ⟨rfl,rfl,rfl⟩
  rename_i settled
  have settled : incoming.retry.isEmpty = true ∧ w.state.host.queue.items.isEmpty = true := by
    simpa using settled
  split
  · rename_i ends
    have over : (incoming.retry.isEmpty && w.state.ending) = true := by
      simp only [State.ending,settled.1,settled.2,ends,Bool.and_self]
    rw [over]
    exact shutdown_watch _
  rename_i open'
  have stays : (incoming.retry.isEmpty && w.state.ending) = false := by
    simp only [State.ending,settled.1,settled.2,Bool.true_and]
    simpa using open'
  rw [stays]
  split
  · split
    · rw [Bool.false_or]; exact failed_watch ..
    · exact installFrame_watch _ _ _ _ _
  · exact ⟨congrArg Config.host (focus_watch _).2,(focus_watch _).1⟩

/-- The same for a slot of a window set, in full screen too. The staged scale is that of the state which
the slot hands over. -/
theorem publishWindow_watch (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) :
    let post := publishWindow mode s w subs
    Watched post.published (s.ending || post.withdrawn) s post.state := by
  simp only [publishWindow]
  split
  · rename_i full
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at full
    rw [show s.ending = false by simp [State.ending,full.1.1.2,full.1.2]]
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact installFrame_watch _ _ _ _ _
    · rw [Bool.false_or]; exact failed_watch ..
  · have h := publish_watch mode (windowProgram w subs) {state := s.host}
      ⟨s,[],Commands.run s.host.route.activation s.host.route.session s.host.commands [],[],[],{}⟩
    simp only [List.isEmpty_nil,Bool.true_and] at h
    exact h

/-! ## A geometry that the driver stages itself (Plan.md §4.7 V-5) -/

/-- An input without a scale leaves the scale, a staged one and the end of the window as they are. -/
theorem update_staged (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ) (drive : Scheduler.Drive)
    (other : ∀ value, e ≠ .scale value) :
    let t := (update mode p s incoming cs e drive).state
    t.cfg.context.scale = s.cfg.context.scale ∧ t.beforeScale = s.beforeScale ∧ t.closed = s.closed := by
  have kept (events : List Event) (t : State Unit μ lim) :
      (events.foldl window t).cfg.context.scale = t.cfg.context.scale ∧
        (events.foldl window t).beforeScale = t.beforeScale ∧
        (events.foldl window t).closed = t.closed := by
    induction events generalizing t with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons x xs ih =>
      rw [List.foldl_cons]
      have one : (window t x).cfg.context.scale = t.cfg.context.scale ∧
          (window t x).beforeScale = t.beforeScale ∧ (window t x).closed = t.closed := by
        unfold window
        split <;> exact ⟨rfl,rfl,rfl⟩
      exact ⟨(ih _).1.trans one.1,(ih _).2.1.trans one.2.1,(ih _).2.2.trans one.2.2⟩
  have none (t : State Unit μ lim) : scaleContext t e = (none,[]) := by
    cases e with
    | scale value => exact absurd rfl (other value)
    | _ => rfl
  obtain ⟨scale,before,closed⟩ := kept incoming.events (detach s).2
  simp only [update,none,Option.map_none,Option.getD_none]
  refine ⟨scale,?_,closed⟩
  rw [show s.beforeScale = _ from before.symm]
  cases (incoming.events.foldl window (detach s).2).beforeScale <;> rfl

/-- What a publisher does to a scale that is staged with the same value on both sides. A published view
takes it over. Without one it waits, or the window ends, or the view failed and nothing else waits. -/
theorem publish_staged (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim)
    (own : ∀ c, w.state.beforeScale = some c → c.scale = w.state.cfg.context.scale) :
    let post := publish mode p incoming w
    post.state.cfg.context.scale = w.state.cfg.context.scale ∧
    if post.published then post.state.beforeScale = none ∧ post.state.closed = false else
      (post.state.beforeScale = w.state.beforeScale ∧ post.state.closed = w.state.closed) ∨
      post.state.beforeScale = none ∧
        ((incoming.retry.isEmpty && w.state.ending) = true ∧ post.state.closed = true ∨
          (post.withdrawn = false → post.retry = [] ∧ post.state.host.queue.items = #[]) ∧
            post.state.closed = w.state.closed) := by
  have back : w.state.rollbackScale.cfg.context.scale = w.state.cfg.context.scale := by
    unfold State.rollbackScale
    cases h : w.state.beforeScale with
    | none => rfl
    | some c => exact own c h
  have still : w.state.restoredNews = [] := by
    unfold State.restoredNews
    cases h : w.state.beforeScale with
    | none => rfl
    | some c => simp [own c h]
  have focus : (applyFocus w.state).1.beforeScale = w.state.beforeScale ∧
      (applyFocus w.state).1.closed = w.state.closed := by
    unfold applyFocus
    split <;> exact ⟨rfl,rfl⟩
  simp only [publish]
  split
  · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  rename_i settled
  have settled : incoming.retry.isEmpty = true ∧ w.state.host.queue.items.isEmpty = true := by
    simpa using settled
  split
  · rename_i ends
    refine ⟨back,.inr ⟨rfl,.inl ⟨?_,rfl⟩⟩⟩
    simp only [State.ending,settled.1,settled.2,ends,Bool.and_self]
  rename_i stays
  have live : w.state.closed = false := by
    cases h : w.state.closed
    · rfl
    · simp [h] at stays
  split
  · split
    · unfold fallback
      split
      · exact ⟨back,.inr ⟨rfl,.inr ⟨nofun,rfl⟩⟩⟩
      · refine ⟨back,.inr ⟨rfl,.inr ?_⟩⟩
        simp only [failedFrame,State.keepView,still,Host.enqueue_nil]
        exact ⟨fun _ => ⟨trivial,by simpa using settled.2⟩,rfl⟩
    · have shown (s : State σ μ lim) : (applyFocus s).1.cfg = s.cfg ∧
          (applyFocus s).1.beforeScale = s.beforeScale ∧ (applyFocus s).1.closed = s.closed := by
        unfold applyFocus
        split <;> exact ⟨rfl,rfl,rfl⟩
      simp only [installFrame,shown,↓reduceIte]
      exact ⟨trivial,trivial,live⟩
  · exact ⟨congrArg (fun c : Config μ lim => c.context.scale) (focus_told w.state).1,.inl focus⟩

/-! ## What a turn gives to the targets of the pointer (Plan.md §4.6 H-4, §3.3) -/

/-- The deliveries of one input: those of the accepted events, and the cancellation of a press on a
protected view that time ends. Answers, a staged scale and local messages give none. -/
def inputSent (s : State σ μ lim) : HostInput μ ρ → List (Grab.Delivery μ lim)
  | .native raw => Route.batchSent (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      s.host.clock.now [raw]
  | .clock t => Route.clockSent (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route
      (s.host.clock.tick t).now
  | _ => []

/-- One input leads from the grab before it to the grab after it. -/
theorem receiveInput_sent (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
    (h : s.host.route.Anchored) :
    Grab.Paired (Grab.token s.host.route.grab) (inputSent s e)
      (Grab.token (receiveInput p s e).state.route.grab) := by
  have quiet (e : HostInput μ ρ) (other : ∀ raw, e ≠ .native raw) (still : ∀ t, e ≠ .clock t) :
      (Host.input {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host s.dispatchHost
        e).state.route.grab = s.host.route.grab := Host.input_grab _ _ _ _ e other still
  cases e with
  | native raw => exact Route.batch_sent _ s.dispatchHost.route _ [raw] h
  | clock t =>
    rw [show (receiveInput p s (.clock t)).state.route = _ from Host.clock_route _ _ _ _ t]
    exact Route.clock_sent _ s.dispatchHost.route _ h
  | scale value =>
    have : (∀ raw, s.heed (.scale value : HostInput μ ρ) ≠ .native raw) ∧
        ∀ t, s.heed (.scale value : HostInput μ ρ) ≠ .clock t := by
      constructor <;>
      · intro raw eq
        simp only [State.heed] at eq
        repeat' split at eq
        all_goals cases eq
    simp only [receiveInput,quiet _ this.1 this.2]
    exact .nil _
  | _ =>
    rw [show (receiveInput p s _).state.route.grab = s.host.route.grab from
      quiet _ (by intro _ eq; cases eq) (by intro _ eq; cases eq)]
    exact .nil _

/-- One input keeps the button of the holder among those that the validator counts as held. -/
theorem receiveInput_pressed (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
    (h : s.host.route.Anchored) (pressed : s.host.route.Pressed) :
    (receiveInput p s e).state.route.Pressed := by
  by_cases native : ∃ raw, e = .native raw
  · obtain ⟨raw,rfl⟩ := native
    exact Route.batch_pressed _ s.dispatchHost.route _ [raw] h pressed
  · have other : ∀ raw, s.heed e ≠ .native raw := by
      intro raw eq
      cases e with
      | native r => exact native ⟨r,rfl⟩
      | scale value =>
        simp only [State.heed] at eq
        repeat' split at eq
        all_goals cases eq
      | _ => cases eq
    have grab : (receiveInput p s e).state.route.grab = s.host.route.grab ∨
        (receiveInput p s e).state.route.grab = none := by
      by_cases time : ∃ t, s.heed e = .clock t
      · obtain ⟨t,eq⟩ := time
        simp only [receiveInput,eq]
        rw [Host.clock_route]
        exact ((Route.quiet_grab _ _).2.1 _).imp (·.2) (·.2)
      · exact .inl (Host.input_grab {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host
          s.dispatchHost (s.heed e) other fun t eq => time ⟨t,eq⟩)
    have still (i : HostInput μ ρ) (other : ∀ raw, i ≠ .native raw) :
        (Host.input {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host s.dispatchHost
          i).state.route.stream = s.host.route.stream := by
      have stream := Host.input_stream {p with subscriptions := fun _ => s.subscriptions} s.model
        s.cfg.host s.dispatchHost i
      dsimp only at stream
      rw [Host.input_events] at stream
      cases i with
      | native raw => exact (other raw rfl).elim
      | _ => exact stream.state.symm
    have none : (receiveInput p s e).state.route.stream = s.host.route.stream := still _ other
    intro g held
    rw [none]
    rcases grab with same | gone
    · exact pressed g (same.symm.trans held)
    · cases gone.symm.trans held

/-- The deliveries of a published view with this tree. A new scale cancels first, so that nothing is left
for the repair. -/
def drawnSent (s : State σ μ lim) (root : LaidOut μ lim) : List (Grab.Delivery μ lim) :=
  let cfg := Host.routing s.cfg.host []
  if s.rescaling.isSome then Route.settled cfg s.host.route
  else Route.presentSent cfg s.host.route root

/-- The deliveries of the end of a window. -/
def endedSent (s : State σ μ lim) : List (Grab.Delivery μ lim) :=
  Route.settled (Host.routing s.cfg.host []) s.host.route

/-- What one call of the publisher did to the grab of a window. A published view and an end lead from
the grab before to the grab after by their deliveries. Everything else leaves it. -/
def Settles (published ended : Bool) (s post : State σ μ lim) : Prop :=
  let r := s.host.route
  let q := post.host.route
  if published then ∃ root, q.root = some root ∧
    Grab.Paired (Grab.token r.grab) (drawnSent s root) (Grab.token q.grab)
  else if ended then Grab.Paired (Grab.token r.grab) (endedSent s) (Grab.token q.grab)
  else q.grab = r.grab

private theorem focus_grab (s : State σ μ lim) :
    (applyFocus s).1.host.route.grab = s.host.route.grab := by
  unfold applyFocus
  split
  · rfl
  · exact (Route.quiet_grab (Host.routing _ _) _).1 _

private theorem installFrame_settles (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) (ended : Bool) (h : s.host.route.Anchored) :
    Settles true ended s (installFrame p s f bounded).state := by
  refine ⟨f.snapshot.layout.root,?_,?_⟩
  · simp only [installFrame,focus_root,Host.present_root]
  · simp only [installFrame,focus_grab,Host.present_grab]
    unfold drawnSent
    cases ratio : s.rescaling with
    | none =>
      rw [show (s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor) = none from
        ratio]
      exact Route.present_sent (Host.routing s.cfg.host []) s.dispatchHost.route s.host.clock.now _
    | some k =>
      rw [show (s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor) = some k from
        ratio]
      have gone := Route.present_free (fresh := s.renewal == .due) (Host.routing s.cfg.host [])
        (Host.rescale s.cfg.host s.subscriptions (Host.enqueue s.dispatchHost
          (s.scaleNews (Sub.resolve (· == .main) (p.subscriptions s.model)))).state (some k)).state.route
        s.host.clock.now f.snapshot.layout.root ((Host.rescale_preserves ..).2.2 rfl)
      refine Eq.subst (motive := fun g => Grab.Paired _ _ (Grab.token g)) gone.symm ?_
      exact (Route.ended_sent (Host.routing s.cfg.host []) s.host.route k h).1

/-- The end of a window, also of one that waits for its last callbacks. -/
theorem shutdown_settles (s : State σ μ lim) (h : s.host.route.Anchored) :
    Settles false true s (shutdown s).state :=
  (Route.ended_sent (Host.routing s.cfg.host []) s.host.route 1 h).1

private theorem failed_settles (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : Error)
    (h : s.host.route.Anchored) :
    Settles (fallback mode p s e).published (fallback mode p s e).withdrawn s (fallback mode p s e).state := by
  unfold fallback
  split
  · exact (Route.ended_sent (Host.routing s.cfg.host []) s.host.route 1 h).1
  · exact rfl

/-- Every branch of the publisher of a single window. A view that could not be made, a waiting retry and
a change of the focus alone keep the grab. -/
theorem publish_settles (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (h : w.state.host.route.Anchored) :
    let post := publish mode p incoming w
    Settles post.published (incoming.retry.isEmpty && w.state.ending || post.withdrawn) w.state post.state := by
  simp only [publish]
  split
  · rename_i waits
    have open' : (incoming.retry.isEmpty && w.state.ending) = false := by
      simp only [State.ending]
      cases a : incoming.retry.isEmpty <;> cases b : w.state.host.queue.items.isEmpty <;>
        simp [a,b] at waits ⊢
    rw [open']
    exact rfl
  rename_i settled
  have settled : incoming.retry.isEmpty = true ∧ w.state.host.queue.items.isEmpty = true := by
    simpa using settled
  split
  · rename_i ends
    have over : (incoming.retry.isEmpty && w.state.ending) = true := by
      simp only [State.ending,settled.1,settled.2,ends,Bool.and_self]
    rw [over]
    exact shutdown_settles _ h
  rename_i open'
  have stays : (incoming.retry.isEmpty && w.state.ending) = false := by
    simp only [State.ending,settled.1,settled.2,Bool.true_and]
    simpa using open'
  rw [stays]
  split
  · split
    · rw [Bool.false_or]; exact failed_settles _ _ _ _ h
    · exact installFrame_settles _ _ _ _ _ h
  · exact focus_grab _

private theorem installFrame_pressed (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) (h : s.host.route.Anchored) (pressed : s.host.route.Pressed) :
    (installFrame p s f bounded).state.host.route.Pressed := by
  intro g held
  have stream : (installFrame p s f bounded).state.host.route.stream.held = s.host.route.stream.held := by
    rw [install_stream]
    unfold scaledStream
    cases s.beforeScale <;> rfl
  rw [stream]
  obtain ⟨root,_,trace⟩ := installFrame_settles p s f bounded true h
  rw [held] at trace
  rcases Grab.Paired.opened trace with ⟨was,_⟩ | ⟨pre,r,q,mid,eq,_⟩
  · obtain ⟨x,open',same⟩ := Option.map_eq_some_iff.mp was
    have := pressed x open'
    rw [show x.button = g.button from congrArg Grab.Token.button same] at this
    exact this
  · have mem : (⟨r,.down g.button q⟩ : Grab.Delivery μ lim) ∈ drawnSent s root := by
      rw [show drawnSent s root = _ from eq]; simp
    have both := Route.ended_cancels (Host.routing s.cfg.host []) s.host.route root
    simp only [drawnSent] at mem
    split at mem
    · obtain ⟨_,_,no⟩ := both.1 _ mem; cases no
    · obtain ⟨_,_,no⟩ := both.2 _ mem; cases no

/-- The publisher keeps the button of the holder among those that the validator counts as held. -/
theorem publish_pressed (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (h : w.state.host.route.Anchored) (pressed : w.state.host.route.Pressed) :
    (publish mode p incoming w).state.host.route.Pressed := by
  simp only [publish]
  split
  · exact pressed
  split
  · exact fun _ held => by cases held
  split
  · split
    · unfold fallback; split
      · exact fun _ held => by cases held
      · exact pressed
    · exact installFrame_pressed _ _ _ _ h pressed
  · intro g held
    rw [focus_stream]
    rw [focus_grab] at held
    exact pressed g held

/-- The same for a slot of a window set, in full screen too. -/
theorem publishWindow_settles (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : s.host.route.Anchored) :
    let post := publishWindow mode s w subs
    Settles post.published (s.ending || post.withdrawn) s post.state := by
  simp only [publishWindow]
  split
  · rename_i full
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at full
    rw [show s.ending = false by simp [State.ending,full.1.1.2,full.1.2]]
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact installFrame_settles _ _ _ _ _ h
    · rw [Bool.false_or]; exact failed_settles _ _ _ _ h
  · have h := publish_settles mode (windowProgram w subs) {state := s.host}
      ⟨s,[],Commands.run s.host.route.activation s.host.route.session s.host.commands [],[],[],{}⟩ h
    simp only [List.isEmpty_nil,Bool.true_and] at h
    exact h

/-! ### A first view is published

`snapshot_succeeds` gives the lookup table that the kernel cannot evaluate. The rest of the way from a
built view to the publication has no other way to fail in the first budget. -/

/-- What the first view of a window is built from: the context of the host, before anything is hovered,
pressed or focused. -/
def firstContext (cfg : Config μ lim) : Snapshot.Context lim :=
  {cfg.context with controls := ControlInput.ofRoute ({} : Host.State μ lim).route}

private theorem first_drain : Host.drain ({} : Host.State μ lim) = ⟨{},#[]⟩ := by
  simp only [Host.drain,BoundedQueue.drainFrame,BoundedQueue.drain]
  simp

private theorem first_work (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim) (model : σ) :
    let s : State σ μ lim := {cfg,model,dirty := true}
    let w := (update mode p s (receiveInput p s .pump) [] (.pump : HostInput μ ρ)).state
    w.host.queue.items = #[] ∧ w.closed = false ∧ w.closing = false ∧ w.dirty = true ∧
    w.tree = none ∧ w.front = none ∧ w.model = model ∧ w.cfg.context = firstContext cfg ∧
    w.cfg.target.w = cfg.target.w ∧ w.cfg.target.h = cfg.target.h ∧
    w.animation.targets = none ∧ w.animation.tracks = [] ∧ w.animation.controls = {} ∧ w.transitions = {} ∧
    w.animation.forceReduce = false ∧ w.host.route = ({} : Host.State μ lim).route := by
  have edit : mode.edit none [] = .ok none := by cases mode <;> rfl
  have app : mode.application [] = [] := by cases mode <;> rfl
  have empty : ({cfg,model,dirty := true} : State σ μ lim).dispatchHost = {} := rfl
  have fold : Snapshot.fold p model [] = ⟨model,[]⟩ := rfl
  dsimp only [update,receiveInput,Host.input,State.heed,detach]
  rw [empty,first_drain]
  dsimp only [Host.Portion.messages,Array.toList_empty,List.filterMap_nil]
  rw [app,fold,edit]
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp only [List.foldl_nil,Bool.true_or]
  · rfl

private theorem loop_succeeds {α β : Type} (P : β → Prop) (f : α → β → Result (ForInStep β)) (xs : List α)
    (step : ∀ x ∈ xs, ∀ b, P b → ∃ c, f x b = .ok (.yield c) ∧ P c) (b : β) (h : P b) :
    ∃ c, forIn xs b f = .ok c ∧ P c := by
  induction xs generalizing b with
  | nil => exact ⟨b,rfl,h⟩
  | cons x xs ih =>
    obtain ⟨c,did,next⟩ := step x (.head _) b h
    obtain ⟨d,rest,last⟩ := ih (fun y mem => step y (.tail _ mem)) c next
    exact ⟨d,by rw [List.forIn_cons,did]; exact rest,last⟩

private theorem bind_succeeds {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Result α}
    {k : α → Result β} (first : ∃ a, x = .ok a ∧ P a) (next : ∀ a, P a → ∃ b, k a = .ok b ∧ Q b) :
    ∃ b, (x >>= k) = .ok b ∧ Q b := by
  obtain ⟨a,rfl,h⟩ := first
  exact next a h

private theorem stage_succeeds (enabled force : Bool) (now : Nat)
    (session : Lifecycle.Session μ) (input : ControlInput) (model : LaidOut μ lim)
    (settings : ∀ t ∈ Focus.nodes model, ∃ x, t.env.read .reduceMotion = .ok x) :
    ∃ out, ({} : WindowAnimation.Controls).stage enabled force now session input model = .ok out ∧
      out.1.live = [] := by
  unfold WindowAnimation.Controls.stage
  split
  · exact ⟨_,rfl,rfl⟩
  simp only [List.foldl_nil,Std.HashMap.getElem?_empty]
  refine bind_succeeds (loop_succeeds
    (fun b : List ControlMotion.Target × List ControlMotion.Motion × List Error => b.2.1 = []) _ _
    (fun t mem b idle => ?_) _ rfl) (fun b idle => ⟨_,rfl,by rw [idle]; rfl⟩)
  obtain ⟨reduce,known⟩ := settings t mem
  have read : ∃ target, ControlMotion.read session input t = .ok target := by
    simp only [ControlMotion.read,known]
    split
    · exact ⟨_,rfl⟩
    · split <;> exact ⟨_,rfl⟩
  obtain ⟨target,read⟩ := read
  rw [read]
  cases target with
  | none => exact ⟨_,rfl,idle⟩
  | some target => exact ⟨_,rfl,idle⟩

private theorem presented_preorder (t : LaidOut μ lim) : Transactions.presented t = A11y.preorder t := by
  rw [Transactions.presented,A11y.preorder]
  congr 2
  funext child
  exact presented_preorder child.val
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

private theorem first_layers (src : Transitions.Source μ lim) (time : Nat) (viewport : IRect)
    (force : Bool) : (∃ v, (({} : Transitions.State).advance time force).compose src time viewport force = .ok v) ∧ (({} : Transitions.State).advance time force).live src time force = src.root := by
  have none : ({} : Transitions.State).advance time force = {} := by
    unfold Transitions.State.advance
    split <;> simp
  have still : Transitions.poses {} src.snapshot time force = ∅ := by
    unfold Transitions.poses
    cases force <;> rfl
  rw [none]
  exact ⟨⟨_,by
      simp only [Transitions.State.compose,still,List.filterMap_nil,ite_self,List.isEmpty_nil,
        Std.HashMap.isEmpty_empty,Bool.and_self,↓reduceIte,pure,Except.pure]
      rfl⟩,
    by simp [Transitions.State.live,still]⟩

/-- The first budget publishes a view if the first scene can be built and its nodes are fit for the
table of lifetimes. The surface has to fit its limit, and no command of the program comes first. -/
theorem startWith_published (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (quiet : p.init.2 = []) (wide : cfg.target.w ≤ lim.side) (high : cfg.target.h ≤ lim.side)
    (f : Snapshot.Frame σ μ ε lim)
    (built : Snapshot.buildWith mode.prepare (firstContext cfg) p none ⟨p.init.1,[]⟩ = .ok f)
    (distinct : ((Transactions.presented f.layout.root).map LaidOut.id).Nodup)
    (live : ∀ t ∈ Transactions.presented f.layout.root, t.id ∈ (Lifecycle.roster (some f.tree)).ids)
    (settings : ∀ t ∈ Transactions.presented f.layout.root, (∃ x, t.env.read .colorScheme = .ok x) ∧
      (∃ x, t.env.read .contrast = .ok x) ∧ ∃ x, t.env.read .reduceMotion = .ok x) :
    (startWith mode p cfg).2.published = true ∧
      ∃ c, (startWith mode p cfg).1.host.route.root = some {f.layout.root with composition := some c} := by
  have work := first_work mode p cfg p.init.1
  dsimp only at work
  simp only [startWith,startOwned,stepWith,finish,quiet]
  generalize update mode p _ _ [] _ = w at work ⊢
  obtain ⟨s,processed,issued,errors,refused,added⟩ := w
  obtain ⟨queue,closed,closing,dirty,tree,front,model,context,tw,th,targets,tracks,controls,transitions,force,
    route⟩ := work
  dsimp only at *
  have rendered : ∃ a r, s.prepare f = .ok a ∧
      (a.frame s).layout.root = {f.layout.root with composition := some a.composition} ∧
      render mode p s = .ok r := by
    obtain ⟨snap,took⟩ := Transactions.snapshot_succeeds (session := prospective s f.tree) distinct
      (fun t mem => (Lifecycle.alive_iff _ _).mpr (live t mem)) settings (firstContext cfg).controls
    obtain ⟨moved,steady,idle⟩ := stage_succeeds (lim := lim) s.cfg.controlMotion s.animation.forceReduce
      s.animation.clock.animation (prospective s f.tree) (firstContext cfg).controls f.layout.root
      (fun t mem => (settings t (by
        rw [Focus.nodes,A11y.nodes_eq,← presented_preorder] at mem; exact mem)).2.2)
    have base : s.animation.publish s.cfg.context (prospective s f.tree) f =
        .ok ⟨(s.animation.stage lim snap).1,f,(s.animation.stage lim snap).2⟩ := by
      have still : (s.animation.stage lim snap).1.tracks = [] := by
        simp [WindowAnimation.State.stage,WindowAnimation.State.updates,targets]
      simp only [WindowAnimation.State.publish,context,took,WindowAnimation.State.project,still,bind,
        Except.bind,pure,Except.pure,List.isEmpty_nil,ite_true]
    have paint : s.animation.controls.publish s.cfg.controlMotion s.animation.forceReduce
        s.animation.clock.animation (prospective s f.tree) s.cfg.context f.layout.root f =
        .ok ⟨moved.1,f.painted,moved.2⟩ := by
      simp only [WindowAnimation.Controls.publish,controls,context,steady,idle,bind,Except.bind,pure,
        Except.pure,List.isEmpty_nil,ite_true]
    have still : (s.animation.stage lim snap).1.tracks = [] ∧
        (s.animation.stage lim snap).1.targets = some snap := by
      simp [WindowAnimation.State.stage,WindowAnimation.State.updates,targets]
    have calm : ∀ src : Transitions.Source μ lim, s.stageTransitions src =
        .ok (({} : Transitions.State).advance s.animation.clock.animation s.animation.forceReduce) := by
      intro src
      simp only [State.stageTransitions,State.selectTransitions,force,targets]
      rfl
    have ready : ∃ a, s.prepare f = .ok a ∧
        (a.frame s).layout.root = {f.layout.root with composition := some a.composition} := by
      have composed (src : Transitions.Source μ lim) := (first_layers src s.animation.clock.animation s.viewport
        s.animation.forceReduce).1
      obtain ⟨c,composed⟩ := composed ⟨snap,f.layout.root,f.painted,s.cfg.context.scale,s.cfg.context.clip,fun _ => none⟩
      simp only [State.prepare,base,paint,State.sampled,still,calm,composed,bind,Except.bind,pure,
        Except.pure,List.isEmpty_nil,Bool.true_or,ite_true]
      exact ⟨_,rfl,by
        exact congrArg (fun r : LaidOut μ lim => {r with composition := some c}) (first_layers (lim := lim) _ _ s.viewport _).2⟩
    obtain ⟨a,ready,root⟩ := ready
    have drawn (old) : ∃ out, Presentation.layerPresent Presentation.dispatchPresent old s.cfg.target
        (s.front.map Cache.toFront) (a.frame s) = .ok out := by
      have eq := Presentation.layerPresent_eq (congrFun (congrFun (congrFun (congrFun
        Presentation.present_eq_dispatchPresent σ) μ) ε) lim) old s.cfg.target
        (s.front.map Cache.toFront) (a.frame s)
      cases got : Presentation.layerPresent Presentation.dispatchPresent old s.cfg.target
        (s.front.map Cache.toFront) (a.frame s) with
      | ok out => exact ⟨out,rfl⟩
      | error e =>
        rw [got] at eq
        have w := (Limits.check_eq_ok_iff lim .side s.cfg.target.w).mpr (tw ▸ wide)
        have h := (Limits.check_eq_ok_iff lim .side s.cfg.target.h).mpr (th ▸ high)
        simp only [Presentation.present,w,h,bind,Except.bind] at eq
        cases eq
    obtain ⟨out,drawn⟩ := drawn ((s.front.map Cache.layerCache).getD [])
    rw [← context,← tree,← model] at built
    have drew : ∃ r, render mode p s = .ok r := by
      simp only [render,built,ready,drawn,bind,Except.bind]
      exact ⟨_,rfl⟩
    obtain ⟨r,drew⟩ := drew
    exact ⟨a,r,ready,root,drew⟩
  obtain ⟨b,r,prepared,kept,rendered⟩ := rendered
  have retry : (receiveInput p ({cfg,model := p.init.1,dirty := true} : State σ μ lim)
    (.pump : HostInput μ ρ)).retry = [] := rfl
  have published : (publish mode p (receiveInput p ({cfg,model := p.init.1,dirty := true} : State σ μ lim)
      (.pump : HostInput μ ρ)) ⟨s,processed,issued,errors,refused,added⟩).published = true := by
    simp only [publish,retry,queue,closed,closing,dirty]
    simp
    split
    · rename_i bad; exact absurd (rendered.symm.trans bad) (by simp)
    · rfl
  refine ⟨published,?_⟩
  obtain ⟨_,g,a,same,ready,_,_,root,_⟩ := publish_snapshot mode p _ _ published
  have at' := publish_model mode p (receiveInput p ({cfg,model := p.init.1,dirty := true} : State σ μ lim)
      (.pump : HostInput μ ρ)) ⟨s,processed,issued,errors,refused,added⟩
  rw [at'] at same
  dsimp only at same ready root
  rw [context,tree,model,built] at same
  cases same
  cases ready.symm.trans prepared
  exact ⟨_,root.trans (congrArg some kept)⟩

private theorem area_prepared (mode : Mode μ) (v : View μ) (area : v.one.Area) (depth : 0 < lim.treeDepth)
    (nodes : 0 < lim.nodes) : ∃ r, mode.prepare lim none v = .ok r ∧ r.shape = v.one := by
  cases mode with
  | ordinary =>
    refine ⟨Reconcile.withResolver Keyed.resolve none v.one,?_,Reconcile.atPath_shape ..⟩
    simp only [Mode.prepare,Snapshot.keyed,ViewM.checked,area.validate depth nodes,bind,Except.bind,
      pure,Except.pure]
  | localState => exact LocalState.render_area v area depth nodes Keyed.resolve

/-- The first budget publishes a view of every program that starts without commands and shows a plain
area first. The model, the update function, the subscriptions, the other scenes, the handlers and look
of the area, the fonts, the constraints, the scale and the policies are free. -/
theorem startWith_area (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (quiet : p.init.2 = []) (area : (p.scene p.init.1).content.one.Area)
    (wide : cfg.target.w ≤ lim.side) (high : cfg.target.h ≤ lim.side)
    (depth : 4 ≤ lim.treeDepth) (nodes : 5 ≤ lim.nodes) (children : 1 ≤ lim.children)
    (readable : cfg.context.env.Readable) :
    (startWith mode p cfg).2.published = true ∧ ∃ root : LaidOut μ lim,
      (startWith mode p cfg).1.host.route.root = some root ∧
      root.source.shape = (p.scene p.init.1).content.one ∧ root.children = #[] := by
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩,⟨_,h₄⟩,⟨_,h₅⟩⟩ := readable
  obtain ⟨r,prepared,shape⟩ := area_prepared mode _ area (Nat.lt_of_lt_of_le (by decide) depth)
    (Nat.lt_of_lt_of_le (by decide) nodes)
  rw [← shape] at area
  obtain ⟨m,out,measured,placed,here⟩ := r.area_placed area (Nat.lt_of_lt_of_le (by decide) depth)
    (Nat.lt_of_lt_of_le (by decide) nodes) cfg.context.fonts cfg.context.env h₁ h₂
    cfg.context.constraints cfg.context.origin cfg.context.clip
  obtain ⟨painted,paint⟩ := here.painted area depth nodes children h₃ h₄ cfg.context.scale
    (firstContext cfg).controls rfl
  have alone : Transactions.presented out.root = [out.root] := by
    rw [Transactions.presented]
    simp [here.children]
  have same : out.root.env = cfg.context.env := congrArg Env.mk here.env
  have done := startWith_published mode p cfg quiet wide high
    ⟨⟨p.init.1,[]⟩,(p.scene p.init.1).title,r,Keyed.diagnostics r,out,painted,painted.displayList,rfl⟩
    (by simp only [Snapshot.buildWith,firstContext,prepared,measured,placed,bind,Except.bind]
        simp only [firstContext] at paint
        rw [paint]
        rfl)
    (by simp [alone])
    (by intro t mem
        rw [alone,List.mem_singleton] at mem
        subst mem
        rw [LaidOut.id,here.source]
        exact Lifecycle.root_registered r)
    (by intro t mem
        rw [alone,List.mem_singleton] at mem
        subst mem
        rw [same]
        exact ⟨⟨_,h₃⟩,⟨_,h₄⟩,⟨_,h₅⟩⟩)
  obtain ⟨published,c,root⟩ := done
  exact ⟨published,_,root,here.source ▸ shape,here.children⟩

/-! ## The levels of what a window keeps (Plan.md §4.1 S-4, review/PLAN.md §7c) -/

/-- What layout and paint have accepted is within the limits, whatever policy prepared the tree: the
retained tree, and the tree for input with twice its levels, because each view is painted as two. -/
theorem build_fits {prepare : Snapshot.Prepare μ} {cfg : Snapshot.Context lim} {p : Program σ μ ε ρ}
    {old : Option (Retained μ)} {b : Snapshot.Batch σ μ ε} {f : Snapshot.Frame σ μ ε lim}
    (h : Snapshot.buildWith prepare cfg p old b = .ok f) :
    Nested.Fits lim f.tree ∧ f.layout.root.source = f.tree ∧ Nested.Fits lim f.layout.root ∧
      2 * Nested.depth f.layout.root ≤ lim.treeDepth := by
  obtain ⟨_,_,_,_,m,measured,placed,painted,_⟩ := Snapshot.buildWith_ok _ _ _ _ _ _ h
  obtain ⟨fits,source,depth,nodes,_⟩ := Retained.toLayout_depth measured
  obtain ⟨same,levels,count⟩ := MeasuredTree.place_depth placed
  obtain ⟨two,_,_,room,_⟩ := LaidOut.paint_depth painted
  have := fits.2
  exact ⟨fits,same.trans source,⟨by omega,by omega⟩,by omega⟩

/-- Preparing a frame, with every animation, transition and scroll correction, keeps the retained tree and
the shape of the layout. -/
theorem State.prepare_fits {s : State σ μ lim} {f : Snapshot.Frame σ μ ε lim} {a : Prepared σ μ ε lim}
    (h : s.prepare f = .ok a) :
    (a.frame s).tree = f.tree ∧
      Nested.depth (a.frame s).layout.root = Nested.depth f.layout.root ∧
      Nested.nodes (a.frame s).layout.root = Nested.nodes f.layout.root ∧
      (a.frame s).layout.root.source.children = f.layout.root.source.children := by
  obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ (s.prepare_ok f a h).1
  obtain ⟨_,tree,_,_,rest⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
  have base : Nested.depth a.base.frame.layout.root = Nested.depth f.layout.root ∧
      Nested.nodes a.base.frame.layout.root = Nested.nodes f.layout.root ∧
      a.base.frame.layout.root.source.children = f.layout.root.source.children := by
    split at rest
    · rw [rest]; exact ⟨rfl,rfl,rfl⟩
    · rw [rest.1]
      exact ⟨(LaidOut.present_depth ..).1,(LaidOut.present_depth ..).2,LaidOut.present_source ..⟩
  have live := a.layers.live_depth (a.source s.cfg.context) s.animation.clock.animation
    s.animation.forceReduce
  exact ⟨tree,(LaidOut.drawn_depth _ _).1.trans (live.1.trans base.1),
    (LaidOut.drawn_depth _ _).2.trans (live.2.1.trans base.2.1),live.2.2.trans base.2.2⟩

/-- What layout has accepted has every paragraph within the limit. -/
theorem build_worded {prepare : Snapshot.Prepare μ} {cfg : Snapshot.Context lim} {p : Program σ μ ε ρ}
    {old : Option (Retained μ)} {b : Snapshot.Batch σ μ ε} {f : Snapshot.Frame σ μ ε lim}
    (h : Snapshot.buildWith prepare cfg p old b = .ok f) : f.layout.root.Worded := by
  obtain ⟨_,_,_,_,m,measured,placed,_,_⟩ := Snapshot.buildWith_ok _ _ _ _ _ _ h
  exact Retained.toLayout_worded measured placed

/-- Preparing a frame, with every animation and transition, keeps the paragraphs. -/
theorem State.prepare_worded {s : State σ μ lim} {f : Snapshot.Frame σ μ ε lim} {a : Prepared σ μ ε lim}
    (h : s.prepare f = .ok a) (few : f.layout.root.Worded) : (a.frame s).layout.root.Worded := by
  obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ (s.prepare_ok f a h).1
  obtain ⟨_,_,_,_,rest⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
  have base : a.base.frame.layout.root.Worded := by
    split at rest
    · rw [rest]; exact few
    · rw [rest.1]; exact LaidOut.present_worded few _ _
  exact (a.layers.live_worded (src := a.source s.cfg.context) base _ _).drawn _

/-- The clip of the title strip changes no paragraph. -/
theorem guardRoot_worded (chrome : WindowChrome) (bars : List DisplayList) {root : LaidOut μ lim} (few : root.Worded) :
    (guardRoot chrome root bars).Worded :=
  .node (fun p eq => few root .self p eq) fun _ mem => few.child mem

/-- The retained tree of a window, if there is one, is within the limits. -/
def State.TreeFits (s : State σ μ lim) : Prop := ∀ r, s.tree = some r → Nested.Fits lim r

private theorem edits_fits {live next : Option (Retained (LocalMsg μ))} {messages : List (LocalMsg μ)}
    (h : Snapshot.edits live messages = .ok next) (fits : ∀ r, live = some r → Nested.Fits lim r) :
    ∀ r, next = some r → Nested.Fits lim r := by
  unfold Snapshot.edits at h
  induction messages generalizing live with
  | nil => cases h; exact fits
  | cons m messages ih =>
    rw [List.foldlM_cons] at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    rename_i one
    refine ih h ?_
    cases m with
    | app => cases one; exact fits
    | set id payload =>
      cases live with
      | none => contradiction
      | some tree =>
        dsimp only at one
        split at one <;> cases one
        rename_i written
        intro r eq
        cases eq
        exact (fits tree rfl).congr (LocalState.write_depth written)
    | _ => contradiction

/-- Local edits and scrolling keep it within them. -/
theorem update_fits (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (commands : List (Cmd μ ε)) (input : HostInput μ ρ)
    (drive : Scheduler.Drive) (fits : s.TreeFits) :
    (update mode p s incoming commands input drive).state.TreeFits := by
  intro r eq
  simp only [update,detach] at eq
  obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp eq
  refine Nested.Fits.congr ?_ (ScrollMotion.Output.applyTo_depth ..)
  split at found
  · rename_i ok
    cases mode with
    | ordinary => cases ok; exact fits t found
    | localState => exact edits_fits ok fits t found
  · exact fits t found

private theorem focus_tree (s : State σ μ lim) : (applyFocus s).1.tree = s.tree := by
  unfold applyFocus
  split <;> rfl

/-- So does the publisher. A new tree was accepted by layout. -/
theorem publish_fits (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (fits : w.state.TreeFits) : (publish mode p incoming w).state.TreeFits := by
  unfold publish
  dsimp only
  split
  · exact fits
  split
  · exact fun _ none => (nomatch none)
  split
  · split
    · unfold fallback; split
      · exact fun _ none => (nomatch none)
      · exact fits
    · rename_i f ok
      intro r eq
      simp only [installFrame,focus_tree] at eq
      obtain ⟨target,a,built,made,shown,_⟩ := render_ok mode p w.state f ok
      have tree : f.snapshot.tree = target.tree := by
        rw [(Presentation.present_ok _ _ _ _ shown).1]
        exact (State.prepare_fits made).1
      cases eq
      exact tree ▸ (build_fits built).1
  · intro r eq
    rw [focus_tree] at eq
    exact fits r eq

/-- So does every step of a window. -/
theorem stepWith_fits (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
    (commands : List (Cmd μ ε)) (fits : s.TreeFits) : (stepWith mode p s e commands).1.TreeFits :=
  publish_fits mode p _ _ (update_fits mode p s _ commands e .grid fits)

/-! ## Everything that a window stores between two frames (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

The next frame walks the retained tree, the captured paint of the last view, the drawings of departed views
and the records of the animations, also after a refused view and after a failed frame. All of them were
accepted by a check when they were made, and nothing makes them larger. -/

/-- A drawing within the limits of `DisplayList.validate`. -/
def DrawingFits (lim : Limits) (d : DisplayList) : Prop := d.depth ≤ lim.treeDepth ∧ d.nodes ≤ lim.nodes

/-- What a window keeps for its next frame is within the limits. -/
structure State.Stored (s : State σ μ lim) : Prop where
  /-- The tree that the next view is reconciled with. -/
  tree : s.TreeFits
  /-- The drawing on the screen. -/
  front : ∀ c, s.front = some c → DrawingFits lim c.displayList
  /-- The paint kept for views that may depart. -/
  capture : ∀ c, s.front.bind Cache.capture = some c →
    Nested.Fits lim c.painted.root ∧ DrawingFits lim c.painted.displayList
  /-- Views that enter, and the drawings of those that left. -/
  transitions : s.transitions.Bounded lim
  /-- The records of the animations. -/
  animation : s.animation.Bounded lim
  /-- Scroll positions that the next update corrects. -/
  corrections : s.scrollFix.length ≤ lim.nodes
  /-- The drawn layers that the next frame can use again. -/
  layers : ∀ c, s.front = some c → Presentation.LayerFits lim c.layerCache

/-- A window that was never drawn stores nothing. -/
theorem State.Stored.blank {s : State σ μ lim} (tree : s.tree = none) (front : s.front = none)
    (transitions : s.transitions = {}) (animation : s.animation.Bounded lim)
    (corrections : s.scrollFix = []) : s.Stored where
  tree r eq := by rw [tree] at eq; contradiction
  front c eq := by rw [front] at eq; contradiction
  capture c eq := by rw [front] at eq; contradiction
  transitions := transitions ▸ .empty lim
  animation := animation
  corrections := by rw [corrections]; exact Nat.zero_le _
  layers c eq := by rw [front] at eq; contradiction

private theorem animate_bounded {s : State σ μ lim} (h : s.animation.Bounded lim) (input : HostInput μ ρ)
    (accepted : List (μ × Option Animation)) (drive : Scheduler.Drive) :
    (animate s input accepted drive).1.Bounded lim := by
  unfold animate
  dsimp only
  split
  · split <;> exact ⟨h.targets,h.tracks,h.controls,h.live,h.scroll⟩
  · exact ⟨h.targets,h.tracks,h.controls,h.live,h.scroll⟩
  · exact ⟨h.targets,h.tracks,h.controls,h.live,h.scroll⟩

/-- Input, messages, commands, local edits and scrolling keep all of it within the limits. -/
theorem update_stored (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (commands : List (Cmd μ ε)) (input : HostInput μ ρ)
    (drive : Scheduler.Drive) (h : s.Stored) :
    (update mode p s incoming commands input drive).state.Stored := by
  have kept (events : List Event) (t : State Unit μ lim) :
      (events.foldl window t).front = t.front ∧ (events.foldl window t).transitions = t.transitions := by
    induction events generalizing t with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      rw [List.foldl_cons,(ih _).1,(ih _).2]
      unfold window
      split <;> exact ⟨rfl,rfl⟩
  have front : (update mode p s incoming commands input drive).state.front = s.front :=
    (kept incoming.events (detach s).2).1
  have transitions : (update mode p s incoming commands input drive).state.transitions = s.transitions :=
    (kept incoming.events (detach s).2).2
  have moved := animate_bounded (s := (detach s).2) h.animation input
    (Host.drain incoming.state).transactions drive
  exact {
    tree := update_fits mode p s incoming commands input drive h.tree
    front := fun c eq => h.front c (front ▸ eq)
    capture := fun c eq => h.capture c (front ▸ eq)
    transitions := transitions ▸ h.transitions
    animation := ⟨moved.targets,moved.tracks,moved.controls,moved.live,
      (ScrollMotion.State.update_few ..).1⟩
    corrections := Nat.zero_le _
    layers := fun c eq => h.layers c (front ▸ eq) }

private theorem focus_stored {s : State σ μ lim} (h : s.Stored) : (applyFocus s).1.Stored := by
  unfold applyFocus
  split
  · exact h
  · exact ⟨h.tree,h.front,h.capture,h.transitions,h.animation,h.corrections,h.layers⟩

private theorem paint_valid {t : LaidOut μ lim} {scale : Scale} {input : ControlInput}
    {samples : NodeId → Option ControlMotion.Values} {out : PaintedTree}
    (h : t.paint scale input samples = .ok out) : out.displayList.WellFormed lim := by
  simp only [LaidOut.paint,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

private theorem select_bounded {s : State σ μ lim} {src : Transitions.Source μ lim} {out : Transitions.State}
    (old : s.transitions.Bounded lim) (h : s.stageTransitions src = .ok out) : out.Bounded lim := by
  simp only [State.stageTransitions,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i selected chosen
  cases h
  refine Transitions.State.advance_bounded ?_ _ _
  simp only [State.selectTransitions,bind,Except.bind,pure,Except.pure] at chosen
  repeat' split at chosen
  all_goals first
    | contradiction
    | exact Transitions.update_bounded chosen
    | exact Transitions.insertions_bounded chosen
    | (cases chosen; first | exact .empty lim | exact old)

private theorem repairScroll_few (s : State σ μ lim) (session : Lifecycle.Session μ) (root : LaidOut μ lim) :
    (s.repairScroll session root).state.tracks.length ≤ lim.nodes ∧
      (s.repairScroll session root).writes.length ≤ lim.nodes := by
  unfold State.repairScroll
  simp only [Id.run,pure]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · have few := ScrollMotion.State.repair_few s.animation.scroll
      {s.host.route with session,root := some root,shapeless := false,shapeless_ok := by simp}
      s.animation.clock.animation s.animation.forceReduce
    exact ⟨few.1,Nat.le_trans (List.length_filter_le ..) few.2⟩

/-- The scroll tracks and the corrections of a prepared frame. -/
theorem State.prepare_scroll {s : State σ μ lim} {f : Snapshot.Frame σ μ ε lim} {a : Prepared σ μ ε lim}
    (made : s.prepare f = .ok a) :
    a.scroll.state.tracks.length ≤ lim.nodes ∧ a.scroll.writes.length ≤ lim.nodes := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at made
  repeat' split at made
  all_goals first
    | contradiction
    | (cases made; exact ⟨Nat.zero_le _,Nat.zero_le _⟩)
    | (cases made; exact repairScroll_few ..)

/-- A prepared frame stores only what a check has accepted. -/
theorem State.prepare_stored {s : State σ μ lim} {prepare : Snapshot.Prepare μ} {p : Program σ μ ε ρ}
    {b : Snapshot.Batch σ μ ε} {f : Snapshot.Frame σ μ ε lim} {a : Prepared σ μ ε lim}
    (old : s.transitions.Bounded lim) (built : Snapshot.buildWith prepare s.cfg.context p s.tree b = .ok f)
    (made : s.prepare f = .ok a) :
    Nested.Fits lim (a.frame s).tree ∧ a.painted.displayList.WellFormed lim ∧
      (∀ c, a.capture s = some c → Nested.Fits lim c.painted.root ∧ DrawingFits lim c.painted.displayList) ∧
      a.layers.Bounded lim ∧ (a.animation s).Bounded lim ∧ a.scroll.writes.length ≤ lim.nodes := by
  obtain ⟨tree,_,root,_⟩ := build_fits built
  obtain ⟨_,_,_,_,m,_,_,first,_⟩ := Snapshot.buildWith_ok _ _ _ _ _ _ built
  obtain ⟨moved,controls,_,staged,composed⟩ := s.prepare_ok f a made
  obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ moved
  obtain ⟨_,_,_,_,rest⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
  have painted : a.base.frame.layout.root.paint s.cfg.context.scale s.cfg.context.controls =
      .ok a.base.frame.painted := by
    split at rest
    · rw [rest]; exact first
    · exact rest.2
  obtain ⟨interactions,_,sampled⟩ := WindowAnimation.Controls.publish_ok _ _ _ _ _ _ _ _ _ controls painted
  have shape := State.prepare_fits made
  have same : Nested.nodes a.base.frame.layout.root = Nested.nodes f.layout.root := by
    split at rest
    · rw [rest]
    · rw [rest.1]; exact (LaidOut.present_depth ..).2
  have levels := LaidOut.paint_depth sampled
  have valid := paint_valid sampled
  have fits := valid.depth_le
  have records := WindowAnimation.State.publish_bounded moved root.2
  have moving := WindowAnimation.Controls.stage_size interactions
  have limit := root.2
  refine ⟨shape.1 ▸ tree,a.layers.paint_fits (src := a.source s.cfg.context) valid composed,?_,
    select_bounded old staged,⟨records.1,records.2,?_,?_,?_⟩,?_⟩
  · intro c eq
    unfold Prepared.capture at eq
    split at eq <;> cases eq
    refine ⟨⟨?_,?_⟩,fits⟩ <;> dsimp only
    · have := levels.1; have := levels.2.1; have := levels.2.2.2.1
      omega
    · have := levels.2.2.1
      omega
  · exact Nat.le_trans moving.1 limit
  · exact Nat.le_trans moving.2 limit
  · exact (State.prepare_scroll made).1
  · exact (State.prepare_scroll made).2

private theorem render_layers {mode : Mode μ} {p : Program σ μ ε ρ} {s : State σ μ lim}
    {f : Rendered σ μ ε lim} (ok : render mode p s = .ok f) : Presentation.LayerFits lim f.layerCache := by
  simp only [render,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact Presentation.layerPresent_fits (by assumption)

private theorem install_stored (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) (tree : Nested.Fits lim f.snapshot.tree)
    (front : DrawingFits lim f.front.displayList)
    (capture : ∀ c, f.capture = some c →
      Nested.Fits lim c.painted.root ∧ DrawingFits lim c.painted.displayList)
    (transitions : f.transitions.Bounded lim) (animation : f.animation.Bounded lim)
    (corrections : f.scrollFix.length ≤ lim.nodes) (layers : Presentation.LayerFits lim f.layerCache) :
    (installFrame p s f bounded).state.Stored := by
  unfold installFrame
  dsimp only
  generalize hs : ({s with
    beforeScale := none, host := _, stagedDrag := none, animation := f.animation, scrollFix := f.scrollFix
    transitions := f.transitions, front := some _, tree := some f.snapshot.tree, subscriptions := _
    reported := _, title := f.snapshot.title, dirty := false, renewal := s.renewal.shown, cfg.target.force := false} : State σ μ lim) = next
  have h : next.Stored := by
    subst hs
    exact ⟨fun _ eq => by cases eq; exact tree,fun _ eq => by cases eq; exact front,
      fun c eq => capture c eq,transitions,animation,corrections,fun _ eq => by cases eq; exact layers⟩
  have := focus_stored h
  exact ⟨this.tree,this.front,this.capture,this.transitions,this.animation,this.corrections,this.layers⟩

/-- The end of a window drops all of it. -/
theorem shutdown_stored (s : State σ μ lim) : (shutdown s).state.Stored :=
  .blank rfl rfl rfl (.empty lim) rfl

/-- A kept view keeps what was stored. -/
theorem keepView_stored {s : State σ μ lim} (h : s.Stored) : s.keepView.state.Stored :=
  ⟨h.tree,h.front,h.capture,h.transitions,h.animation,h.corrections,h.layers⟩

private theorem failed_stored (mode : Mode μ) (p : Program σ μ ε ρ) {s : State σ μ lim} (h : s.Stored) (e : Error) :
    (fallback mode p s e).state.Stored := by
  unfold fallback
  split
  · refine State.Stored.mk (fun _ no => nomatch no) (fun c eq => ?_) (fun c eq => ?_) (.empty lim)
      ⟨fun _ no => (nomatch no),Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (Nat.zero_le _) (fun c eq => ?_)
    · obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact h.front x at_
    · obtain ⟨x,at_,no⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp at_
      cases no
    · obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact h.layers x at_
  · exact ⟨h.tree,h.front,h.capture,.empty lim,⟨h.animation.targets,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,
      Nat.zero_le _,h.layers⟩

/-- A publication keeps it within the limits: a new view was accepted, a refused one changes nothing. -/
theorem publish_stored (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (h : w.state.Stored) : (publish mode p incoming w).state.Stored := by
  unfold publish
  dsimp only
  split
  · exact h
  split
  · exact shutdown_stored _
  split
  · split
    · exact failed_stored _ _ h _
    · rename_i f ok
      obtain ⟨target,a,built,made,shown,animation,transitions,capture,fixes,_⟩ := render_ok mode p w.state f ok
      obtain ⟨tree,valid,captured,layers,moving,writes⟩ := State.prepare_stored h.transitions built made
      have info := Presentation.present_ok _ _ _ _ shown
      exact install_stored p w.state f _ (info.1 ▸ tree) (info.2.2.1 ▸ valid.depth_le)
        (capture ▸ captured) (transitions ▸ layers) (animation ▸ moving) (fixes ▸ writes) (render_layers ok)
  · exact focus_stored h

/-- The same for a slot of a set of windows, also in full screen. -/
theorem publishWindow_stored (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : s.Stored) : (publishWindow mode s w subs).state.Stored := by
  unfold publishWindow
  dsimp only
  split
  · rename_i draws
    simp only [Bool.and_eq_true] at draws
    have full := draws.1.1.1.1
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      rename_i f built
      split at ok <;> try contradiction
      rename_i a made
      repeat' split at ok
      all_goals try contradiction
      rename_i valid _ accepted
      cases ok
      have info := Presentation.present_ok _ _ _ _ accepted
      have built' : Snapshot.buildWith mode.prepare (s.framed w).cfg.context (windowProgram w subs)
          (s.framed w).tree ⟨s.model,[]⟩ = .ok f := by
        simp only [State.framed,full,↓reduceIte]; exact built
      have made' : (s.framed w).prepare f = .ok a := by
        simp only [State.framed,full,↓reduceIte]; exact made
      have still : (s.framed w).transitions.Bounded lim := by
        simp only [State.framed,full,↓reduceIte]; exact h.transitions
      have stored := State.prepare_stored still built' made'
      simp only [State.framed,full,↓reduceIte] at stored
      obtain ⟨tree,_,captured,layers,moving,writes⟩ := stored
      exact install_stored _ s _ _ (info.1 ▸ tree) (info.2.2.1 ▸ DisplayList.WellFormed.depth_le valid)
        captured layers moving writes ⟨Nat.zero_le _,Nat.zero_le _⟩
    · exact failed_stored _ _ h _
  · exact publish_stored _ _ _ _ h

/-- Every step of a window. -/
theorem stepWith_stored (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
    (commands : List (Cmd μ ε)) (h : s.Stored) : (stepWith mode p s e commands).1.Stored :=
  have := publish_stored mode p (receiveInput p s e) _ (update_stored mode p s _ commands e .grid h)
  ⟨this.tree,this.front,this.capture,this.transitions,this.animation,this.corrections,this.layers⟩

/-! ## No picture depends on a private text (review/PLAN.md §4b) -/

/-- Two windows that agree in all that a picture is made from. `g` hides the private texts of their views. The
models may differ. -/
structure State.Drawn (g : String → String) (s t : State σ μ lim) : Prop where
  cfg : s.cfg = t.cfg
  animation : s.animation = t.animation
  transitions : s.transitions = t.transitions
  front : s.front = t.front
  tree : s.tree.map (Retained.cover g) = t.tree.map (Retained.cover g)
  route : ScrollMotion.Agree g s.host.route t.host.route

private theorem needsCapture_cover (g : String → String) (r : Retained μ) :
    needsCapture (r.cover g) = needsCapture r := by
  induction r using Nested.induct with | step r ih =>
  have walk (r : Retained μ) : needsCapture r = (r.props.transition.isSome || r.children.toList.any needsCapture) := by
    have plain : r.children.toList = r.children.attach.toList.map Subtype.val := by simp
    rw [needsCapture,plain,List.any_map,← Array.any_toList]
    rfl
  rw [walk,walk r,Retained.cover_props,Retained.cover_children,Array.toList_map,List.any_map]
  refine congrArg (_ || ·) ?_
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  exact ⟨fun ⟨c,m,h⟩ => ⟨c,m,by rw [← ih c m]; exact h⟩,
    fun ⟨c,m,h⟩ => ⟨c,m,by rw [Function.comp_apply,ih c m]; exact h⟩⟩

private theorem needsCapture_same {g : String → String} {r s : Retained μ} (h : r.cover g = s.cover g) :
    needsCapture r = needsCapture s := by rw [← needsCapture_cover g,h,needsCapture_cover]

/-- Two prepared pictures that look the same. -/
structure Prepared.Alike (g : String → String) (a b : Prepared σ μ ε lim) : Prop where
  base : a.base.Alike g b.base
  snapshot : a.snapshot = b.snapshot
  layers : a.layers = b.layers
  composition : a.composition = b.composition
  scroll : a.scroll = b.scroll
  controls : a.controls = b.controls

private theorem update_same {g : String → String} {a a' b b' : Transitions.Source μ lim}
    (old : a.cover g = a'.cover g) (current : b.cover g = b'.cover g) (prior : Transitions.State) (time : Nat)
    (explicit : Option Animation) :
    Transitions.update a b prior time explicit = Transitions.update a' b' prior time explicit := by
  rw [← Transitions.update_cover g,old,current,Transitions.update_cover]

private theorem State.Drawn.stageTransitions_same {g : String → String} {s t : State σ μ lim} (h : s.Drawn g t)
    {x y : Transitions.Source μ lim} (src : x.cover g = y.cover g) : s.stageTransitions x = t.stageTransitions y := by
  have need : needsCapture x.root.source = needsCapture y.root.source := by
    have := congrArg (fun a => a.root.source) src
    simp only [Transitions.Source.cover,LaidOut.cover_source] at this
    exact needsCapture_same this
  have enter (prior : Transactions.Snapshot) (time : Nat) (explicit : Option Animation) :
      Transitions.insertions prior x t.transitions time explicit false =
        Transitions.insertions prior y t.transitions time explicit false := by
    rw [← Transitions.insertions_cover g,src,Transitions.insertions_cover]
  unfold State.stageTransitions State.selectTransitions
  rw [h.animation,h.transitions,h.front,need]
  simp only [enter]
  have root := h.route.root
  cases a : s.host.route.root <;> cases b : t.host.route.root <;> simp only [a,b,Option.map_some,Option.map_none,
    reduceCtorEq,Option.some.injEq] at root
  · rfl
  · rename_i r q
    have leave (prior : Transactions.Snapshot) (c : TransitionSource) (time : Nat) (explicit : Option Animation) :
        Transitions.update ⟨prior,r,c.painted,c.scale,c.clip,c.insertion⟩ x t.transitions time explicit =
          Transitions.update ⟨prior,q,c.painted,c.scale,c.clip,c.insertion⟩ y t.transitions time explicit :=
      update_same (by simp only [Transitions.Source.cover,root]) src _ _ _
    simp only [leave]

private theorem State.Drawn.repairScroll_same {g : String → String} {s t : State σ μ lim} (h : s.Drawn g t)
    {a b : Lifecycle.Session μ} (same : a.Same b) {x y : LaidOut μ lim} (root : x.cover g = y.cover g) :
    s.repairScroll a x = t.repairScroll b y := by
  have repaired := ScrollMotion.State.repair_same (g := g)
    (a := {s.host.route with session := a,root := some x,shapeless := false,shapeless_ok := by simp})
    (b := {t.host.route with session := b,root := some y,shapeless := false,shapeless_ok := by simp})
    ⟨same,congrArg some root,h.route.scrollTo,h.route.barDrag⟩ t.animation.scroll t.animation.clock.animation
    t.animation.forceReduce
  have moved (owner : Lifecycle.Owner) (z : Len) :
      (Focus.nodes x).any (fun t => t.id == owner.id && t.source.state != .int z.units) =
        (Focus.nodes y).any (fun t => t.id == owner.id && t.source.state != .int z.units) := by
    have one (v : LaidOut μ lim) : (Focus.nodes v).any (fun t => t.id == owner.id && t.source.state != .int z.units) =
        (Focus.nodes (v.cover g)).any (fun t => t.id == owner.id && t.source.state != .int z.units) := by
      simp only [Focus.nodes,A11y.nodes_cover,List.any_map,Function.comp_def,LaidOut.cover_id,LaidOut.cover_source,
        Retained.cover_state]
    rw [one,one y,root]
  unfold State.repairScroll
  simp only [h.animation,repaired,moved]

private theorem State.Drawn.prospective_same {g : String → String} {s t : State σ μ lim} (h : s.Drawn g t)
    {x y : Retained μ} (tree : x.cover g = y.cover g) : (prospective s x).Same (prospective t y) := by
  refine h.route.session.advance ?_
  have a := (Lifecycle.roster_cover g (some x)).1
  have b := (Lifecycle.roster_cover g (some y)).1
  rw [Option.map_some] at a b
  rw [← a,← b,tree]

/-- Everything that moves, enters or leaves does the same in both windows. -/
theorem State.Drawn.prepare_alike {g : String → String} {s t : State σ μ lim} (h : s.Drawn g t)
    {x y : Snapshot.Frame σ μ ε lim} (frame : x.Alike g y) :
    Both (Prepared.Alike g) (s.prepare x) (t.prepare y) := by
  have session := h.prospective_same frame.tree
  unfold State.prepare
  dsimp only
  rw [h.animation,h.cfg]
  refine (WindowAnimation.State.publish_alike session frame t.animation t.cfg.context).bind fun a b base => ?_
  refine (Both.same (WindowAnimation.Controls.publish_alike session frame.root base.frame.root base.frame.painted
    ..)).bind fun c d controls => ?_
  subst controls
  have need : needsCapture a.frame.tree = needsCapture b.frame.tree := needsCapture_same base.frame.tree
  have taken : s.sampled (prospective s x.tree) a = t.sampled (prospective t y.tree) b := by
    have snap : Transactions.snapshot (prospective s x.tree) a.frame.layout.root t.cfg.context.controls =
        Transactions.snapshot (prospective t y.tree) b.frame.layout.root t.cfg.context.controls := by
      rw [← Transactions.snapshot_cover g ⟨rfl,rfl,rfl⟩,base.frame.root,Transactions.snapshot_cover g session]
    unfold State.sampled
    rw [base.state,need,h.transitions,h.cfg,snap]
  refine (Both.same taken).bind fun e f snapshot => ?_
  subst snapshot
  let src := fun root : LaidOut μ lim => (⟨e,root,c.painted,t.cfg.context.scale,t.cfg.context.clip,fun _ => none⟩ :
    Transitions.Source μ lim)
  have src' : (src a.frame.layout.root).cover g = (src b.frame.layout.root).cover g := by
    simp only [src,Transitions.Source.cover,base.frame.root]
  refine (Both.same (h.stageTransitions_same src')).bind fun l m layers => ?_
  subst layers
  have paint (r : IRect) : l.compose (src a.frame.layout.root) t.animation.clock.animation r t.animation.forceReduce =
      l.compose (src b.frame.layout.root) t.animation.clock.animation r t.animation.forceReduce := by
    rw [← Transitions.State.compose_cover g,src',Transitions.State.compose_cover]
  have view : s.viewport = t.viewport := by unfold State.viewport; rw [h.cfg]
  rw [view]
  refine (Both.same (paint _)).bind fun p q painted => ?_
  subst painted
  refine .ok ⟨base,rfl,rfl,rfl,?_,rfl⟩
  dsimp only
  split
  · rfl
  · refine h.repairScroll_same session ?_
    rw [← Transitions.State.live_cover]
    exact (congrArg (fun z => l.live z _ _) src').trans (Transitions.State.live_cover ..)

/-- The frames that go to the screen look the same. -/
theorem Prepared.Alike.frame {g : String → String} {s t : State σ μ lim} (h : s.Drawn g t)
    {a b : Prepared σ μ ε lim} (same : a.Alike g b) : (a.frame s).Alike g (b.frame t) := by
  have f := same.base.frame
  refine ⟨f.title,f.tree,f.warnings,?_,f.pass,f.constraints,congrArg Composition.tree same.composition⟩
  have src : (a.source s.cfg.context).cover g = (b.source t.cfg.context).cover g := by
    simp only [Prepared.source,Transitions.Source.cover,same.snapshot,f.root,same.controls,h.cfg]
  have live := Transitions.State.live_cover g b.layers (a.source s.cfg.context) t.animation.clock.animation
    t.animation.forceReduce
  rw [src,Transitions.State.live_cover] at live
  simp only [Prepared.frame,same.layers,h.animation,same.composition,LaidOut.cover_drawn,live]

theorem Prepared.Alike.capture {g : String → String} {s t : State σ μ lim} (h : s.Drawn g t)
    {a b : Prepared σ μ ε lim} (same : a.Alike g b) : a.capture s = b.capture t := by
  simp only [Prepared.capture,needsCapture_same same.base.frame.tree,same.layers,same.snapshot,same.controls,
    h.animation,h.cfg]

/-- Two pictures, with what is kept for the next one, that look the same. -/
structure Rendered.Alike (g : String → String) (a b : Rendered σ μ ε lim) : Prop where
  snapshot : a.snapshot.Alike g b.snapshot
  front : a.front = b.front
  delta : a.delta = b.delta
  ops : a.ops = b.ops
  layerCache : a.layerCache = b.layerCache
  animation : a.animation = b.animation
  transitions : a.transitions = b.transitions
  capture : a.capture = b.capture
  scrollFix : a.scrollFix = b.scrollFix
  errors : a.errors = b.errors

/-- **A picture does not depend on a private text.** Two windows that agree but for the private texts of their
views, and two views that agree so, give the same pixels to upload, the same title and the same things kept for
the next picture, or the same error. -/
theorem render_alike {g : String → String} {s t : State σ μ lim} (h : s.Drawn g t) (p q : Program σ μ ε ρ)
    (title : (p.scene s.model).title = (q.scene t.model).title)
    (views : (p.scene s.model).content.nodes.map (Node.cover g) =
      (q.scene t.model).content.nodes.map (Node.cover g)) :
    Both (Rendered.Alike g) (render .ordinary p s) (render .ordinary q t) := by
  unfold render
  rw [h.cfg]
  refine (Snapshot.buildWith_alike g t.cfg.context p q s.tree t.tree ⟨s.model,[]⟩ ⟨t.model,[]⟩ title views
    h.tree).bind fun x y frame => ?_
  refine (h.prepare_alike frame).bind fun a b same => ?_
  have shown := same.frame h
  rw [h.front]
  refine (Presentation.layerPresent_alike shown ..).bind fun x y out => ?_
  exact .ok ⟨out.snapshot,out.front,out.delta,out.ops,out.cache,by
    simp only [Prepared.animation,same.base.state,same.scroll,same.controls,same.layers,h.animation],same.layers,
    same.capture h,by rw [same.scroll],by rw [same.base.errors,same.controls,same.scroll]⟩

/-- Preparing a frame, with every animation and transition, keeps the views. -/
theorem State.prepare_each {s : State σ μ lim} {f : Snapshot.Frame σ μ ε lim} {a : Prepared σ μ ε lim}
    {R : Nature μ → Prop} (h : s.prepare f = .ok a) (from_ : f.layout.root.Each R) : (a.frame s).layout.root.Each R := by
  obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ (s.prepare_ok f a h).1
  obtain ⟨_,_,_,_,rest⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
  have base : a.base.frame.layout.root.Each R := by
    split at rest
    · rw [rest]; exact from_
    · rw [rest.1]; exact LaidOut.present_each from_ _ _
  exact (a.layers.live_each (src := a.source s.cfg.context) base _ _).drawn _

/-- The clip of the title strip changes no view. -/
theorem guardRoot_each {R : Nature μ → Prop} (chrome : WindowChrome) (bars : List DisplayList) {root : LaidOut μ lim}
    (h : root.Each R) : (guardRoot chrome root bars).Each R :=
  .node (P := fun u : LaidOut μ lim => u.source.Each R) h.own fun _ mem => h.kid mem

/-- Two windows that would show the same next. Besides `State.Drawn` they agree on whether a picture is made at
all. -/
structure State.Ready (g : String → String) (s t : State σ μ lim) : Prop extends State.Drawn g s t where
  title : s.title = t.title
  scrollFix : s.scrollFix = t.scrollFix
  queue : s.host.queue.items.isEmpty = t.host.queue.items.isEmpty
  closed : s.closed = t.closed
  closing : s.closing = t.closing
  dirty : s.dirty = t.dirty
  renewal : s.renewal = t.renewal

/-- What two publications show and keep for the next picture. The rectangles with their pixels, the title and
whether there is a picture are equal. The views may differ in the private texts that `g` hides. -/
structure Publication.Alike (g : String → String) (a b : Publication σ μ lim) : Prop where
  published : a.published = b.published
  ops : a.ops = b.ops
  title : a.state.title = b.state.title
  front : a.state.front = b.state.front
  tree : a.state.tree.map (Retained.cover g) = b.state.tree.map (Retained.cover g)
  animation : a.state.animation = b.state.animation
  transitions : a.state.transitions = b.state.transitions
  scrollFix : a.state.scrollFix = b.state.scrollFix

private theorem focus_shown (s : State σ μ lim) : let n := (applyFocus s).1
    n.title = s.title ∧ n.front = s.front ∧ n.tree = s.tree ∧ n.animation = s.animation ∧
      n.transitions = s.transitions ∧ n.scrollFix = s.scrollFix := by
  unfold applyFocus
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem installFrame_alike {g : String → String} (p q : Program σ μ ε ρ) (s t : State σ μ lim)
    {x y : Rendered σ μ ε lim} (same : x.Alike g y) (left : x.front.surface.Bounded lim)
    (right : y.front.surface.Bounded lim) : (installFrame p s x left).Alike g (installFrame q t y right) := by
  obtain ⟨⟨_,front,_,_⟩,_,_,_,_,_,_⟩ := x
  obtain ⟨⟨_,front',_,_⟩,_,_,_,_,_,_⟩ := y
  obtain ⟨snapshot,rfl,_,ops,rfl,rfl,rfl,rfl,rfl,_⟩ := same
  unfold installFrame
  dsimp only
  constructor
  · rfl
  · exact ops
  all_goals simp only [focus_shown]
  · exact snapshot.title
  · exact congrArg some snapshot.tree

private theorem failedFrame_alike {g : String → String} {s t : State σ μ lim} (h : s.Ready g t) (e : Error) :
    (failedFrame s e).Alike g (failedFrame t e) := by
  refine ⟨rfl,rfl,h.title,h.front,h.tree,?_,rfl,rfl⟩
  dsimp only [failedFrame,State.keepView,State.rollbackScale]
  rw [h.animation]

private theorem withdrawFrame_alike {g : String → String} {s t : State σ μ lim} (h : s.Ready g t) (e : Error) :
    (withdrawFrame s e).Alike g (withdrawFrame t e) := by
  refine ⟨rfl,rfl,h.title,?_,rfl,?_,rfl,rfl⟩
  · simp only [withdrawFrame,h.front]
  · simp only [withdrawFrame,h.animation]

/-- The picture of a window in full screen: the body under the trusted bars. -/
private def underBars (chrome : WindowChrome) (scale : Scale) (view : IRect) (bars : PaintedTree)
    (x : Snapshot.Frame σ μ ε lim) : Snapshot.Frame σ μ ε lim :=
  let painted := guardPaint chrome scale view x.painted bars
  {x with
    layout.root := guardRoot chrome x.layout.root [bars.displayList]
    painted, displayList := painted.displayList, displayList_eq := rfl}

private theorem bars_alike {g : String → String} {x y : Snapshot.Frame σ μ ε lim} (live : x.Alike g y)
    (chrome : WindowChrome) (scale : Scale) (view : IRect) (bars : PaintedTree) :
    (underBars chrome scale view bars x).Alike g (underBars chrome scale view bars y) := by
  refine ⟨live.title,live.tree,live.warnings,?_,live.pass,live.constraints,?_⟩
  · have root := live.root
    have clip : x.layout.root.clip = y.layout.root.clip := by
      rw [← LaidOut.cover_clip g x.layout.root,root,LaidOut.cover_clip]
    rw [LaidOut.cover_eq,LaidOut.cover_eq _ y.layout.root] at root
    simp only [underBars,guardRoot,LaidOut.cover_eq,clip]
    injections
    simp only [*]
  · simp only [underBars,live.painted]

/-- **Two windows draw two pictures that look the same.** Every view of the new trees has the nature `R` or `S`. -/
structure Drew (g : String → String) (R S : Nature μ → Prop) (p q : Program σ μ ε ρ) (s t : State σ μ lim)
    (x y : Publication σ μ lim) (f f' : Rendered σ μ ε lim) : Prop where
  left : ∃ b, x = installFrame p s f b
  right : ∃ b, y = installFrame q t f' b
  same : f.Alike g f'
  views : f.snapshot.layout.root.Each R
  views' : f'.snapshot.layout.root.Each S

private theorem fullScreen_drew {g : String → String} {R S : Nature μ → Prop} (blank : R {kind := .group})
    (blank' : S {kind := .group}) {s t : State Unit μ lim} (h : s.Ready g t)
    (p q : Program Unit μ Empty Unit) (title : (p.scene ()).title = (q.scene ()).title)
    (views : (p.scene ()).content.nodes.map (Node.cover g) = (q.scene ()).content.nodes.map (Node.cover g))
    (one : ∀ n ∈ (p.scene ()).content.nodes, n.Each R) (two : ∀ n ∈ (q.scene ()).content.nodes, n.Each S) :
    Both (fun x y => ∃ f f', Drew g R S p q s t x y f f') (fullScreen .ordinary p s) (fullScreen .ordinary q t) := by
  have body (c : Config μ lim) : State.Drawn g {s with cfg := c} {t with cfg := c} :=
    ⟨rfl,h.animation,h.transitions,h.front,h.tree,h.route⟩
  cases s with | mk cfg _ _ _ _ animation _ transitions tree front =>
  cases t with | mk cfg' _ _ _ _ animation' _ transitions' tree' front' =>
  obtain rfl : cfg = cfg' := h.cfg
  obtain rfl : animation = animation' := h.animation
  obtain rfl : transitions = transitions' := h.transitions
  obtain rfl : front = front' := h.front
  unfold fullScreen
  refine ((Snapshot.buildWith_alike g _ p q tree tree' ⟨(),[]⟩ ⟨(),[]⟩ title views h.tree).known
    (fun f ok => (Snapshot.buildWith_each blank _ p _ _ f one ok).2)
    (fun f ok => (Snapshot.buildWith_each blank' _ q _ _ f two ok).2)).bind fun x y ⟨frame,natures,natures'⟩ => ?_
  refine (((body _).prepare_alike frame).known (fun a ok => State.prepare_each ok natures)
    (fun b ok => State.prepare_each ok natures')).bind fun a b ⟨same,natures,natures'⟩ => ?_
  have live (c : Config μ lim) := same.frame (body c)
  dsimp only at live
  dsimp only
  refine (Both.same rfl).bind fun _ _ e => ?_
  subst e
  refine (Both.same (by rw [(live _).painted]; rfl)).bind fun _ _ _ => ?_
  let ctx := cfg.context
  let chrome : WindowChrome := {
    size := ⟨ctx.constraints.minW,ctx.constraints.minH⟩, identity := cfg.applicationName}
  have shown := bars_alike (live {cfg with
    context.constraints := .tight ⟨chrome.body.width,chrome.body.height⟩
    context.origin := ⟨0,chrome.body.y0⟩
    context.clip := some (bodyClip chrome ctx.clip)}) chrome ctx.scale ⟨0,0,cfg.target.w,cfg.target.h⟩ ‹PaintedTree›
  have out := Presentation.present_alike shown cfg.target (front.map Cache.toFront)
  split <;> split <;> rename_i a _ b <;> erw [a,b] at out
  · cases out; exact .error _
  · cases out
  · cases out
  · cases out
    rename_i out
    refine .ok ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,?_,?_,?_⟩
    rotate_left
    · rw [(Presentation.present_ok _ _ _ _ a).1]; exact guardRoot_each _ _ natures
    · rw [(Presentation.present_ok _ _ _ _ b).1]; exact guardRoot_each _ _ natures'
    exact ⟨out.snapshot,out.front,out.delta,out.ops,rfl,by
      simp only [Prepared.animation,same.base.state,same.scroll,same.controls,same.layers],same.layers,
      same.capture (body _),by rw [same.scroll],by rw [same.base.errors,same.controls,same.scroll]⟩

/-- Whether a view has outlived a secret follows from the identities of the secret fields, which are no secret. -/
private theorem outlived_alike {g : String → String} {s t : State σ μ lim} (h : s.Ready g t) (p q : Program σ μ ε ρ)
    (views : (p.scene s.model).content.nodes.map (Node.cover g) = (q.scene t.model).content.nodes.map (Node.cover g)) :
    s.outlived .ordinary p = t.outlived .ordinary q := by
  have trees := Snapshot.keyed_alike (lim := lim) g s.tree t.tree (p.scene s.model).content (q.scene t.model).content views h.tree
  have before := h.tree
  have keyed : (Mode.ordinary : Mode μ).prepare = Snapshot.keyed := rfl
  unfold State.outlived
  rw [h.renewal,keyed]
  congr 1
  revert trees before
  generalize Snapshot.keyed lim s.tree (p.scene s.model).content = x
  generalize Snapshot.keyed lim t.tree (q.scene t.model).content = y
  intro trees before
  cases a : s.tree <;> cases b : t.tree <;> rw [a,b] at before <;> try cases before
  · cases trees with
    | error => rfl
    | ok new => exact Retained.loses_alike (Option.some.inj before) new

/-- **What two windows with alike views publish**: two new pictures that look the same, or the same error, or nothing
yet, or both end, or only the focus moves. -/
inductive Ended2 (g : String → String) (R S : Nature μ → Prop) (s t : State Unit μ lim) (p q : Program Unit μ Empty Unit) :
    Publication Unit μ lim → Publication Unit μ lim → Prop where
  | drew {x y : Publication Unit μ lim} {f f' : Rendered Unit μ Empty lim} (h : Drew g R S p q s t x y f f') :
      Ended2 g R S s t p q x y
  | failed (e : Error) : Ended2 g R S s t p q (failedFrame s e) (failedFrame t e)
  | withdrawn (e : Error) : Ended2 g R S s t p q (withdrawFrame s e) (withdrawFrame t e)
  | waits : Ended2 g R S s t p q {state := s} {state := t}
  | ends : Ended2 g R S s t p q (shutdown s) (shutdown t)
  | focus (clean : s.dirty = false) : Ended2 g R S s t p q
      {state := (applyFocus s).1,errors := (applyFocus s).2} {state := (applyFocus t).1,errors := (applyFocus t).2}

private theorem fallback_ended {g : String → String} {R S : Nature μ → Prop} {s t : State Unit μ lim} (h : s.Ready g t)
    (p q p' q' : Program Unit μ Empty Unit)
    (views : (p.scene ()).content.nodes.map (Node.cover g) = (q.scene ()).content.nodes.map (Node.cover g)) (e : Error) :
    Ended2 g R S s t p' q' (fallback .ordinary p s e) (fallback .ordinary q t e) := by
  unfold fallback
  rw [outlived_alike h p q views]
  split
  · exact .withdrawn e
  · exact .failed e

/-- **Two windows publish in the same way**, in the ordinary place and in full screen. -/
theorem publishWindow_ended {g : String → String} {R S : Nature μ → Prop} (blank : R {kind := .group})
    (blank' : S {kind := .group}) {s t : State Unit μ lim} (h : s.Ready g t) {v w : WindowSpec μ}
    (title : v.title = w.title) (options : v.options = w.options)
    (views : v.content.nodes.map (Node.cover g) = w.content.nodes.map (Node.cover g))
    (one : ∀ n ∈ v.content.nodes, n.Each R) (two : ∀ n ∈ w.content.nodes, n.Each S) (subs subs' : List (Sub μ)) :
    Ended2 g R S s t (windowProgram v subs) (windowProgram w subs')
      (publishWindow .ordinary s v subs) (publishWindow .ordinary t w subs') := by
  unfold publishWindow
  dsimp only
  rw [options,h.queue,h.closed,h.closing,h.dirty,h.cfg]
  split
  · have full := fullScreen_drew blank blank' h (windowProgram v subs) (windowProgram w subs') title views one two
    revert full
    unfold windowProgram
    generalize fullScreen _ _ s = x
    generalize fullScreen _ _ t = y
    intro full
    cases full with
    | ok same => obtain ⟨_,_,same⟩ := same; exact .drew same
    | error e => exact fallback_ended h _ _ _ _ views e
  · unfold publish
    dsimp only
    rw [h.queue,h.closed,h.closing,h.dirty,h.cfg]
    split
    · exact .waits
    split
    · exact .ends
    split
    · have drawn := render_alike (ε := Empty) (ρ := Unit) h.toDrawn (windowProgram v subs) (windowProgram w subs')
        title views
      have each {R : Nature μ → Prop} (blank : R {kind := .group}) (p : Program Unit μ Empty Unit) (s : State Unit μ lim)
          (nodes : ∀ n ∈ (p.scene s.model).content.nodes, n.Each R) (f : Rendered Unit μ Empty lim)
          (ok : render .ordinary p s = .ok f) : f.snapshot.layout.root.Each R := by
        obtain ⟨target,a,built,made,shown,_⟩ := render_ok .ordinary p s f ok
        rw [(Presentation.present_ok _ _ _ _ shown).1]
        exact State.prepare_each made (Snapshot.buildWith_each blank _ p _ _ target nodes built).2
      unfold windowProgram at drawn
      split <;> split <;> rename_i a _ b <;> rw [a,b] at drawn <;> cases drawn
      · exact fallback_ended h _ _ _ _ views _
      · rename_i same
        exact .drew ⟨⟨_,rfl⟩,⟨_,rfl⟩,same,each blank _ s one _ a,each blank' _ t two _ b⟩
    · rename_i still
      exact .focus (h.dirty.trans (by simpa using still : t.dirty = false ∧ t.cfg.target.force = false).1)

/-- **A window shows the same whatever the private texts are**: in its ordinary place and in full screen, with
other subscriptions and with an error on the way. -/
theorem publishWindow_alike {g : String → String} {s t : State Unit μ lim} (h : s.Ready g t) {v w : WindowSpec μ}
    (title : v.title = w.title) (options : v.options = w.options)
    (views : v.content.nodes.map (Node.cover g) = w.content.nodes.map (Node.cover g)) (subs subs' : List (Sub μ)) :
    (publishWindow .ordinary s v subs).Alike g (publishWindow .ordinary t w subs') := by
  have any (n : Node μ) : n.Each fun _ => True := by
    induction n using Nested.induct with | step n ih => exact .node trivial ih
  have ended := publishWindow_ended (R := fun _ => True) (S := fun _ => True) trivial trivial h title options views
    (fun n _ => any n) (fun n _ => any n) subs subs'
  revert ended
  generalize publishWindow .ordinary s v subs = x
  generalize publishWindow .ordinary t w subs' = y
  intro ended
  cases ended with
  | drew drew =>
    obtain ⟨⟨_,rfl⟩,⟨_,rfl⟩,same,_,_⟩ := drew
    exact installFrame_alike _ _ _ _ same _ _
  | failed e => exact failedFrame_alike h e
  | withdrawn e => exact withdrawFrame_alike h e
  | waits => exact ⟨rfl,rfl,h.title,h.front,h.tree,h.animation,h.transitions,h.scrollFix⟩
  | ends => exact ⟨rfl,rfl,h.title,rfl,rfl,rfl,rfl,rfl⟩
  | focus => constructor <;> simp only [focus_shown,h.title,h.front,h.tree,h.animation,h.transitions,h.scrollFix]

/-! ## Where the messages of a window come from (review/PLAN.md §4b.inv)

One run of one window. `P` holds for every handler of the views that the window keeps, and `Q` for every
message that waits or that its subscriptions and its policies can give. The view and the subscriptions of the
program are asked only where a new view is made. -/

/-- What a window keeps: views with `P`, and messages with `Q`. -/
def State.Every (P : Handlers μ → Prop) (Q : μ → Prop) (s : State σ μ lim) : Prop :=
  s.host.Every P Q ∧ (∀ r, s.tree = some r → r.Every P) ∧ (∀ x ∈ s.subscriptions, x.Gives Q) ∧
    s.cfg.host.routing.Gives Q

/-- What a publication keeps and what it gives back for the next turn. -/
def Publication.Says (P : Handlers μ → Prop) (Q : μ → Prop) (o : Publication σ μ lim) : Prop :=
  o.state.Every P Q ∧ ∀ x ∈ o.retry, Q x.message

section
variable {P : Handlers μ → Prop} {Q : μ → Prop}

private theorem sizeNews_gives {subs : List (Sub μ)} (heard : ∀ x ∈ subs, x.Gives Q) (old new : Constraints) :
    ∀ m ∈ sizeNews subs old new, Q m := by
  unfold sizeNews
  repeat' split
  all_goals first
    | exact Route.subscribed_gives heard _ _
    | simp

private theorem State.Every.dispatch {s : State σ μ lim} (h : s.Every P Q) : s.dispatchHost.Every P Q :=
  ⟨⟨h.1.1.1.arm _,h.1.1.2⟩,h.1.2⟩

/-- What an input leaves for the update. `effects` is about the answers to the effects of the program. -/
theorem receiveInput_says [Unicode.LineEndsAlone] {p : Program σ μ ε ρ} {s : State σ μ lim} (gives : ∀ h, P h → h.Gives Q)
    (effects : ∀ id r m, p.onEffect id r = some m → Q m) (h : s.Every P Q) {e : HostInput μ ρ}
    (inputs : e.Gives Q) : (receiveInput p s e).Says P Q := by
  have heed : (s.heed e).Gives Q := ?_
  · exact Host.input_says (p := {p with subscriptions := fun _ => s.subscriptions}) (model := s.model)
      (cfg := s.cfg.host) (s := s.dispatchHost) (i := s.heed e) h.2.2.2 h.2.2.1 gives effects h.dispatch heed
  unfold State.heed
  split
  · split
    · trivial
    · rename_i next _
      have news := sizeNews_gives h.2.2.1 s.cfg.context.constraints next.constraints
      revert news
      generalize sizeNews _ _ _ = xs
      intro news
      split
      · trivial
      · intro x mem
        obtain ⟨m,here,rfl⟩ := List.mem_map.mp mem
        exact news m here
  · exact inputs

/-- One portion of messages with its commands. The messages that the program takes satisfy `Q`. -/
theorem update_every (p : Program σ μ ε ρ) {s : State σ μ lim} (h : s.Every P Q) {incoming : Host.Output μ lim}
    (inputs : incoming.state.Every P Q) {commands : List (Cmd μ ε)} (given : ∀ c ∈ commands, c.Gives Q)
    (own : ∀ c ∈ (Snapshot.fold p s.model (Host.drain incoming.state).messages).commands, c.Gives Q)
    (input : HostInput μ ρ) (drive : Scheduler.Drive) :
    (update .ordinary p s incoming commands input drive).state.Every P Q ∧
      ∀ m ∈ (update .ordinary p s incoming commands input drive).processed, Q m := by
  have kept (events : List Event) (t : State Unit μ lim) :
      (events.foldl window t).subscriptions = t.subscriptions ∧ (events.foldl window t).cfg.host = t.cfg.host := by
    induction events generalizing t with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      rw [List.foldl_cons,(ih _).1,(ih _).2]
      unfold window
      split <;> exact ⟨rfl,rfl⟩
  have part := Host.drain_says inputs
  have heard := kept incoming.events (detach s).2
  have writes : ∀ c ∈ (incoming.writes : List (Cmd μ ε)), c.Gives Q := by
    intro c mem
    obtain ⟨clip,_,eq⟩ := List.mem_filterMap.mp mem
    split at eq <;> cases eq
    trivial
  refine ⟨⟨⟨part.1.1,part.1.2.1,?_⟩,fun r eq => ?_,?_,?_⟩,part.2⟩
  · refine Commands.run_gives _ _ part.1.2.2 fun c mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact given c mem
    rcases List.mem_append.mp mem with mem | mem
    · exact writes c mem
    · exact own c mem
  · simp only [update,detach,Mode.edit] at eq
    obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ScrollMotion.Output.applyTo_every _ _ (h.2.1 t found)
  · intro x mem
    exact h.2.2.1 x (heard.1 ▸ mem)
  · exact heard.2.symm ▸ h.2.2.2

/-- The same for the handlers alone. -/
theorem State.prepare_every {s : State σ μ lim} {f : Snapshot.Frame σ μ ε lim} {a : Prepared σ μ ε lim}
    (h : s.prepare f = .ok a) (from_ : f.layout.root.Every P) : (a.frame s).layout.root.Every P :=
  prepare_each (R := fun f => P f.handlers) h from_

/-- The same for the handlers alone. -/
theorem guardRoot_every (chrome : WindowChrome) (bars : List DisplayList) {root : LaidOut μ lim} (h : root.Every P) :
    (guardRoot chrome root bars).Every P := guardRoot_each (R := fun f => P f.handlers) chrome bars h

private theorem focus_every [Unicode.LineEndsAlone] {s : State σ μ lim} (h : s.Every P Q) : (applyFocus s).1.Every P Q := by
  unfold applyFocus
  split
  · exact h
  · exact ⟨⟨⟨(Route.requestFocus_says (Q := Q) h.1.1.1 _).1,Route.requestFocus_seated _ _ _⟩,h.1.2⟩,h.2⟩

private theorem install_says [Unicode.LineEndsAlone] {p : Program σ μ ε ρ} {s : State σ μ lim} (gives : ∀ h, P h → h.Gives Q)
    (h : s.Every P Q) (heard : ∀ x ∈ p.subscriptions s.model, x.Gives Q) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) (tree : f.snapshot.tree.Every P)
    (root : f.snapshot.layout.root.Every P) : (installFrame p s f bounded).Says P Q := by
  have subs := Sub.resolve_gives heard (· == .main)
  have told := Host.enqueue_says (P := P) (Q := Q) h.dispatch
    (xs := s.scaleNews (Sub.resolve (· == .main) (p.subscriptions s.model))) (by
      unfold State.scaleNews
      split
      · simp
      · exact (Route.news_gives subs).2.2.1 _)
  have moved := Host.rescale_says h.2.2.2 h.2.2.1 gives told.1
    (s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor)
  have shown := Host.present_says (fresh := s.renewal == .due) h.2.2.2 subs gives moved.1 root
  unfold installFrame
  dsimp only
  refine ⟨?_,fun x mem => ?_⟩
  · exact focus_every (s := {s with
      beforeScale := none, host := _, stagedDrag := none, animation := f.animation, scrollFix := f.scrollFix
      transitions := f.transitions, front := some _, tree := some f.snapshot.tree, subscriptions := _
      reported := _, title := f.snapshot.title, dirty := false, renewal := s.renewal.shown, cfg.target.force := false})
      ⟨shown.1,fun r eq => by cases eq; exact tree,subs,h.2.2.2⟩
  · rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact told.2 x mem
      · exact moved.2 x mem
    · exact shown.2 x mem

/-- The end of a window. What is left are the messages of the views that go. -/
theorem shutdown_says [Unicode.LineEndsAlone] {s : State σ μ lim} (gives : ∀ h, P h → h.Gives Q) (h : s.Every P Q) :
    (shutdown s).Says P Q :=
  have out := Host.close_says h.2.2.2 gives h.1
  ⟨⟨out.1,fun _ no => (nomatch no),fun _ no => (nomatch no),h.2.2.2⟩,out.2⟩

private theorem restored_gives {s : State σ μ lim} (h : s.Every P Q) : ∀ m ∈ s.restoredNews, Q m := by
  unfold State.restoredNews
  repeat' split
  all_goals first
    | exact sizeNews_gives h.2.2.1 _ _
    | simp

/-- A kept view. -/
theorem keepView_says {s : State σ μ lim} (h : s.Every P Q) : s.keepView.Says P Q :=
  have told := Host.enqueue_says h.1 (xs := s.restoredNews) (restored_gives h)
  ⟨⟨told.1,h.2⟩,told.2⟩

/-- A view that is taken away. -/
theorem withdrawFrame_says [Unicode.LineEndsAlone] (gives : ∀ h, P h → h.Gives Q) {s : State σ μ lim} (h : s.Every P Q) (e : Error) :
    (withdrawFrame s e).Says P Q :=
  have out := Host.withdraw_says h.2.2.2 gives h.1 (restored_gives h)
  ⟨⟨out.1,fun _ no => (nomatch no),h.2.2⟩,out.2⟩

private theorem failed_says [Unicode.LineEndsAlone] (mode : Mode μ) (p : Program σ μ ε ρ) (gives : ∀ h, P h → h.Gives Q)
    {s : State σ μ lim} (h : s.Every P Q) (e : Error) : (fallback mode p s e).Says P Q := by
  unfold fallback
  split
  · exact withdrawFrame_says gives h e
  · have kept := keepView_says h
    exact ⟨⟨⟨kept.1.1.1,kept.1.1.2⟩,h.2⟩,kept.2⟩

/-- A publication. `scene` and `heard` are about the view and the subscriptions of the program for its model
now. -/
theorem publish_says [Unicode.LineEndsAlone] {p : Program σ μ ε ρ} {incoming : Host.Output μ lim} {w : Work σ μ ε lim} (silent : P {})
    (gives : ∀ h, P h → h.Gives Q) (h : w.state.Every P Q) (left : ∀ x ∈ incoming.retry, Q x.message)
    (scene : ∀ n ∈ (p.scene w.state.model).content.nodes, n.Every P)
    (heard : ∀ x ∈ p.subscriptions w.state.model, x.Gives Q) : (publish .ordinary p incoming w).Says P Q := by
  unfold publish
  dsimp only
  split
  · exact ⟨h,left⟩
  split
  · exact shutdown_says gives h
  split
  · split
    · exact failed_says _ _ gives h _
    · rename_i f ok
      obtain ⟨target,a,built,made,shown,_⟩ := render_ok .ordinary p w.state f ok
      have views := Snapshot.buildWith_every silent _ p _ _ target scene built
      have same := (Presentation.present_ok _ _ _ _ shown).1
      refine install_says gives h heard f _ ?_ ?_
      · rw [same,(State.prepare_fits made).1]; exact views.1
      · rw [same]; exact State.prepare_every made views.2
  · exact ⟨focus_every h,by simp⟩

/-- The same for a slot of a set of windows, also in full screen. -/
theorem publishWindow_says [Unicode.LineEndsAlone] {s : State Unit μ lim} (silent : P {}) (gives : ∀ h, P h → h.Gives Q)
    (h : s.Every P Q) {w : WindowSpec μ} (scene : ∀ n ∈ w.content.nodes, n.Every P) {subs : List (Sub μ)}
    (heard : ∀ x ∈ subs, x.Gives Q) : (publishWindow .ordinary s w subs).Says P Q := by
  unfold publishWindow
  dsimp only
  split
  · rename_i draws
    simp only [Bool.and_eq_true] at draws
    have full := draws.1.1.1.1
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      rename_i f built
      split at ok <;> try contradiction
      rename_i a made
      repeat' split at ok
      all_goals try contradiction
      rename_i valid _ accepted
      cases ok
      have info := (Presentation.present_ok _ _ _ _ accepted).1
      have views := Snapshot.buildWith_every silent _ _ _ _ f scene built
      refine install_says gives h heard _ _ ?_ ?_
      · dsimp only; rw [info]
        exact (State.prepare_fits made).1.symm ▸ views.1
      · dsimp only; rw [info]
        exact guardRoot_every _ _ (State.prepare_every made views.2)
    · exact failed_says _ _ gives h _
  · exact publish_says silent gives h (by simp) scene heard

/-- Weaker properties. The policies have to be asked again. -/
theorem State.Every.mono {P' : Handlers μ → Prop} {Q' : μ → Prop} (views : ∀ h, P h → P' h) (says : ∀ m, Q m → Q' m)
    {s : State σ μ lim} (h : s.Every P Q) (given : s.cfg.host.routing.Gives Q') : s.Every P' Q' :=
  ⟨h.1.mono views says,fun r eq => (h.2.1 r eq).mono fun _ => views _,fun x mem => (h.2.2.1 x mem).mono says,given⟩

end

/-! ## What a published view does to the router (Plan.md §4.6 H-5, review/PLAN.md §4b.stale) -/

/-- The steps of the router from the state before a published view to the state after it: a pending drag, perhaps a new
scale, the view, and perhaps a request for the focus. The view may give a field a new text only if one was due. -/
def Installed (s next : State σ μ lim) : Prop :=
  next.renewal = s.renewal.shown ∧ ∃ cfg cfg' : Route.Config μ lim SecureAction.State,
    ∃ r : Route.State μ lim SecureAction.State,
      (r = s.host.route.arm s.stagedDrag ∨
        ∃ cfg k, r = {(Route.rescale cfg (s.host.route.arm s.stagedDrag) k).state with gate := {}}) ∧
      ∃ now root, let v := (Route.present cfg r now root (s.renewal == .due)).state
        next.host.route = v ∨ ∃ id, next.host.route = (Route.requestFocus cfg' v id).state

private theorem installFrame_installed (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Rendered σ μ ε lim)
    (bounded : f.front.surface.Bounded lim) : Installed s (installFrame p s f bounded).state := by
  have focus (t : State σ μ lim) : (applyFocus t).1.renewal = t.renewal ∧ ((applyFocus t).1.host.route = t.host.route ∨
      ∃ id, (applyFocus t).1.host.route =
        (Route.requestFocus (Host.routing t.cfg.host t.subscriptions) t.host.route id).state) := by
    unfold applyFocus
    split
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inr ⟨_,rfl⟩⟩
  refine ⟨?_,?_⟩
  · simp only [installFrame]
    exact (focus _).1
  have moved (subs : List (Sub μ)) (ratio : Option Rat) :
      let r := (Host.rescale s.cfg.host s.subscriptions (Host.enqueue s.dispatchHost (s.scaleNews subs)).state ratio).state.route
      r = s.host.route.arm s.stagedDrag ∨
        ∃ cfg k, r = {(Route.rescale cfg (s.host.route.arm s.stagedDrag) k).state with gate := {}} := by
    cases ratio with
    | none => exact .inl rfl
    | some k => exact .inr ⟨_,k,rfl⟩
  have last := (focus {s with
    beforeScale := none,stagedDrag := none,animation := f.animation,scrollFix := f.scrollFix,transitions := f.transitions
    host := (Host.present s.cfg.host (Sub.resolve (· == .main) (p.subscriptions s.model))
      (Host.rescale s.cfg.host s.subscriptions (Host.enqueue s.dispatchHost
        (s.scaleNews (Sub.resolve (· == .main) (p.subscriptions s.model)))).state
          (s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor)).state
      f.snapshot.layout.root (s.renewal == .due)).state
    front := some ⟨f.front,bounded,f.layerCache,f.capture⟩,tree := some f.snapshot.tree
    subscriptions := Sub.resolve (· == .main) (p.subscriptions s.model)
    reported := if Route.hearsScale (Sub.resolve (· == .main) (p.subscriptions s.model)) then some s.cfg.context.scale else none
    title := f.snapshot.title,dirty := false,renewal := s.renewal.shown,cfg.target.force := false}).2
  dsimp only at last
  rw [Host.present_route] at last
  simp only [installFrame]
  exact ⟨_,_,_,moved _ _,_,_,last⟩

/-- **A published view of a window** does this to its router, in full screen too. -/
theorem publishWindow_routed (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ))
    (h : (publishWindow mode s w subs).published = true) : Installed s (publishWindow mode s w subs).state := by
  unfold publishWindow at h ⊢
  dsimp only at h ⊢
  split
  · rename_i full
    rw [ite_eq_left full] at h
    split
    · rename_i post ok
      simp only [fullScreen,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals try contradiction
      cases ok
      exact installFrame_installed ..
    · rename_i bad
      rw [bad] at h
      simp only [fallback_published] at h; contradiction
  · rename_i plain
    rw [ite_eq_right plain] at h
    revert h
    simp only [publish]
    split
    · exact nofun
    split
    · exact nofun
    split
    · split
      · rw [fallback_published]; exact nofun
      · exact fun _ => installFrame_installed ..
    · exact nofun

end Runtime
end LeanGtk

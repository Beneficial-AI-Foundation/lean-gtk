import LeanGtk.App.Route
import LeanGtk.Anim.ScrollPhysics

/-!
# Window scroll motion (Plan.md §4.5 L-10, §4.8 A-5, A-7, §4.9 X-7)

Pass one validated native host result to update. Apply its writes to the
retained tree after local edits and before reconciliation. Staged requests
survive message backpressure. Repair against the committed presentation
and session, applying any corrected writes before the next reconciliation.
Use the window's animation clock throughout, never the raw input timestamp.
Clear the registry on shutdown and on permanent publication failure.
-/

namespace LeanGtk.ScrollMotion
open Anim.ScrollPhysics

variable {μ α : Type} {lim : Limits}

/-- A programmatic scroll to an absolute logical position in the current
presentation. An absent descriptor means direct positioning. -/
structure Request where
  id : NodeId
  offset : Len
  animation : Option Animation := none
  deriving DecidableEq, Repr

/-- One track per viewport. A completed track stays staged through retries
until repair can commit the terminal sample. No model or handler is retained. -/
structure State where
  tracks : List (Lifecycle.Owner × Anim.ScrollPhysics.State) := []

/-- Deadlines to append to the window's armTracks and planTracks inputs. -/
def State.deadlines (s : State) (now : Nat) : List (Option Nat) :=
  s.tracks.map fun item => item.2.wake now

/-- An owner lookup includes the lifecycle birth, even after a keyed move. -/
def State.sample (s : State) (owner : Lifecycle.Owner) (now : Nat) : Option Len :=
  (s.tracks.lookup owner).map (·.sample now)

/-- Writes carry their original owners through staging. Dirty includes a newly
started track even before its first displacement. -/
structure Output where
  state : State
  writes : List (Lifecycle.Owner × Len) := []
  dirty : Bool := false
  errors : List Error := []

/-- Resolve only a currently live scroll owner, rejecting a reused path. -/
def Output.offset (out : Output) (session : Lifecycle.Session μ) (id : NodeId) : Option Len := do
  guard (id.kind == .scrollView)
  let owner ← Lifecycle.owner? session id
  out.writes.lookup owner

/-- A returned offset is from this session's exact owner. -/
theorem Output.live (out : Output) (session : Lifecycle.Session μ) (id : NodeId) (x : Len)
    (h : out.offset session id = some x) :
    ∃ o, Lifecycle.owner? session id = some o ∧ (o,x) ∈ out.writes := by
  simp only [offset,bind,Option.bind] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    next o found =>
      obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp h
      exact ⟨o,found,by simp [eq]⟩

private def install (out : Output) (session : Lifecycle.Session μ)
    (r : Retained μ) : Retained μ :=
  let children := r.children.attach.map fun c => install out session c.val
  let value := match out.offset session r.id with
    | none => r.state
    | some offset => Value.int offset.units
  {r with children, state := value}
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

/-- Apply all samples in one traversal, including nested scroll owners.
Pass the session corresponding to the input retained tree. -/
def Output.applyTo (out : Output) (session : Lifecycle.Session μ) (r : Retained μ) : Retained μ :=
  if out.writes.isEmpty then r else install out session r

private structure Viewport where
  owner : Lifecycle.Owner
  axis : Scroll.Axis
  position : Len
  reduce : Bool
  dragging : Bool

private def lookup (route : Route.State μ lim α) (nodes : List (LaidOut μ lim))
    (force : Bool) (id : NodeId) : Result Viewport := do
  let some owner := Lifecycle.owner? route.session id | throw (.notFound "scroll owner")
  let [t] := nodes.filter (·.id == id) | throw (.invalidArgument "missing or ambiguous scroll view")
  if t.source.kind != .scrollView || t.style.disabled || t.style.hidden then
    throw (.unsupported "unavailable scroll view")
  let state := t.box.scrollState
  let reduce ← t.env.read .reduceMotion
  return ⟨owner,state.axis,state.offset,force || reduce,route.barDrag == some owner⟩

private def Viewport.start (v : Viewport) (x : Len) : Anim.ScrollPhysics.State :=
  .start v.axis.content v.axis.viewport x

private def Viewport.adjust (v : Viewport) (now : Nat)
    (old : Anim.ScrollPhysics.State) : Anim.ScrollPhysics.State :=
  let p := old.resize now v.axis.content v.axis.viewport
  if v.dragging then p.stop now else if v.reduce then p.settle now else p

-- A routed wheel uses the authoritative clamped endpoint. The difference
-- between the old and new staged positions is the accepted impulse.
private structure Input where
  request : Request
  wheel : Bool := false
  routed : Bool := false

private def routed (before after : Route.State μ lim α) (events : List Event) : Option Input := do
  let (id,x) ← after.scrollTo
  let e ← events.reverse.find? (fun ev => !ev.synthetic)
  let changed := before.scrollTo != after.scrollTo
  match e.raw with
  | .scroll _ =>
    guard changed
    return ⟨⟨id,x,none⟩,true,true⟩
  | .key _ =>
    guard changed
    return ⟨⟨id,x,none⟩,false,true⟩
  | .pointer p =>
    guard (changed || before.barDrag != after.barDrag)
    guard (after.barDrag.any (·.id == id))
    match p.action with
    | .down _ | .move => return ⟨⟨id,x,none⟩,false,true⟩
    | _ => none
  | _ => none

private def applyInput (limits : Limits) (v : Viewport) (now : Nat)
    (old : Anim.ScrollPhysics.State) (input : Input) : Result Anim.ScrollPhysics.State := do
  if v.dragging && !input.routed then throw (.unsupported "scrollbar captured")
  let dst := v.axis.clamp input.request.offset
  if dst == old.sample now || v.dragging then return v.start dst
  if input.wheel then return old.wheel limits v.reduce now (dst - old.sample now)
  match input.request.animation with
  | none => return v.start dst
  | some a => return old.scrollTo limits v.reduce now a dst

private def advance (s : State) (route : Route.State μ lim α) (inputs : List Input)
    (now : Nat) (force committing : Bool) : Output := Id.run do
  if s.tracks.isEmpty && inputs.isEmpty then return {state := {}}
  let nodes := (route.root.map Focus.nodes).getD [] |>.filter (·.source.kind == .scrollView)
  let mut tracks := []
  let mut errors := []
  let mut dirty := false
  for (owner,old) in s.tracks do
    if Lifecycle.owner? route.session owner.id != some owner then continue
    match lookup route nodes force owner.id with
    | .error (.unsupported _) => continue
    | .error e => errors := e :: errors
    | .ok v => tracks := (v.owner,v.adjust now old) :: tracks
  for input in inputs do
    match lookup route nodes force input.request.id with
    | .error e => errors := e :: errors
    | .ok v =>
      let old := (tracks.lookup v.owner).getD (v.start v.position)
      match applyInput lim v now old input with
      | .error e => errors := e :: errors
      | .ok next =>
        if let some e := next.diagnostic then errors := e :: errors
        tracks := (v.owner,next) :: tracks.filter (fun pair => pair.1 != v.owner)
        dirty := true
  let ordered := tracks.reverse
  let writes := ordered.map fun (o,t) => (o,t.sample now)
  for (owner,x) in writes do
    if let some v := nodes.find? (·.id == owner.id) then
      if x != v.box.scrollState.offset then dirty := true
  let live := if committing then ordered.filter (fun p => p.2.active now) else ordered
  return ⟨⟨live⟩,writes,dirty,errors.reverse⟩

/-- Process one host step. Pass the route immediately before input, the
resulting route, Host.Output.events, and only the commands actually issued
in this portion. Direct native input precedes program commands. -/
def State.update (s : State) (before after : Route.State μ lim α) (events : List Event)
    (commands : List Request) (now : Nat) (forceReduce : Bool := false) : Output :=
  advance s after ((routed before after events).toList ++ commands.map (fun r => {request := r}))
    now forceReduce false

/-- Repair after Host.present using the new geometry, environment and session.
Write the returned offsets even when the deadline just passed. If dirty,
publish the corrected retained positions on the next frame. -/
def State.repair (s : State) (installed : Route.State μ lim α) (now : Nat)
    (forceReduce : Bool := false) : Output :=
  advance s installed [] now forceReduce true

private theorem install_depth (out : Output) (session : Lifecycle.Session μ) (r : Retained μ) :
    Nested.depth (install out session r) = Nested.depth r ∧
      Nested.nodes (install out session r) = Nested.nodes r := by
  induction r using Nested.induct with | step r ih =>
  rw [install]
  constructor
  · refine Nested.depth_congr ?_
    simp [Nested.kids]
    exact fun c mem => (ih c (Array.mem_toList_iff.mpr mem)).1
  · refine Nested.nodes_congr ?_
    simp [Nested.kids]
    exact fun c mem => (ih c (Array.mem_toList_iff.mpr mem)).2

/-- Scroll positions neither add a level nor a node (Plan.md §4.1 S-4). -/
theorem Output.applyTo_depth (out : Output) (session : Lifecycle.Session μ) (r : Retained μ) :
    Nested.depth (out.applyTo session r) = Nested.depth r ∧
      Nested.nodes (out.applyTo session r) = Nested.nodes r := by
  unfold applyTo
  split
  · exact ⟨rfl,rfl⟩
  · exact install_depth ..

end LeanGtk.ScrollMotion

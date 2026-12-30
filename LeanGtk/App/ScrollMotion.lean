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

/-- What is left of an event without its key and its text (review/PLAN.md §4b.host). -/
def LeanGtk.Event.kind (e : Event) : Event := {e with raw := match e.raw with
  | .key _ => .key {physical := 0,logical := .other 0,down := false}
  | .text _ => .text .cancel
  | raw => raw}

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

/-- The tracks after a step in reverse order, before the limit, with the errors in reverse order. -/
private structure Gathered where
  tracks : List (Lifecycle.Owner × Anim.ScrollPhysics.State) := []
  errors : List Error := []
  dirty : Bool := false

-- A track goes on while its owner lives and is an available scroll view.
private def Gathered.carry (route : Route.State μ lim α) (nodes : List (LaidOut μ lim)) (force : Bool)
    (now : Nat) (g : Gathered) (x : Lifecycle.Owner × Anim.ScrollPhysics.State) : Gathered :=
  if Lifecycle.owner? route.session x.1.id != some x.1 then g else
  match lookup route nodes force x.1.id with
  | .error (.unsupported _) => g
  | .error e => {g with errors := e :: g.errors}
  | .ok v => {g with tracks := (v.owner,v.adjust now x.2) :: g.tracks}

-- An input replaces the track of its view.
private def Gathered.drive (route : Route.State μ lim α) (nodes : List (LaidOut μ lim)) (force : Bool)
    (now : Nat) (g : Gathered) (input : Input) : Gathered :=
  match lookup route nodes force input.request.id with
  | .error e => {g with errors := e :: g.errors}
  | .ok v =>
    let old := (g.tracks.lookup v.owner).getD (v.start v.position)
    match applyInput lim v now old input with
    | .error e => {g with errors := e :: g.errors}
    | .ok next =>
      { tracks := (v.owner,next) :: g.tracks.filter (fun pair => pair.1 != v.owner)
        errors := next.diagnostic.toList ++ g.errors
        dirty := true }

private def views (route : Route.State μ lim α) : List (LaidOut μ lim) :=
  (route.root.map Focus.nodes).getD [] |>.filter (·.source.kind == .scrollView)

private def gather (s : State) (route : Route.State μ lim α) (inputs : List Input)
    (now : Nat) (force : Bool) : Gathered :=
  inputs.foldl (Gathered.drive route (views route) force now)
    (s.tracks.foldl (Gathered.carry route (views route) force now) {})

-- `take` never cuts a track of a view within the limits (`advance_whole`).
private def advance (s : State) (route : Route.State μ lim α) (inputs : List Input)
    (now : Nat) (force committing : Bool) : Output :=
  if s.tracks.isEmpty && inputs.isEmpty then {state := {}} else
  let nodes := views route
  let g := gather s route inputs now force
  let ordered := g.tracks.reverse.take lim.nodes
  let writes := ordered.map fun (o,t) => (o,t.sample now)
  let moved := writes.any fun (owner,x) =>
    (nodes.find? (·.id == owner.id)).any fun v => x != v.box.scrollState.offset
  let live := if committing then ordered.filter (fun p => p.2.active now) else ordered
  ⟨⟨live⟩,writes,g.dirty || moved,g.errors.reverse⟩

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

/-- All tracks after a step, in order, before the limit cuts the list. `State.update_whole` says that it
cuts nothing. -/
def State.updated (s : State) (before after : Route.State μ lim α) (events : List Event)
    (commands : List Request) (now : Nat) (forceReduce : Bool := false) :
    List (Lifecycle.Owner × Anim.ScrollPhysics.State) :=
  (gather s after ((routed before after events).toList ++ commands.map (fun r => {request := r}))
    now forceReduce).tracks.reverse

/-! ## What the tracks take (Plan.md §4.1 S-7) -/

private theorem advance_few (s : State) (route : Route.State μ lim α) (inputs : List Input)
    (now : Nat) (force committing : Bool) :
    let out := advance s route inputs now force committing
    out.state.tracks.length ≤ lim.nodes ∧ out.writes.length ≤ lim.nodes := by
  unfold advance
  dsimp only
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · have most := List.length_take_le lim.nodes (gather s route inputs now force).tracks.reverse
    refine ⟨?_,by rw [List.length_map]; exact most⟩
    dsimp only
    split
    · exact Nat.le_trans (List.length_filter_le ..) most
    · exact most

/-- A step keeps at most `nodes` tracks and writes at most as many positions. -/
theorem State.update_few (s : State) (before after : Route.State μ lim α) (events : List Event)
    (commands : List Request) (now : Nat) (force : Bool) :
    (s.update before after events commands now force).state.tracks.length ≤ lim.nodes ∧
      (s.update before after events commands now force).writes.length ≤ lim.nodes := advance_few ..

/-- So does a repair. -/
theorem State.repair_few (s : State) (installed : Route.State μ lim α) (now : Nat) (force : Bool) :
    (s.repair installed now force).state.tracks.length ≤ lim.nodes ∧
      (s.repair installed now force).writes.length ≤ lim.nodes := advance_few ..

/-- One track for each owner. -/
def State.Distinct (s : State) : Prop := (s.tracks.map (·.1)).Nodup

-- Different owners, each the present owner of the identifier of a view in the list.
private def Placed (route : Route.State μ lim α) (nodes : List (LaidOut μ lim))
    (tracks : List (Lifecycle.Owner × Anim.ScrollPhysics.State)) : Prop :=
  (tracks.map (·.1)).Nodup ∧ ∀ x ∈ tracks, Lifecycle.owner? route.session x.1.id = some x.1 ∧
    x.1.id ∈ nodes.map (·.id)

private theorem owner_id {session : Lifecycle.Session μ} {id : NodeId} {o : Lifecycle.Owner}
    (h : Lifecycle.owner? session id = some o) : o.id = id := by
  unfold Lifecycle.owner? at h
  split at h <;> cases h
  rfl

private theorem lookup_ok {route : Route.State μ lim α} {nodes : List (LaidOut μ lim)} {force : Bool}
    {id : NodeId} {v : Viewport} (h : lookup route nodes force id = .ok v) :
    v.owner.id = id ∧ Lifecycle.owner? route.session id = some v.owner ∧ id ∈ nodes.map (·.id) := by
  simp only [lookup,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i owner found
  split at h <;> try contradiction
  rename_i t only
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  have mem : t ∈ nodes.filter (·.id == id) := by rw [only]; exact List.mem_singleton_self _
  obtain ⟨mem,same⟩ := List.mem_filter.mp mem
  exact ⟨owner_id found,found,List.mem_map.mpr ⟨t,mem,eq_of_beq same⟩⟩

private theorem Placed.cons {route : Route.State μ lim α} {nodes : List (LaidOut μ lim)}
    {tracks : List (Lifecycle.Owner × Anim.ScrollPhysics.State)} (h : Placed route nodes tracks)
    {force : Bool} {id : NodeId} {v : Viewport} (ok : lookup route nodes force id = .ok v)
    (new : v.owner ∉ tracks.map (·.1)) (p : Anim.ScrollPhysics.State) :
    Placed route nodes ((v.owner,p) :: tracks) := by
  obtain ⟨same,own,mem⟩ := lookup_ok ok
  refine ⟨by rw [List.map_cons,List.nodup_cons]; exact ⟨new,h.1⟩,fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · dsimp only; rw [same]; exact ⟨own,mem⟩
  · exact h.2 x hx

private theorem carry_placed (route : Route.State μ lim α) (nodes : List (LaidOut μ lim)) (force : Bool)
    (now : Nat) (xs : List (Lifecycle.Owner × Anim.ScrollPhysics.State)) (g : Gathered)
    (h : Placed route nodes g.tracks) (apart : (g.tracks.map (·.1) ++ xs.map (·.1)).Nodup) :
    Placed route nodes (xs.foldl (Gathered.carry route nodes force now) g).tracks := by
  induction xs generalizing g with
  | nil => exact h
  | cons x xs ih =>
    have rest : (g.tracks.map (·.1) ++ xs.map (·.1)).Nodup :=
      apart.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self ..))
    rw [List.foldl_cons]
    unfold Gathered.carry
    split
    · exact ih _ h rest
    rename_i live
    have live : Lifecycle.owner? route.session x.1.id = some x.1 := by simpa using live
    split
    · exact ih _ h rest
    · exact ih _ h rest
    · rename_i v ok
      have own : v.owner = x.1 := Option.some.inj ((lookup_ok ok).2.1.symm.trans live)
      have moved := List.perm_middle.nodup_iff.mp apart
      rw [List.nodup_cons] at moved
      refine ih _ (h.cons ok (fun mem => moved.1 (List.mem_append_left _ (show x.1 ∈ _ from own ▸ mem))) _) ?_
      dsimp only
      rw [List.map_cons,List.cons_append,List.nodup_cons,own]
      exact moved

private theorem drive_placed (route : Route.State μ lim α) (nodes : List (LaidOut μ lim)) (force : Bool)
    (now : Nat) (xs : List Input) (g : Gathered) (h : Placed route nodes g.tracks) :
    Placed route nodes (xs.foldl (Gathered.drive route nodes force now) g).tracks := by
  induction xs generalizing g with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    unfold Gathered.drive
    split
    · exact h
    rename_i v ok
    dsimp only
    split
    · exact h
    · have kept : Placed route nodes (g.tracks.filter fun pair => pair.1 != v.owner) :=
        ⟨h.1.sublist (List.filter_sublist.map _),fun x hx => h.2 x (List.mem_filter.mp hx).1⟩
      refine kept.cons ok (fun mem => ?_) _
      obtain ⟨y,hy,same⟩ := List.mem_map.mp mem
      simpa [same] using (List.mem_filter.mp hy).2

private theorem gather_placed {s : State} (h : s.Distinct) (route : Route.State μ lim α)
    (inputs : List Input) (now : Nat) (force : Bool) :
    Placed route (views route) (gather s route inputs now force).tracks :=
  drive_placed _ _ _ _ _ _ (carry_placed _ _ _ _ _ _ ⟨List.nodup_nil,fun _ h => nomatch h⟩ (by simpa [State.Distinct] using h))

private theorem Placed.few {route : Route.State μ lim α} {nodes : List (LaidOut μ lim)}
    {tracks : List (Lifecycle.Owner × Anim.ScrollPhysics.State)} (h : Placed route nodes tracks) :
    tracks.length ≤ nodes.length := by
  have ids : (tracks.map (·.1.id)).Nodup := by
    obtain ⟨apart,own⟩ := h
    induction tracks with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.map_cons,List.nodup_cons] at apart ⊢
      refine ⟨fun mem => apart.1 ?_,ih apart.2 fun y hy => own y (List.mem_cons_of_mem _ hy)⟩
      obtain ⟨y,hy,same⟩ := List.mem_map.mp mem
      have a := (own x List.mem_cons_self).1
      have b := (own y (List.mem_cons_of_mem _ hy)).1
      rw [same,a] at b
      exact List.mem_map.mpr ⟨y,hy,(Option.some.inj b).symm⟩
  have := ids.length_le_of_subset (l₂ := nodes.map (·.id)) (by
    intro i mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact (h.2 x hx).2)
  simpa using this

private theorem advance_whole {s : State} (h : s.Distinct) (route : Route.State μ lim α)
    (inputs : List Input) (now : Nat) (force committing : Bool)
    (fits : ∀ r, route.root = some r → (Focus.nodes r).length ≤ lim.nodes) :
    (advance s route inputs now force committing).state.Distinct ∧
      (gather s route inputs now force).tracks.reverse.take lim.nodes =
        (gather s route inputs now force).tracks.reverse := by
  have placed := gather_placed h route inputs now force
  have few : (views route).length ≤ lim.nodes := by
    refine Nat.le_trans (List.length_filter_le ..) ?_
    cases root : route.root with
    | none => exact Nat.zero_le _
    | some r => exact fits r root
  have whole := List.take_of_length_le (l := (gather s route inputs now force).tracks.reverse)
    (by rw [List.length_reverse]; exact Nat.le_trans placed.few few)
  refine ⟨?_,whole⟩
  unfold advance
  dsimp only
  split
  · exact List.nodup_nil
  rw [whole]
  have back : ((gather s route inputs now force).tracks.reverse.map (·.1)).Nodup := by
    rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr placed.1
  unfold State.Distinct
  dsimp only
  split
  · exact back.sublist (List.filter_sublist.map _)
  · exact back

/-- In a view of at most `nodes` nodes the limit cuts no track. Each owner has one track. -/
theorem State.update_whole {s : State} (h : s.Distinct) (before after : Route.State μ lim α)
    (events : List Event) (commands : List Request) (now : Nat) (force : Bool)
    (fits : ∀ r, after.root = some r → (Focus.nodes r).length ≤ lim.nodes) :
    (s.update before after events commands now force).state.Distinct ∧
      (s.update before after events commands now force).state.tracks =
        s.updated before after events commands now force := by
  have whole := advance_whole h after
    ((routed before after events).toList ++ commands.map (fun r => {request := r})) now force false fits
  refine ⟨whole.1,?_⟩
  unfold State.update State.updated advance
  dsimp only
  split
  · rename_i none
    rw [Bool.and_eq_true,List.isEmpty_iff,List.isEmpty_iff] at none
    rw [gather,none.1,none.2]
    rfl
  · exact whole.2

/-- A repair keeps one track for each owner. -/
theorem State.repair_distinct {s : State} (h : s.Distinct) (installed : Route.State μ lim α) (now : Nat)
    (force : Bool) (fits : ∀ r, installed.root = some r → (Focus.nodes r).length ≤ lim.nodes) :
    (s.repair installed now force).state.Distinct := (advance_whole h installed [] now force true fits).1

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

private theorem install_every {P : Handlers μ → Prop} (out : Output) (session : Lifecycle.Session μ) {r : Retained μ}
    (h : r.Every P) : (install out session r).Every P := by
  induction r using Nested.induct with | step r ih =>
  rw [install]
  refine .node (P := fun u : Retained μ => P u.handlers) h.own fun c mem => ?_
  simp only [Nested.kids,Array.toList_map,List.mem_map] at mem
  obtain ⟨d,_,rfl⟩ := mem
  have mem : d.val ∈ Nested.kids r := Array.mem_toList_iff.mpr d.property
  exact ih d.val mem (h.kid mem)

/-- Scroll positions change no handler (review/PLAN.md §4b.inv). -/
theorem Output.applyTo_every {P : Handlers μ → Prop} (out : Output) (session : Lifecycle.Session μ) {r : Retained μ}
    (h : r.Every P) : (out.applyTo session r).Every P := by
  unfold applyTo
  split
  · exact h
  · exact install_every out session h

private theorem install_looks {P : NodeId → Nature μ → Prop} (out : Output) (session : Lifecycle.Session μ) (r : Retained μ) :
    Nested.Every (fun u : Retained μ => P u.id u.nature) (install out session r) ↔ Nested.Every (fun u : Retained μ => P u.id u.nature) r := by
  induction r using Nested.induct with | step r ih =>
  rw [install]
  refine ⟨fun h => .node (P := fun u : Retained μ => P u.id u.nature) h.own fun c mem => (ih c mem).mp (h.kid ?_),
    fun h => .node (P := fun u : Retained μ => P u.id u.nature) h.own fun c mem => ?_⟩
  · simp only [Nested.kids,Array.toList_map,List.mem_map]
    exact ⟨⟨c,Array.mem_toList_iff.mp mem⟩,Array.mem_toList_iff.mpr (Array.mem_attach _ _),rfl⟩
  · simp only [Nested.kids,Array.toList_map,List.mem_map] at mem
    obtain ⟨d,_,rfl⟩ := mem
    have mem : d.val ∈ Nested.kids r := Array.mem_toList_iff.mpr d.property
    exact (ih d.val mem).mpr (h.kid mem)

/-- Scroll positions change neither the identity nor the nature of a view. -/
theorem Output.applyTo_looks {P : NodeId → Nature μ → Prop} (out : Output) (session : Lifecycle.Session μ) (r : Retained μ) :
    Nested.Every (fun u : Retained μ => P u.id u.nature) (out.applyTo session r) ↔ Nested.Every (fun u : Retained μ => P u.id u.nature) r := by
  unfold applyTo
  split
  · exact .rfl
  · exact install_looks ..

/-! ## No scroll position depends on a private text (review/PLAN.md §4b) -/

/-- What the scroll motion reads of two routes agrees, if `g` hides the private texts of their views. -/
structure Agree (g : String → String) (a b : Route.State μ lim α) : Prop where
  session : a.session.Same b.session
  root : a.root.map (LaidOut.cover g) = b.root.map (LaidOut.cover g)
  scrollTo : a.scrollTo = b.scrollTo
  barDrag : a.barDrag = b.barDrag

private theorem filter_cover (g : String → String) (p : LaidOut μ lim → Bool) (same : ∀ t, p (t.cover g) = p t)
    (nodes : List (LaidOut μ lim)) :
    (nodes.map (LaidOut.cover g)).filter p = (nodes.filter p).map (LaidOut.cover g) := by
  rw [List.filter_map]
  exact congrArg (fun q => (nodes.filter q).map (LaidOut.cover g)) (funext same)

private theorem lookup_cover {g : String → String} {a b : Route.State μ lim α} (same : Agree g a b)
    (nodes : List (LaidOut μ lim)) (force : Bool) (id : NodeId) :
    lookup a (nodes.map (LaidOut.cover g)) force id = lookup b nodes force id := by
  unfold lookup
  rw [same.session.owner,same.barDrag,filter_cover g (·.id == id) fun t => by rw [LaidOut.cover_id]]
  cases Lifecycle.owner? b.session id with
  | none => rfl
  | some owner =>
    cases nodes.filter (·.id == id) with
    | nil => rfl
    | cons t ts =>
      cases ts with
      | cons => rfl
      | nil =>
        simp only [List.map_cons,List.map_nil,LaidOut.cover_source,Retained.cover_kind,LaidOut.cover_style,
          LaidOut.cover_box,LaidOut.cover_env]

private theorem views_same {g : String → String} {a b : Route.State μ lim α} (same : Agree g a b) :
    (views a).map (LaidOut.cover g) = (views b).map (LaidOut.cover g) := by
  have one (r : Route.State μ lim α) : (views r).map (LaidOut.cover g) =
      (((r.root.map (LaidOut.cover g)).map Focus.nodes).getD []).filter (·.source.kind == .scrollView) := by
    unfold views
    rw [← filter_cover g _ fun t => by rw [LaidOut.cover_source,Retained.cover_kind]]
    cases r.root with
    | none => rfl
    | some root => simp only [Option.map_some,Option.getD_some,Focus.nodes,A11y.nodes_cover]
  rw [one,one,same.root]

private theorem advance_same {g : String → String} {a b : Route.State μ lim α} (same : Agree g a b) (s : State)
    (inputs : List Input) (now : Nat) (force committing : Bool) :
    advance s a inputs now force committing = advance s b inputs now force committing := by
  have refl (r : Route.State μ lim α) : Agree g r r := ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  have look (id : NodeId) : lookup a (views a) force id = lookup b (views b) force id := by
    rw [← lookup_cover (refl a),← lookup_cover (refl b),views_same same,
      lookup_cover same (views b),lookup_cover (refl b)]
  have carry : Gathered.carry a (views a) force now = Gathered.carry b (views b) force now := by
    funext g x
    simp only [Gathered.carry,look,same.session.owner]
  have drive : Gathered.drive a (views a) force now = Gathered.drive b (views b) force now := by
    funext g x
    simp only [Gathered.drive,look]
  have moved (id : NodeId) (x : Len) :
      ((views a).find? (·.id == id)).any (fun v => x != v.box.scrollState.offset) =
        ((views b).find? (·.id == id)).any (fun v => x != v.box.scrollState.offset) := by
    have one (vs : List (LaidOut μ lim)) : (vs.find? (·.id == id)).any (fun v => x != v.box.scrollState.offset) =
        ((vs.map (LaidOut.cover g)).find? (·.id == id)).any (fun v => x != v.box.scrollState.offset) := by
      rw [List.find?_map,Option.any_map]
      simp only [Function.comp_def,LaidOut.cover_id,LaidOut.cover_box]
    rw [one,one (views b),views_same same]
  simp only [advance,gather,carry,drive,moved]

/-- One step of the scroll motion does not depend on a private text. -/
theorem State.update_same {g : String → String} {a a' b b' : Route.State μ lim α} (before : Agree g a b)
    (after : Agree g a' b') (s : State) (events : List Event) (commands : List Request) (now : Nat) (force : Bool) :
    s.update a a' events commands now force = s.update b b' events commands now force := by
  have input : routed a a' events = routed b b' events := by
    simp only [routed,before.scrollTo,after.scrollTo,before.barDrag,after.barDrag]
  simp only [update,input,advance_same after]

/-- **It reads of an event only what kind it is**, and not which key or which text (`Event.kind`). -/
theorem State.update_kind (s : State) (before after : Route.State μ lim α) (events : List Event)
    (commands : List Request) (now : Nat) (force : Bool) :
    s.update before after (events.map Event.kind) commands now force = s.update before after events commands now force := by
  have found (xs : List Event) : (xs.map Event.kind).find? (fun e => !e.synthetic) =
      (xs.find? fun e => !e.synthetic).map Event.kind := by
    rw [List.find?_map]; rfl
  have input : routed before after (events.map Event.kind) = routed before after events := by
    unfold routed
    rw [← List.map_reverse,found]
    cases after.scrollTo with
    | none => rfl
    | some x =>
      cases events.reverse.find? fun e => !e.synthetic with
      | none => rfl
      | some e => obtain ⟨raw,_⟩ := e; cases raw <;> rfl
  simp only [update,input]

/-- Nor does its repair after a new view. -/
theorem State.repair_same {g : String → String} {a b : Route.State μ lim α} (same : Agree g a b) (s : State)
    (now : Nat) (force : Bool) : s.repair a now force = s.repair b now force := advance_same same ..

private theorem install_cover (g : String → String) (out : Output) {a b : Lifecycle.Session μ} (same : a.Same b)
    (r : Retained μ) : install out a (r.cover g) = (install out b r).cover g := by
  induction r using Nested.induct with | step r ih =>
  have walk (session : Lifecycle.Session μ) (r : Retained μ) : install out session r =
      {r with children := r.children.map (install out session),
              state := match out.offset session r.id with | none => r.state | some x => Value.int x.units} := by
    rw [install]
    simp
  have offset : out.offset a r.id = out.offset b r.id := by simp only [Output.offset,same.owner]
  rw [walk,walk b,Retained.cover_eq,Retained.cover_eq]
  simp only [offset,Array.map_map]
  congr 1
  exact Array.map_congr_left fun c mem => ih c (Array.mem_toList_iff.mpr mem)

/-- New scroll positions go to the same views. -/
theorem Output.applyTo_cover (g : String → String) (out : Output) {a b : Lifecycle.Session μ} (same : a.Same b)
    (r : Retained μ) : out.applyTo a (r.cover g) = (out.applyTo b r).cover g := by
  unfold applyTo
  split
  · rfl
  · exact install_cover g out same r

end LeanGtk.ScrollMotion

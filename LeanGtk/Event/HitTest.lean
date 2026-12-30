import LeanGtk.Tree.Origin
import LeanGtk.Tree.ToLayout

/-! # Pointer targets in presented geometry (Plan.md §3.3, §4.6 H-1)

A node draws its own content before its children, in increasing child order.
Test that order backwards. An unclipped parent permits overflow, so a miss on
the parent's own frame must not prune that parent's children. Coordinates and
frames are absolute logical lengths, as in the input stream.
-/

namespace LeanGtk

/-- The target of a pointer event, together with its exact ancestry in the
presented tree. Parent first makes bubbling and shared path tails inexpensive. -/
structure HitTarget (μ : Type) (lim : Limits) where
  node : LaidOut μ lim
  ancestors : List (LaidOut μ lim)

variable {μ : Type} {lim : Limits}

namespace HitTarget

/-- Resolved retained identity for grabs and activation. -/
def id (n : HitTarget μ lim) : NodeId := n.node.id

/-- The current target's typed handlers. -/
def handlers (n : HitTarget μ lim) : Handlers μ := n.node.source.handlers

/-- Root-to-target order for capture, including both endpoints. -/
def path (n : HitTarget μ lim) : List (LaidOut μ lim) := (n.node :: n.ancestors).reverse

/-- Controls and explicit pointer or edit handlers participate by default.
Non-interactive decorations allow events to reach the controls behind them. -/
def defaultAccept (r : Retained μ) : Bool :=
  r.kind == .button || r.kind == .textField || r.kind == .scrollView ||
    r.handlers.drag.isSome || r.handlers.onAdjust.isSome || r.handlers.onTap.isSome ||
    r.handlers.onHover.isSome || r.handlers.onChange.isSome

/-- A pointer may cross a node if it is enabled, visible and admits the point
through its local and inherited clips. -/
def Allows (t : LaidOut μ lim) (p : Point) : Prop :=
  t.style.hidden = false ∧ t.style.disabled = false ∧
  t.source.props.hidden = false ∧ t.source.props.disabled = false ∧
  t.source.props.opacity ≠ 0 ∧ (t.box.clip = true → t.frame.contains p) ∧
  (∀ r, t.clip = some r → r.contains p)

/-- Hit eligibility is checked anew at the presented frame of this event. -/
def Eligible (n : HitTarget μ lim) (accept : Retained μ → Bool) (p : Point) : Prop :=
  accept n.node.source ∧ n.node.frame.contains p ∧ Allows n.node p ∧
    ∀ a ∈ n.ancestors, Allows a p

private def allows (p : Point) (t : LaidOut μ lim) : Bool :=
  !t.style.hidden && !t.style.disabled &&
    !t.source.props.hidden && !t.source.props.disabled && t.source.props.opacity != 0 &&
    (!t.box.clip || decide (t.frame.contains p)) &&
    t.clip.all (fun r => decide (r.contains p))

private theorem allows_iff (p : Point) (t : LaidOut μ lim) :
    allows p t ↔ Allows t p := by
  cases h : t.clip <;> simp [allows, Allows, h, and_assoc] <;> grind

/-- Check both the target and the complete ancestor chain. -/
def accepts (accept : Retained μ → Bool) (p : Point) (n : HitTarget μ lim) : Bool :=
  accept n.node.source && decide (n.node.frame.contains p) &&
    allows p n.node && n.ancestors.all (allows p)

/-- The executable hit predicate is equivalent to the geometry and state policy. -/
theorem accepts_iff (accept : Retained μ → Bool) (p : Point) (n : HitTarget μ lim) :
    n.accepts accept p ↔ n.Eligible accept p := by
  simp [accepts, Eligible, allows_iff, and_assoc]

/-- Back-to-front order of the presented nodes, retaining each concrete ancestry. -/
def paintOrder (t : LaidOut μ lim) (ancestors : List (LaidOut μ lim) := []) :
    List (HitTarget μ lim) :=
  ⟨t, ancestors⟩ :: t.children.attach.toList.flatMap
    (fun c => paintOrder c.val (t :: ancestors))
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

private def collect (t : LaidOut μ lim) (ancestors : List (LaidOut μ lim))
    (acc : List (HitTarget μ lim)) : List (HitTarget μ lim) :=
  t.children.attach.toList.foldl
    (fun xs c => collect c.val (t :: ancestors) xs) (⟨t,ancestors⟩ :: acc)
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

private theorem collect_eq (t : LaidOut μ lim) (as : List (LaidOut μ lim))
    (acc : List (HitTarget μ lim)) :
    collect t as acc = (paintOrder t as).reverse ++ acc := by
  rw [collect, paintOrder, List.reverse_cons, List.append_assoc, List.singleton_append]
  generalize (HitTarget.mk t as :: acc) = start
  generalize t.children.attach.toList = children
  induction children generalizing start with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih, collect_eq c.val, List.flatMap_cons, List.reverse_append,
      List.append_assoc]
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- One traversal in reverse painting order with shared ancestor paths. -/
def frontToBack (t : LaidOut μ lim) : List (HitTarget μ lim) := collect t [] []

/-- The linear traversal reverses the paint order of the presented tree. -/
theorem frontToBack_eq (t : LaidOut μ lim) : frontToBack t = (paintOrder t).reverse := by
  rw [frontToBack, collect_eq, List.append_nil]

end HitTarget

/-- Pick the last eligible node in paint order. Pass the current presented
layout on every call, including interpolated frames during animation. -/
def hitTest (t : LaidOut μ lim) (p : Point)
    (accept : Retained μ → Bool := HitTarget.defaultAccept) : Option (HitTarget μ lim) :=
  (HitTarget.frontToBack t).find? (HitTarget.accepts accept p)

namespace HitTarget

/-- Every link in this ancestry is a direct child edge of the presented tree. -/
inductive Route (root : LaidOut μ lim) : LaidOut μ lim → List (LaidOut μ lim) → Prop where
  | self : Route root root []
  | child {a b : LaidOut μ lim} {as : List (LaidOut μ lim)} :
      Route root a as → b ∈ a.children → Route root b (a :: as)

private theorem route_of_mem (root t : LaidOut μ lim) (as : List (LaidOut μ lim))
    (n : HitTarget μ lim) (h : n ∈ paintOrder t as) (r : Route root t as) :
    Route root n.node n.ancestors := by
  rw [paintOrder, List.mem_cons] at h
  rcases h with rfl | h
  · exact r
  · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
    exact route_of_mem root c.val (t :: as) n hc (.child r c.property)
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- Every path of the presented tree is one of its targets. -/
theorem mem_route {root t : LaidOut μ lim} {as : List (LaidOut μ lim)} (r : Route root t as) :
    HitTarget.mk t as ∈ paintOrder root := by
  have go (n : LaidOut μ lim) (up : List (LaidOut μ lim)) {b : LaidOut μ lim} {bs : List (LaidOut μ lim)}
      (h : HitTarget.mk b bs ∈ paintOrder n up) (c : LaidOut μ lim) (mem : c ∈ b.children) :
      HitTarget.mk c (b :: bs) ∈ paintOrder n up := by
    induction size : sizeOf n using Nat.strongRecOn generalizing n up with
    | ind k ih =>
      rw [paintOrder,List.mem_cons] at h ⊢
      right
      rcases h with h | h
      · cases h
        refine List.mem_flatMap.mpr ⟨⟨c,mem⟩,Array.mem_toList_iff.mpr (Array.mem_attach ..),?_⟩
        rw [paintOrder]
        exact List.mem_cons_self
      · obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
        refine List.mem_flatMap.mpr ⟨d,hd,ih (sizeOf d.val) ?_ d.val _ h rfl⟩
        have small := Array.sizeOf_lt_of_mem d.property
        cases n
        simp only [LaidOut.mk.sizeOf_spec] at size small ⊢
        omega
  induction r with
  | self =>
    rw [paintOrder]
    exact List.mem_cons_self
  | child _ mem ih => exact go root [] ih _ mem

/-- A target is the last eligible occurrence, even for a tree with duplicate identities. -/
theorem hit_iff (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool)
    (n : HitTarget μ lim) : hitTest t p accept = some n ↔
    n.Eligible accept p ∧ ∃ before after, paintOrder t = before ++ n :: after ∧
      ∀ later ∈ after, ¬later.Eligible accept p := by
  rw [hitTest, frontToBack_eq, List.find?_eq_some_iff_append, accepts_iff]
  constructor
  · rintro ⟨he, a, b, h, hn⟩
    refine ⟨he,b.reverse,a.reverse,?_,?_⟩
    · simpa using congrArg List.reverse h
    · intro later hl
      intro he
      have hfalse := hn later (List.mem_reverse.mp hl)
      rw [(accepts_iff _ _ _).mpr he] at hfalse
      contradiction
  · rintro ⟨he, a, b, h, hn⟩
    refine ⟨he,b.reverse,a.reverse,?_,?_⟩
    · simp [h]
    · intro later hl
      have hfalse := mt (accepts_iff accept p later).mp (hn later (List.mem_reverse.mp hl))
      simpa using hfalse

/-- Capture and bubble receive the entire ancestry of the selected node. -/
theorem route (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool)
    (n : HitTarget μ lim) (h : hitTest t p accept = some n) :
    Route t n.node n.ancestors := by
  obtain ⟨_, a, b, eq, _⟩ := (hit_iff t p accept n).mp h
  exact route_of_mem t t [] n (by simp [eq]) .self

/-- A hit cannot be a fully clipped node. -/
theorem visible (n : HitTarget μ lim) (accept : Retained μ → Bool) (p : Point)
    (h : n.Eligible accept p) : n.node.visibleFrame.contains p ∧ ¬n.node.visibleFrame.IsEmpty := by
  obtain ⟨_, frame, ⟨_, _, _, _, _, _, clips⟩, _⟩ := h
  have hp : n.node.visibleFrame.contains p := by
    unfold LaidOut.visibleFrame
    split
    · exact frame
    · next r hr => exact (GRect.contains_inter _ _ _).mpr ⟨frame, clips r hr⟩
  exact ⟨hp, fun he => (GRect.isEmpty_iff _).mp he p hp⟩

/-- A miss means there is no eligible node at the point in the whole presentation. -/
theorem miss_iff (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool) :
    hitTest t p accept = none ↔ ∀ n ∈ paintOrder t, ¬n.Eligible accept p := by
  simp [hitTest, frontToBack_eq, accepts_iff]

/-- There is one target for each node, and its ancestors are levels of the tree. -/
theorem paintOrder_depth (t : LaidOut μ lim) (as : List (LaidOut μ lim)) :
    (paintOrder t as).length = Nested.nodes t ∧
      ∀ n ∈ paintOrder t as, n.ancestors.length + Nested.depth n.node ≤ as.length + Nested.depth t := by
  constructor
  · induction t using Nested.induct generalizing as with | step t ih =>
    rw [paintOrder,List.length_cons,List.length_flatMap,Nested.nodes_eq]
    have each : (t.children.attach.toList.map fun c => (paintOrder c.val (t :: as)).length) =
        (Nested.kids t).map Nested.nodes := by
      rw [show (Nested.kids t).map Nested.nodes =
        t.children.attach.toList.map (fun c => Nested.nodes c.val) by simp [Nested.kids]]
      exact List.map_congr_left fun c _ => ih c.val (Array.mem_toList_iff.mpr c.property) _
    rw [each]
    omega
  · induction t using Nested.induct generalizing as with | step t ih =>
    intro n mem
    rw [paintOrder] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_refl _
    · obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp mem
      have kid : c.val ∈ Nested.kids t := Array.mem_toList_iff.mpr c.property
      have := ih c.val kid (t :: as) n mem
      have := Nested.depth_kid kid
      simp only [List.length_cons] at *
      omega

end HitTarget

/-! ## Where the handlers of a target come from (review/PLAN.md §4b.inv) -/

/-- The view and all views around it have handlers with this property. -/
def HitTarget.Every (P : Handlers μ → Prop) (t : HitTarget μ lim) : Prop :=
  ∀ a ∈ t.node :: t.ancestors, P a.source.handlers

/-- Every target of a tree has the handlers of the tree. -/
theorem HitTarget.Every.of_route {P : Handlers μ → Prop} {root n : LaidOut μ lim} {as : List (LaidOut μ lim)}
    (from_ : root.Every P) (r : Route root n as) : HitTarget.Every P ⟨n,as⟩ := by
  have go : Nested.Part root n ∧ HitTarget.Every P ⟨n,as⟩ := by
    induction r with
    | self => exact ⟨.self,List.forall_mem_singleton.mpr from_.own.own⟩
    | child _ mem ih =>
      have part := ih.1.kid (Array.mem_toList_iff.mpr mem)
      exact ⟨part,List.forall_mem_cons.mpr ⟨(from_ _ part).own,ih.2⟩⟩
  exact go.2

theorem HitTarget.Every.of_mem {P : Handlers μ → Prop} {root : LaidOut μ lim} (from_ : root.Every P)
    {t : HitTarget μ lim} (mem : t ∈ frontToBack root) : t.Every P := by
  rw [frontToBack_eq,List.mem_reverse] at mem
  exact .of_route from_ (route_of_mem root root [] t mem .self)

/-- Every target of a tree has a nature of the tree. -/
theorem HitTarget.nature_of_mem {R : Nature μ → Prop} {root : LaidOut μ lim} (from_ : root.Each R)
    {t : HitTarget μ lim} (mem : t ∈ frontToBack root) : R t.node.source.nature := by
  rw [frontToBack_eq,List.mem_reverse] at mem
  have go {n : LaidOut μ lim} {as : List (LaidOut μ lim)} (r : Route root n as) : Nested.Part root n := by
    induction r with
    | self => exact .self
    | child _ mem ih => exact ih.kid (Array.mem_toList_iff.mpr mem)
  exact (from_ _ (go (route_of_mem root root [] t mem .self))).own

/-! ## A private text hits nothing (review/PLAN.md §4b) -/

/-- A view with those around it, with the private texts changed by `g`. -/
def HitTarget.cover (g : String → String) (n : HitTarget μ lim) : HitTarget μ lim :=
  ⟨n.node.cover g,n.ancestors.map (LaidOut.cover g)⟩

private theorem HitTarget.paintOrder_cover (g : String → String) (t : LaidOut μ lim)
    (above : List (LaidOut μ lim)) :
    paintOrder (t.cover g) (above.map (LaidOut.cover g)) = (paintOrder t above).map (HitTarget.cover g) := by
  induction t using Nested.induct generalizing above with | step t ih =>
  have walk (x : LaidOut μ lim) (as : List (LaidOut μ lim)) : paintOrder x as =
      ⟨x,as⟩ :: x.children.toList.flatMap fun c => paintOrder c (x :: as) := by
    have plain : x.children.toList = x.children.attach.toList.map Subtype.val := by simp
    rw [paintOrder,plain,List.flatMap_map]
  rw [walk,walk t,LaidOut.cover_children,Array.toList_map,List.flatMap_map,List.map_cons,List.map_flatMap]
  refine congrArg (HitTarget.cover g ⟨t,above⟩ :: ·) ?_
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun c m => ih c m (t :: above))

/-- The targets of a covered tree are the covered targets, from front to back. -/
theorem HitTarget.frontToBack_cover (g : String → String) (t : LaidOut μ lim) :
    frontToBack (t.cover g) = (frontToBack t).map (HitTarget.cover g) := by
  rw [frontToBack_eq,frontToBack_eq,List.map_reverse]
  exact congrArg _ (paintOrder_cover g t [])

theorem HitTarget.accepts_cover (g : String → String) (accept : Retained μ → Bool)
    (blind : ∀ r, accept (r.cover g) = accept r) (p : Point) (n : HitTarget μ lim) :
    (n.cover g).accepts accept p = n.accepts accept p := by
  have one : (allows p ∘ LaidOut.cover g : LaidOut μ lim → Bool) = allows p := funext fun t => by
    simp only [Function.comp_apply,allows,LaidOut.cover_style,LaidOut.cover_source,Retained.cover_props,
      LaidOut.cover_box,LaidOut.cover_frame,LaidOut.cover_clip]
  simp only [accepts,HitTarget.cover,LaidOut.cover_source,blind,LaidOut.cover_frame,List.all_map,one,
    show allows p (n.node.cover g) = allows p n.node from congrFun one n.node]

/-- The pointer meets the same view, whatever its private text is. -/
theorem hitTest_cover (g : String → String) (t : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool)
    (blind : ∀ r, accept (r.cover g) = accept r) :
    hitTest (t.cover g) p accept = (hitTest t p accept).map (HitTarget.cover g) := by
  unfold hitTest
  rw [HitTarget.frontToBack_cover,List.find?_map]
  exact congrArg (fun q => ((HitTarget.frontToBack t).find? q).map (HitTarget.cover g))
    (funext (HitTarget.accepts_cover g accept blind p))

end LeanGtk

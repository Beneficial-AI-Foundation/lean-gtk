import LeanGtk.Event.Grab

/-! # The pointer shape that a presented tree asks for (Plan.md §4.6 H-1/H-4, §4.7 V-5, §5.4)

A view that names a shape takes part in the hit test for the shape only. It gets no other input by
that, so naming a shape never takes a click or a hover from another view. From the front view that is
hit, the question goes outwards until a view answers it. Coordinates are those of the hit test: the
presented frames, after layout, scrolling, displacement and animation.
-/

namespace LeanGtk

/-- Every target of the front-to-back order stands with its own ancestry in the tree. -/
theorem HitTarget.route_mem {μ : Type} {lim : Limits} {root : LaidOut μ lim} {n : HitTarget μ lim}
    (h : n ∈ HitTarget.frontToBack root) : HitTarget.Route root n.node n.ancestors := by
  have go (t : LaidOut μ lim) (as : List (LaidOut μ lim)) (r : HitTarget.Route root t as)
      (h : n ∈ HitTarget.paintOrder t as) : HitTarget.Route root n.node n.ancestors := by
    induction size : sizeOf t using Nat.strongRecOn generalizing t as with
    | ind k ih =>
      rw [HitTarget.paintOrder,List.mem_cons] at h
      rcases h with rfl | h
      · exact r
      · obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp h
        refine ih (sizeOf c.val) ?_ c.val (t :: as) (.child r c.property) mem rfl
        have small := Array.sizeOf_lt_of_mem c.property
        cases t
        simp only [LaidOut.mk.sizeOf_spec] at size small ⊢
        omega
  exact go root [] .self (by simpa [HitTarget.frontToBack_eq] using h)

namespace Pointing

variable {μ : Type} {lim : Limits}

/-- The view itself says something about the pointer. It can still have no answer at some places. -/
def names (r : Retained μ) : Bool := r.props.pointer.isSome

/-- Some view of this tree says something about the pointer. -/
def anywhere (t : LaidOut μ lim) : Bool :=
  names t.source || t.children.attach.any fun c => anywhere c.val
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- The answer of this view alone at a place of the window. It is asked with the place relative to its
frame, as `EventDispatch.adjustPoint` does for a pointer handler. -/
def ask (t : LaidOut μ lim) (p : Point) : Option PointerShape :=
  t.source.props.pointer.bind (· (p - t.origin))

/-- The view is visible and enabled, together with all views around it. -/
def able (t : LaidOut μ lim) : Bool :=
  !t.style.hidden && !t.style.disabled &&
    !t.source.props.hidden && !t.source.props.disabled && t.source.props.opacity != 0

/-- Views that take part in the hit test for the shape: those that take input, which cover what lies
behind them, and those that name a shape. -/
def accept (input : Retained μ → Bool) (r : Retained μ) : Bool := input r || names r

/-- The innermost answer at `p` among the front view there and the views around it. A view around it
is only asked if the pointer is inside its frame. -/
def over (input : Retained μ → Bool) (root : LaidOut μ lim) (p : Point) : Option PointerShape :=
  (hitTest root p (accept input)).bind fun n =>
    (n.node :: n.ancestors).findSome? fun t => if t.frame.contains p then ask t p else none

/-- The innermost answer among the view that holds a grab and the views around it, wherever the
pointer is. -/
def held (n : HitTarget μ lim) (p : Point) : Option PointerShape :=
  (n.node :: n.ancestors).findSome? fun t => if able t then ask t p else none

private theorem allows_able {t : LaidOut μ lim} {p : Point} (h : HitTarget.Allows t p) :
    able t = true := by
  obtain ⟨a,b,c,d,e,_⟩ := h
  simp [able,a,b,c,d,e]

/-- An answer comes from an available view of the presented tree that a hit test for the named shapes
reaches at this place. -/
theorem over_source (input : Retained μ → Bool) (root : LaidOut μ lim) (p : Point) (x : PointerShape)
    (h : over input root p = some x) :
    ∃ n : HitTarget μ lim, HitTarget.Route root n.node n.ancestors ∧ n.Eligible names p ∧
      able n.node = true ∧ ask n.node p = some x := by
  obtain ⟨top,hit,found⟩ := Option.bind_eq_some_iff.mp h
  have route := HitTarget.route _ _ _ _ hit
  obtain ⟨accepted,inside,allowed,above⟩ := ((HitTarget.hit_iff _ _ _ _).mp hit).1
  have all : ∀ a ∈ top.node :: top.ancestors, HitTarget.Allows a p :=
    List.forall_mem_cons.mpr ⟨allowed,above⟩
  clear hit h above allowed accepted inside
  obtain ⟨node,as⟩ := top
  dsimp only at *
  induction route with
  | self =>
    simp only [List.findSome?_cons,List.findSome?_nil] at found
    split at found
    · rename_i y eq
      cases found
      split at eq
      · rename_i inside
        refine ⟨⟨root,[]⟩,.self,⟨?_,inside,all _ List.mem_cons_self,by simp⟩,
          allows_able (all _ List.mem_cons_self),eq⟩
        obtain ⟨f,hf,_⟩ := Option.bind_eq_some_iff.mp eq
        simp [names,hf]
      · contradiction
    · contradiction
  | @child a b as r mem ih =>
    rw [List.findSome?_cons] at found
    split at found
    · rename_i y eq
      cases found
      split at eq
      · rename_i inside
        refine ⟨⟨b,a :: as⟩,.child r mem,⟨?_,inside,all _ List.mem_cons_self,
          fun t ht => all t (List.mem_cons_of_mem _ ht)⟩,allows_able (all _ List.mem_cons_self),eq⟩
        obtain ⟨f,hf,_⟩ := Option.bind_eq_some_iff.mp eq
        simp [names,hf]
      · contradiction
    · exact ih found fun t ht => all t (List.mem_cons_of_mem _ ht)

/-- During a grab the answer comes from an available view on the path of its owner. -/
theorem held_source (n : HitTarget μ lim) (p : Point) (x : PointerShape) (h : held n p = some x) :
    ∃ t ∈ n.node :: n.ancestors, able t = true ∧ ask t p = some x := by
  obtain ⟨t,mem,eq⟩ := List.exists_of_findSome?_eq_some h
  split at eq
  · exact ⟨t,mem,by assumption,eq⟩
  · contradiction

private theorem anywhere_child {t c : LaidOut μ lim} (none : anywhere t = false)
    (mem : c ∈ t.children) : anywhere c = false := by
  rw [anywhere] at none
  simp only [Bool.or_eq_false_iff,Array.any_eq_false'] at none
  simpa using none.2 ⟨c,mem⟩ (Array.mem_attach ..)

private theorem anywhere_self {t : LaidOut μ lim} (none : anywhere t = false) :
    t.source.props.pointer = Option.none := by
  rw [anywhere] at none
  simpa [names] using (Bool.or_eq_false_iff.mp none).1

/-- In a tree without any answer no path has one. -/
theorem route_silent {root node : LaidOut μ lim} {as : List (LaidOut μ lim)}
    (r : HitTarget.Route root node as) (none : anywhere root = false) (p : Point) :
    ∀ t ∈ node :: as, ask t p = Option.none := by
  have quiet : ∀ t ∈ node :: as, anywhere t = false := by
    induction r with
    | self => simpa using none
    | child _ mem ih =>
      exact List.forall_mem_cons.mpr ⟨anywhere_child (ih _ List.mem_cons_self) mem,ih⟩
  intro t mem
  simp [ask,anywhere_self (quiet t mem)]

/-- A tree in which no view names a shape needs no hit test for one. -/
theorem over_silent (input : Retained μ → Bool) (root : LaidOut μ lim) (p : Point)
    (none : anywhere root = false) : over input root p = Option.none := by
  unfold over
  cases hit : hitTest root p (accept input) with
  | none => rfl
  | some n =>
    refine List.findSome?_eq_none_iff.mpr fun t mem => ?_
    rw [route_silent (HitTarget.route _ _ _ _ hit) none p t mem]
    split <;> rfl

/-- The same during a grab whose owner is in the tree. -/
theorem held_silent {root : LaidOut μ lim} {n : HitTarget μ lim}
    (r : HitTarget.Route root n.node n.ancestors) (p : Point) (none : anywhere root = false) :
    held n p = Option.none := by
  refine List.findSome?_eq_none_iff.mpr fun t mem => ?_
  rw [route_silent r none p t mem]
  split <;> rfl

private theorem answers_cover (g : String → String) (n : HitTarget μ lim) (q : LaidOut μ lim → Option PointerShape)
    (same : ∀ t, q (t.cover g) = q t) :
    ((n.cover g).node :: (n.cover g).ancestors).findSome? q = (n.node :: n.ancestors).findSome? q := by
  rw [show (n.cover g).node :: (n.cover g).ancestors = (n.node :: n.ancestors).map (LaidOut.cover g) from rfl,
    List.findSome?_map]
  exact congrArg (List.findSome? · _) (funext same)

private theorem ask_cover (g : String → String) (t : LaidOut μ lim) (p : Point) : ask (t.cover g) p = ask t p := by
  simp only [ask,LaidOut.cover_source,Retained.cover_props,LaidOut.cover_origin]

/-- The shape of the pointer does not depend on a private text (review/PLAN.md §4b). -/
theorem over_cover (g : String → String) (input : Retained μ → Bool)
    (blind : ∀ r, input (r.cover g) = input r) (root : LaidOut μ lim) (p : Point) :
    over input (root.cover g) p = over input root p := by
  unfold over
  rw [hitTest_cover g root p _ fun r => by simp only [accept,blind,names,Retained.cover_props]]
  cases hitTest root p (accept input) with
  | none => rfl
  | some n =>
    exact answers_cover g n (fun t => if t.frame.contains p then ask t p else none) fun t => by
      simp only [LaidOut.cover_frame,ask_cover]

theorem held_cover (g : String → String) (n : HitTarget μ lim) (p : Point) : held (n.cover g) p = held n p :=
  answers_cover g n (fun t => if able t then ask t p else none) fun t => by
    have same : able (t.cover g) = able t := by
      simp only [able,LaidOut.cover_style,LaidOut.cover_source,Retained.cover_props]
    simp only [same,ask_cover]

/-- Whether a view names a shape does not depend on it either. -/
theorem anywhere_cover (g : String → String) (t : LaidOut μ lim) : anywhere (t.cover g) = anywhere t := by
  induction t using Nested.induct with | step t ih =>
  have walk (t : LaidOut μ lim) : anywhere t = (names t.source || t.children.toList.any anywhere) := by
    have plain : t.children.toList = t.children.attach.toList.map Subtype.val := by simp
    rw [anywhere,plain,List.any_map,← Array.any_toList]
    rfl
  rw [walk,walk t,LaidOut.cover_children,Array.toList_map,List.any_map,LaidOut.cover_source]
  simp only [names,Retained.cover_props]
  refine congrArg (_ || ·) ?_
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  constructor <;> rintro ⟨c,m,yes⟩ <;> refine ⟨c,m,?_⟩
  · exact (ih c m).symm.trans yes
  · exact (ih c m).trans yes

end Pointing
end LeanGtk

import LeanGtk.Graphics.Spares
import LeanGtk.Tree.Node

/-! # The painted tree and what lies on top of a view in it (Plan.md §4.3 R-1, §4.6 H-8)

`PaintedTree` is what a window draws. `Composition` is the whole picture of a window with its parts still apart: the
painted views, the drawings of views that have left, and the bars of a full screen. `Composition.tree` is what is really
drawn, and `Composition.shows` says of a view that all of it can be seen: it and everything around it is opaque, and
nothing that is painted later touches its frame. Both read the same data, so nothing is painted that the
check does not know.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk

/-- Paint in document order with a cached device extent and group opacity. -/
structure PaintNode where
  id : NodeId
  frame : IRect
  clips : Bool
  extent : IRect
  own : List DisplayList
  opacity : UInt8
  children : Array PaintNode

/-- A subtree in its actual device-space context. -/
structure PaintedTree where
  root : PaintNode
  ancestor : Option IRect

namespace PaintedTree

/-- Restrict the extent by both clipping ancestors and the current clipping frame. -/
def visualBounds (t : PaintedTree) : IRect :=
  let r := if t.root.clips then t.root.extent ∩ t.root.frame else t.root.extent
  match t.ancestor with
  | none => r
  | some a => r ∩ a

/-- Inspect the paint of one subtree using the same path as layout. -/
def locate (t : PaintedTree) : List Nat → Option PaintedTree
  | [] => some t
  | i :: rest => t.root.children[i]?.bind fun c =>
      locate ⟨c, some t.visualBounds⟩ rest

/-- Apply partial opacity once, after drawing the node and its children. -/
def group (a : UInt8) (ds : List DisplayList) : DisplayList :=
  if a == 255 then .container ds else .opacityGroup a (.container ds)

private def compile (n : PaintNode) (ancestor : Option IRect) : DisplayList :=
  let bounds := visualBounds ⟨n,ancestor⟩
  let children := n.children.attach.map fun c => compile c.val (some bounds)
  .clip (.rect bounds) (group n.opacity (n.own ++ children.toList))
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

/-- Actual drawing commands, including the root's device clip. -/
def displayList (t : PaintedTree) : DisplayList := compile t.root t.ancestor

/-- The children embedded in the list use the same context as subtree lookup. -/
theorem displayList_eq (t : PaintedTree) :
    t.displayList = .clip (.rect t.visualBounds) (group t.root.opacity (t.root.own ++
      t.root.children.toList.map fun c => displayList ⟨c, some t.visualBounds⟩)) := by
  rw [displayList, compile]
  simp [displayList]

/-- A clipping frame bounds its own paint and all of its descendants. -/
theorem inside_frame (t : PaintedTree) (h : t.root.clips) :
    t.visualBounds ⊆ t.root.frame := by
  intro p hp
  simp only [visualBounds, h, ↓reduceIte] at hp
  cases ha : t.ancestor <;> simp only [ha, GRect.contains_inter] at hp
  · exact hp.2
  · exact hp.1.2

/-- An inherited clip is never expanded. -/
theorem inside_ancestor (t : PaintedTree) (a : IRect) (h : t.ancestor = some a) :
    t.visualBounds ⊆ a := by
  intro p hp
  simp only [visualBounds, h, GRect.contains_inter] at hp
  exact hp.2

/-- Any path from a clipping ancestor remains confined to its visual extent. -/
theorem inside (t u : PaintedTree) (path : List Nat) (h : t.locate path = some u) :
    u.visualBounds ⊆ t.visualBounds := by
  induction path generalizing t with
  | nil =>
    simp [locate] at h
    subst u
    exact fun _ hp => hp
  | cons i path ih =>
    rw [locate, Option.bind_eq_some_iff] at h
    obtain ⟨c, _, hc⟩ := h
    exact fun p hp => inside_ancestor ⟨c, some t.visualBounds⟩ _ rfl p (ih _ hc p hp)

/-- A changed pixel in the emitted list must be in the computed visual bounds. -/
theorem contains_ink (t : PaintedTree) (p : Px) (dst : Rgba)
    (h : ⟦t.displayList⟧ p dst ≠ dst) : t.visualBounds.contains ⟨p.1,p.2⟩ := by
  rw [displayList, compile, DisplayList.denote_clip_rect] at h
  split at h
  · next hc => exact hc
  · contradiction


/-- Nothing of this tree is painted in the area. -/
def spares (r : IRect) (t : PaintedTree) : Bool :=
  decide (r ∩ t.visualBounds).IsEmpty || t.displayList.spares Aff.id r

/-- A tree that spares an area leaves its pixels alone. -/
theorem spares_pixel {r : IRect} {t : PaintedTree} (ok : t.spares r = true) {p : Px} (inside : r.contains ⟨p.1,p.2⟩)
    (dst : Rgba) : ⟦t.displayList⟧ p dst = dst := by
  simp only [spares,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with none | ok
  · refine Decidable.byContradiction fun changed => (GRect.isEmpty_iff _).mp none ⟨p.1,p.2⟩ ?_
    exact (GRect.contains_inter ..).mpr ⟨inside,t.contains_ink p dst changed⟩
  · exact DisplayList.spares_pixel ok inside dst

/-- The first of these that has an answer, with those after it. -/
private def first {α β : Type} (f : α → Option β) : List α → Option (β × List α)
  | [] => none
  | a :: as => match f a with
    | some b => some (b,as)
    | none => first f as

private theorem first_some {α β : Type} {f : α → Option β} {xs : List α} {b : β} {rest : List α}
    (h : first f xs = some (b,rest)) : ∃ front a, xs = front ++ a :: rest ∧ f a = some b := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    unfold first at h
    split at h
    · next eq => cases h; exact ⟨[],a,rfl,eq⟩
    · obtain ⟨front,x,rfl,eq⟩ := ih h
      exact ⟨a :: front,x,rfl,eq⟩

/-- The view with this identity, and the views that are painted after it and are not inside it, in order. There is no
answer if the view or one around it is not fully opaque, or moves because it has just come. -/
private def seek (moving : NodeId → Bool) (id : NodeId) (n : PaintNode) (ancestor : Option IRect) :
    Option (PaintedTree × List PaintedTree) :=
  if n.opacity != 255 || moving n.id then none
  else if n.id == id then some (⟨n,ancestor⟩,[])
  else
    let bounds := visualBounds ⟨n,ancestor⟩
    (first (fun c => seek moving id c.val (some bounds)) n.children.attach.toList).map fun ((t,later),rest) =>
      (t,later ++ rest.map fun c => ⟨c.val,some bounds⟩)
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

/-- What is painted after the view at this path and is not inside it, in order: the later views beside it, then the later
views beside the one around it, and so on. -/
def after (t : PaintedTree) : List Nat → List PaintedTree
  | [] => []
  | i :: path => match t.root.children[i]? with
    | none => []
    | some c => after ⟨c,some t.visualBounds⟩ path ++
        (t.root.children.toList.drop (i+1)).map fun c => ⟨c,some t.visualBounds⟩

private theorem seek_draws (moving : NodeId → Bool) (id : NodeId) (n : PaintNode) (ancestor : Option IRect)
    (t : PaintedTree) (later : List PaintedTree) (h : seek moving id n ancestor = some (t,later)) :
    moving id = false ∧ t.root.id = id ∧ t.root.opacity = 255 ∧
      (∃ path, locate ⟨n,ancestor⟩ path = some t ∧ after ⟨n,ancestor⟩ path = later) ∧
      ∀ (p : Px) (dst : Rgba), t.visualBounds.contains ⟨p.1,p.2⟩ →
        ∃ c, ⟦(PaintedTree.mk n ancestor).displayList⟧ p dst =
          ⟦.container (later.map displayList)⟧ p (⟦t.displayList⟧ p c) := by
  rw [seek] at h
  split at h
  · cases h
  next solid =>
  simp only [Bool.or_eq_true,bne_iff_ne,not_or,Decidable.not_not] at solid
  split at h
  · next own =>
    cases h
    have same : n.id = id := by simpa using own
    exact ⟨by rw [← same]; simpa using solid.2,same,solid.1,⟨[],rfl,rfl⟩,fun p dst _ => ⟨dst,by simp⟩⟩
  dsimp only at h
  obtain ⟨⟨⟨u,inner⟩,rest⟩,found,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  obtain ⟨front,c,split_,here⟩ := first_some found
  have smaller : sizeOf c.val < sizeOf n := by
    have h := Array.sizeOf_lt_of_mem c.property
    cases n
    simp at h ⊢
    omega
  obtain ⟨still,name,opaque_,⟨path,at_,rest_⟩,draws⟩ := seek_draws moving id c.val _ u inner here
  have kids : n.children.toList = front.map (·.val) ++ c.val :: rest.map (·.val) := by
    have := congrArg (List.map Subtype.val) split_
    simpa using this
  have place : n.children[front.length]? = some c.val := by
    rw [← Array.getElem?_toList,kids]
    simp
  have whole : locate ⟨n,ancestor⟩ (front.length :: path) = some u := by
    rw [locate]
    simp only [place,Option.bind_some]
    exact at_
  have follow : after ⟨n,ancestor⟩ (front.length :: path) =
      inner ++ rest.map fun c => ⟨c.val,some (visualBounds ⟨n,ancestor⟩)⟩ := by
    rw [after]
    have tail : n.children.toList.drop (front.length+1) = rest.map (·.val) := by
      rw [kids,List.append_cons]
      exact List.drop_left' (by simp)
    simp only [place,rest_,tail,List.map_map,Function.comp_def]
  refine ⟨still,name,opaque_,⟨_,whole,follow⟩,fun p dst inside => ?_⟩
  have bound := (PaintedTree.mk n ancestor).inside u _ whole ⟨p.1,p.2⟩ inside
  rw [displayList_eq,DisplayList.denote_clip_rect,ite_eq_left bound]
  simp only [group,solid.1,beq_self_eq_true,↓reduceIte,kids,List.map_append,List.map_cons,List.map_map]
  rw [← List.append_assoc,DisplayList.denote_append,DisplayList.denote_cons]
  obtain ⟨b,eq⟩ := draws p (⟦.container (n.own ++ front.map ((fun c => displayList ⟨c,some (visualBounds ⟨n,ancestor⟩)⟩) ∘
    fun x => x.val))⟧ p dst) inside
  exact ⟨b,by rw [eq,DisplayList.denote_append]; rfl⟩
termination_by sizeOf n

end PaintedTree

/-- The picture of a window with its parts still apart. -/
structure Composition where
  /-- The views of the window. A view that is just coming, with everything in it, is one drawing under its own name. -/
  live : PaintedTree
  /-- The views that are just coming. -/
  moving : NodeId → Bool := fun _ => false
  /-- What is painted over all views, from the back to the front: the views that leave, then the bars of a full screen. -/
  over : List DisplayList := []
  /-- The part of the window where views are painted. -/
  canvas : IRect

namespace Composition

/-- What is drawn. -/
def tree (v : Composition) : PaintedTree :=
  if v.over.isEmpty then v.live else
    {root := {v.live.root with
      opacity := 255,clips := false,extent := v.canvas
      own := v.live.displayList :: v.over,children := #[]},ancestor := some v.canvas}

/-- What can be seen of the frame of a view, in pixels. -/
def area (v : Composition) (t : PaintedTree) : IRect := v.canvas ∩ (t.visualBounds ∩ t.root.frame)

/-- The whole visible frame of this view can be seen: the view and all around it is opaque and in its place, and
nothing that is painted later touches the frame. What is inside the view belongs to it. -/
def shows (v : Composition) (id : NodeId) : Bool :=
  (PaintedTree.seek v.moving id v.live.root v.live.ancestor).any fun (t,later) =>
    let r := v.area t
    later.all (·.spares r) && v.over.all (·.spares Aff.id r)

/-- What is painted after the view at this path and is not inside it: later views, then what lies over all views. -/
def after (v : Composition) (path : List Nat) : List DisplayList :=
  (v.live.after path).map PaintedTree.displayList ++ v.over

/-- In this drawing nothing lies over the view: at every pixel of its visible frame, what is painted after the view
changes no colour, also where the view itself paints nothing. So the colour is what the view paints there over some
ground. The view and everything around it is opaque, and the view is not just coming. -/
def Bare (v : Composition) (d : DisplayList) (id : NodeId) : Prop :=
  v.moving id = false ∧ ∃ path t, v.live.locate path = some t ∧ t.root.id = id ∧ t.root.opacity = 255 ∧
    ∀ p : Px, (v.area t).contains ⟨p.1,p.2⟩ →
      (∀ dst, ⟦.container (v.after path)⟧ p dst = dst) ∧ ∀ dst, ∃ c, ⟦d⟧ p dst = ⟦t.displayList⟧ p c

private theorem over_pixel {ds : List DisplayList} {r : IRect} (ok : ds.all (·.spares Aff.id r) = true) {p : Px}
    (inside : r.contains ⟨p.1,p.2⟩) (dst : Rgba) : ⟦.container ds⟧ p dst = dst := by
  induction ds with
  | nil => exact DisplayList.denote_empty ..
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [DisplayList.denote_cons,DisplayList.spares_pixel ok.1 inside,ih ok.2]

private theorem later_pixel {ts : List PaintedTree} {r : IRect} (ok : ts.all (·.spares r) = true) {p : Px}
    (inside : r.contains ⟨p.1,p.2⟩) (dst : Rgba) : ⟦.container (ts.map PaintedTree.displayList)⟧ p dst = dst := by
  induction ts with
  | nil => exact DisplayList.denote_empty ..
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,DisplayList.denote_cons,PaintedTree.spares_pixel ok.1 inside,ih ok.2]

/-- The drawing of the views and of everything over them, before a clip. -/
theorem shows_draws {v : Composition} {id : NodeId} (ok : v.shows id = true) :
    v.Bare (.container (v.live.displayList :: v.over)) id := by
  unfold shows at ok
  obtain ⟨⟨t,later⟩,found,ok⟩ := (Option.any_eq_true ..).mp ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨still,name,solid,⟨path,at_,rest⟩,draws⟩ := PaintedTree.seek_draws _ _ _ _ _ _ found
  refine ⟨still,path,t,at_,name,solid,fun p inside => ⟨fun dst => ?_,fun dst => ?_⟩⟩
  · rw [after,rest,DisplayList.denote_append,over_pixel ok.2 inside]
    exact later_pixel ok.1 inside dst
  have bound := ((GRect.contains_inter ..).mp ((GRect.contains_inter ..).mp inside).2).1
  obtain ⟨c,eq⟩ := draws p dst bound
  refine ⟨c,?_⟩
  rw [DisplayList.denote_cons,over_pixel ok.2 inside]
  exact eq.trans (later_pixel ok.1 inside _)

/-- On its canvas the picture is the views and then everything over them. -/
theorem tree_pixel (v : Composition) {p : Px} (here : v.canvas.contains ⟨p.1,p.2⟩) (dst : Rgba) :
    ⟦v.tree.displayList⟧ p dst = ⟦.container (v.live.displayList :: v.over)⟧ p dst := by
  unfold tree
  split
  · next none => rw [List.isEmpty_iff.mp none,DisplayList.denote_cons,DisplayList.denote_empty]
  · rw [PaintedTree.displayList_eq,DisplayList.denote_clip_rect]
    simp [PaintedTree.visualBounds,PaintedTree.group,GRect.contains_inter,here]

/-- Nothing lies over a view that the picture shows. -/
theorem shows_bare {v : Composition} {id : NodeId} (ok : v.shows id = true) : v.Bare v.tree.displayList id := by
  obtain ⟨still,path,t,at_,name,solid,draws⟩ := shows_draws ok
  refine ⟨still,path,t,at_,name,solid,fun p inside => ⟨(draws p inside).1,fun dst => ?_⟩⟩
  obtain ⟨c,eq⟩ := (draws p inside).2 dst
  exact ⟨c,(v.tree_pixel ((GRect.contains_inter ..).mp inside).1 dst).trans eq⟩

end Composition
end LeanGtk

import LeanGtk.Layout.Grid
import LeanGtk.Layout.Frame
import LeanGtk.Layout.Overlay
import LeanGtk.Layout.Lawful

/-!
# Structural right-to-left reflection (Plan.md §4.5 L-7)

Reflect every local x origin in its parent's width. Preserve child order, y positions,
baseline, flags and all intrinsic summaries. The mirrored rule consumes mirrored
children. Its original callbacks see their original coordinate system, even if a
custom guide reads descendant positions. These rules run through the ordinary layout
driver. This reference transformation can revisit descendant geometry at ancestors.

Selecting the native RTL environment directly is a different operation for user
callbacks which branch on direction or inspect physical coordinates.
-/

namespace LeanGtk

/-- Reflect the origin of a child in the parent width. -/
def mirrorOrigin (width childWidth : Len) (p : Point) : Point :=
  ⟨width - childWidth - p.x,p.y⟩

/-- Reflect the complete tree of frames, in each parent's own coordinate system. -/
def mirrorFrames (b : Box) : Box :=
  {b with children := b.children.attach.map fun p =>
    ⟨mirrorOrigin b.w p.val.box.w p.val.origin, mirrorFrames p.val.box⟩}
termination_by sizeOf b
decreasing_by
  have h := Array.sizeOf_lt_of_mem p.property
  cases b
  rcases p with ⟨⟨origin,child⟩,hc⟩
  simp at *
  omega

/-- Mirror both parts of a placed child. -/
def Placed.mirrored (width : Len) (p : Placed Box) : Placed Box :=
  ⟨mirrorOrigin width p.box.w p.origin, mirrorFrames p.box⟩

/-- Child positions reflect without reversing paint order. -/
theorem mirrorFrames_children (b : Box) :
    (mirrorFrames b).children = b.children.map (Placed.mirrored b.w) := by
  rw [mirrorFrames]
  simp [Placed.mirrored]

/-- Reflection preserves the measured size. -/
@[simp] theorem mirrorFrames_size (b : Box) : (mirrorFrames b).size = b.size := by rw [mirrorFrames]

/-- Reflection preserves the baseline. -/
@[simp] theorem mirrorFrames_baseline (b : Box) :
    (mirrorFrames b).baseline = b.baseline := by rw [mirrorFrames]

/-- Reflection preserves clipping. -/
@[simp] theorem mirrorFrames_clip (b : Box) : (mirrorFrames b).clip = b.clip := by rw [mirrorFrames]

/-- Reflection preserves overflow diagnostics at the box. -/
@[simp] theorem mirrorFrames_overflow (b : Box) :
    (mirrorFrames b).overflow = b.overflow := by rw [mirrorFrames]

/-- Horizontal reflection preserves a separately sampled viewport position. -/
@[simp] theorem mirrorFrames_scrollPosition (b : Box) :
    (mirrorFrames b).scrollPosition = b.scrollPosition := by rw [mirrorFrames]

/-- Reflecting twice returns the original logical origin, including for overflows. -/
@[simp] theorem mirrorOrigin_twice (w v : Len) (p : Point) :
    mirrorOrigin w v (mirrorOrigin w v p) = p := by
  cases p
  simp only [mirrorOrigin,GPoint.mk.injEq,and_true]
  coord_omega Len

/-- Reflection is an involution on full box trees. -/
@[simp] theorem mirrorFrames_twice (b : Box) : mirrorFrames (mirrorFrames b) = b := by
  have children : (mirrorFrames (mirrorFrames b)).children = b.children := by
    rw [mirrorFrames_children,mirrorFrames_children,Array.map_map]
    apply Array.ext
    · simp
    intro i hi hj
    have ih := mirrorFrames_twice b.children[i].box
    simp [Function.comp_def,Placed.mirrored,Box.w,ih]
  rw [mirrorFrames]
  rw [mirrorFrames] at children
  dsimp only at children
  simp only [children,mirrorFrames_size,mirrorFrames_baseline,mirrorFrames_clip,
    mirrorFrames_overflow,mirrorFrames_scrollPosition]
  cases b; rfl
termination_by sizeOf b
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hj)
  have aux (p : Placed Box) : sizeOf p.box < sizeOf p := by cases p; simp; omega
  have := aux b.children[i]
  cases b
  simp only [Box.mk.sizeOf_spec] at *
  omega

/-- Mirroring a valid child in the local parent bounds keeps it inside. -/
theorem Placed.fits_mirrored (b : Box) (p : Placed Box) (h : p.Fits b.bounds) :
    (Placed.mirrored b.w p).Fits (mirrorFrames b).bounds := by
  have hz : Coord.key (0 : Len) = 0 := rfl
  simp only [Fits,frame,mirrored,mirrorOrigin,GRect.ofOriginSize,GRect.IsEmpty,Box.bounds,
    Box.w,Box.h,mirrorFrames_size] at h ⊢
  coord_omega Len

/-- Reflect a plan's local placements with unchanged proposals. Transform the
incoming children back to the callback's coordinates before evaluating it. -/
def LayoutPlan.mirrored (p : LayoutPlan) : LayoutPlan :=
  ⟨p.proposals,fun bs => mirrorFrames (p.finish (bs.map mirrorFrames))⟩

/-- Each child is measured once, with the original proposal, and returned in order. -/
theorem LayoutPlan.mirrored_sound {p : LayoutPlan} {xs : Array Intrinsics} {c : Constraints}
    (h : p.Sound xs c) : p.mirrored.Sound xs c := by
  constructor
  · intro bs
    simp only [mirrored,mirrorFrames_size]
    exact h.size_within _
  · intro bs q hq
    simp only [mirrored,mirrorFrames_children] at hq
    obtain ⟨u,hu,rfl⟩ := Array.mem_map.mp hq
    rcases h.children_inside _ _ hu with hi|ho
    · exact .inl (Placed.fits_mirrored _ _ hi)
    · exact .inr (by simp [mirrored,ho])
  · refine ⟨h.each_child_once.1,?_⟩
    intro bs
    have he := congrArg (Array.map mirrorFrames) (h.each_child_once.2 (bs.map mirrorFrames))
    simp only [Array.map_map,Function.comp_def,mirrorFrames_twice] at he
    rw [mirrored,mirrorFrames_children,Array.map_map]
    simpa [Function.comp_def,Placed.mirrored] using he

/-- Transform one actual driver rule, retaining its intrinsic callback. -/
def LayoutRule.mirrored (r : LayoutRule) : LayoutRule :=
  ⟨r.intrinsic,fun e xs c => (r.plan e xs c).mirrored,
    fun e xs c => LayoutPlan.mirrored_sound (r.sound e xs c)⟩

/-- Mirror all rules and all child nodes recursively. -/
def mirror (n : LayoutNode) : LayoutNode :=
  match n with
  | .mk r ns => .mk r.mirrored (ns.attach.map fun child => mirror child.val)
termination_by sizeOf n
decreasing_by have h := List.sizeOf_lt_of_mem child.property; simp; omega

/-- Two prepared layouts agree on intrinsic decisions and cost, and produce reflected
trees even if their incoming diagnostic logs differ. -/
structure PreparedLayout.Mirrors (a b : PreparedLayout) : Prop where
  summary : b.summary = a.summary
  queries : b.queries = a.queries
  run : ∀ c ds es, (b.run c es).box = mirrorFrames (a.run c ds).box ∧
    (b.run c es).calls = (a.run c ds).calls

private theorem mirror_batch {ns : List LayoutNode} (f g : LayoutNode → PreparedLayout)
    (ih : ∀ t ∈ ns, (f t).Mirrors (g t)) (cs : Array Constraints) (a b : LayoutBatch)
    (hm : b.boxes = a.boxes.map mirrorFrames) (hc : b.calls = a.calls) :
    let l := (ns.map f).foldl (LayoutBatch.step cs) a
    let r := (ns.map g).foldl (LayoutBatch.step cs) b
    r.boxes = l.boxes.map mirrorFrames ∧ r.calls = l.calls := by
  induction ns generalizing a b with
  | nil => exact ⟨hm,hc⟩
  | cons t ts tail =>
    have h := ih t (by simp)
    have run := h.run (cs[a.boxes.size]?.getD .unbounded) a.diagnostics b.diagnostics
    apply tail (fun v hv => ih v (by simp [hv]))
    · simp [LayoutBatch.step,hm,run.1]
    · simp [LayoutBatch.step,hm,hc,run.2]

/-- Compositional driver lemma. A local policy with unchanged proposals and
reflected output on reflected inputs preserves the correspondence of prepared subtrees. -/
theorem LayoutRule.prepare_mirrors {ns : List LayoutNode} (f g : LayoutNode → PreparedLayout)
    (ih : ∀ t ∈ ns, (f t).Mirrors (g t)) (r t : LayoutRule) (e u : LayoutEnv)
    (intrinsic : ∀ xs, t.intrinsic u xs = r.intrinsic e xs)
    (proposals : ∀ xs c, (t.plan u xs c).proposals = (r.plan e xs c).proposals)
    (output : ∀ xs c bs, (t.plan u xs c).finish (bs.map mirrorFrames) =
      mirrorFrames ((r.plan e xs c).finish bs)) :
    (r.prepare e (ns.map f)).Mirrors (t.prepare u (ns.map g)) := by
  have hsum : (ns.map g).map PreparedLayout.summary = (ns.map f).map PreparedLayout.summary := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun v hv => (ih v hv).summary)
  constructor
  · simp only [prepare,hsum,intrinsic]
  · suffices ∀ k, (ns.map g).foldl (fun n child => n + child.queries) k =
        (ns.map f).foldl (fun n child => n + child.queries) k from this 2
    clear hsum
    induction ns with
    | nil => intro k; rfl
    | cons x xs tail =>
      intro k
      simp only [List.map_cons,List.foldl_cons,(ih x (by simp)).queries]
      exact tail (fun v hv => ih v (by simp [hv])) _
  · intro c ds es
    let xs := ((ns.map f).map PreparedLayout.summary).toArray
    have h := mirror_batch f g ih (r.plan e xs c).proposals
      {diagnostics := ds} {diagnostics := es} (by simp) rfl
    unfold xs at h
    simp only [prepare,hsum,proposals,h.1,h.2,output,and_self]

/-- Recursive agreement of all prepared nodes through the actual driver. -/
theorem prepare_mirror (n : LayoutNode) (e : LayoutEnv) :
    (n.prepare e).Mirrors ((mirror n).prepare e) := by
  match n with
  | .mk rule ns =>
    have h := fun t (_ : t ∈ ns) => prepare_mirror t e
    rw [mirror,LayoutNode.prepare,LayoutNode.prepare]
    simp only [List.attach_map_val (f := fun t : LayoutNode => t.prepare e),
      List.attach_map_val (f := mirror),List.map_map,Function.comp_def]
    refine LayoutRule.prepare_mirrors (fun t => t.prepare e) (fun t => (mirror t).prepare e)
      h rule rule.mirrored e e (fun _ => rfl) (fun _ _ => rfl) ?_
    intro xs c bs
    simp [LayoutRule.mirrored, LayoutPlan.mirrored, Function.comp_def]
termination_by sizeOf n
decreasing_by have h := List.sizeOf_lt_of_mem (a := t) (as := ns) (by assumption); simp; omega

/-- Exact equality for every node using the standard layout driver (L-7). -/
theorem layout_mirror (n : LayoutNode) (e : LayoutEnv) (c : Constraints) :
    layout (mirror n) e c = mirrorFrames (layout n e c) :=
  ((prepare_mirror n e).run c [] []).1


/-- The native horizontal alignment rule reflects odd subpixel ties exactly.
A custom guide must return the same value for the original and reflected child. -/
def HorizontalAlignment.Stable : HorizontalAlignment → Prop
  | .guide f => ∀ b, f (mirrorFrames b) = f b
  | _ => True

/-- Mirroring preserves every built-in vertical guide. -/
def VerticalAlignment.Stable : VerticalAlignment → Prop
  | .guide f => ∀ b, f (mirrorFrames b) = f b
  | _ => True

/-- Native horizontal guide offsets reflect at the parent edge. -/
theorem HorizontalAlignment.native_mirror (a : HorizontalAlignment) (h : a.Stable)
    (p b : Box) :
    a.offset true (mirrorFrames p) (mirrorFrames b) =
      p.w - b.w - a.offset false p b := by
  cases a <;> simp [HorizontalAlignment.offset,leadingX,Box.w]
  exact (by rw [h p,h b])

/-- Native vertical guide offsets remain unchanged. -/
theorem VerticalAlignment.native_mirror (a : VerticalAlignment) (h : a.Stable)
    (p b : Box) :
    a.offset (mirrorFrames p) (mirrorFrames b) = a.offset p b := by
  cases a <;> simp [VerticalAlignment.offset,Box.h,Box.baselineGuide]
  exact (by rw [h p,h b])

/-- Native alignment matches exact frame reflection. -/
theorem Alignment.native_mirror (a : Alignment) (hx : a.horizontal.Stable)
    (hy : a.vertical.Stable) (p b : Box) :
    a.origin true (mirrorFrames p) (mirrorFrames b) =
      mirrorOrigin p.w b.w (a.origin false p b) := by
  simp [Alignment.origin,mirrorOrigin,a.horizontal.native_mirror hx,a.vertical.native_mirror hy]

/-- Native grid slots mirror their exact leading and trailing endpoints. -/
theorem Grid.Geometry.native_mirror (r : Grid.Geometry) (v : GridCell) :
    let l := r.frame false v
    let t := r.frame true v
    t.origin = mirrorOrigin r.size.w l.width l.origin ∧ t.size = l.size := by
  simp only [Grid.Geometry.frame,Grid.Geometry.rect,mirrorOrigin,GRect.origin,
    GRect.width,GRect.size,GRect.height,GPoint.mk.injEq,GSize.mk.injEq,
    Bool.false_eq_true,↓reduceIte,and_true]
  coord_omega Len

/-- Physical insets swap horizontally while keeping the same leading amount. -/
theorem Padding.native_mirror (p : Padding) (outer inner : Size) :
    ({p with rtl := true} : Padding).origin outer inner =
      mirrorOrigin outer.w inner.w (({p with rtl := false} : Padding).origin outer inner) := rfl

/-- Native row and column placement agrees with mirrored child geometry.
The parent here is the measured guide box before placement. -/
theorem LinearStack.native_mirror (s : LinearStack) (hx : s.alignment.horizontal.Stable)
    (hy : s.alignment.vertical.Stable) (p b : Box) (d : Len) :
    ({s with rtl := true} : LinearStack).atDistance (mirrorFrames p) d (mirrorFrames b) =
      Placed.mirrored p.w (({s with rtl := false} : LinearStack).atDistance p d b) := by
  have hh := s.alignment.horizontal.native_mirror hx p b
  have hv := s.alignment.vertical.native_mirror hy p b
  cases ha : s.axis <;> simp [atDistance,Placed.mirrored,mirrorOrigin,leadingX,hv,hh,Box.w]

/-- The native placement pass on either stack axis agrees on every sibling, with
spacing, flex remainder and child order preserved. -/
theorem LinearStack.place_native_mirror (s : LinearStack) (hx : s.alignment.horizontal.Stable)
    (hy : s.alignment.vertical.Stable) (p : Box) (d : Len) (bs : List Box) :
    ({s with rtl := true} : LinearStack).place (mirrorFrames p) d (bs.map mirrorFrames) =
      (({s with rtl := false} : LinearStack).place p d bs).map (Placed.mirrored p.w) := by
  induction bs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,place_cons,place_cons,List.map_cons,mirrorFrames_size,
      s.native_mirror hx hy,ih]
    rfl

/-- Native reflection of a single grid span agrees with physical endpoint
placement for the current grid width. -/
theorem Grid.native_slot (g : Grid) (xs : Array Intrinsics) (c : Constraints) (v : GridCell) :
    let l := ({g with rtl := false} : Grid).geometry xs c
    let t := ({g with rtl := true} : Grid).geometry xs c
    (t.frame true v).origin = mirrorOrigin l.size.w (l.frame false v).width
      (l.frame false v).origin ∧ (t.frame true v).size = (l.frame false v).size :=
  (g.geometry xs c).native_mirror v

private theorem fits_reflect (b : Box) (p : Placed Box) :
    (Placed.mirrored b.w p).Fits (mirrorFrames b).bounds ↔ p.Fits b.bounds := by
  constructor
  · intro h
    have ht := Placed.fits_mirrored _ _ h
    simpa [Placed.mirrored,Box.w] using ht
  · exact Placed.fits_mirrored b p

private theorem fit_reflect (b : Box) :
    (mirrorFrames b).childrenFit = b.childrenFit := by
  rw [Box.childrenFit,Box.childrenFit,mirrorFrames_children]
  simp only [Array.all_map, Function.comp_def, fits_reflect]

private theorem box_eq (b d : Box) (s : b.size = d.size)
    (base : b.baseline = d.baseline) (ch : b.children = d.children)
    (ov : b.overflow = d.overflow) (cl : b.clip = d.clip)
    (pos : b.scrollPosition = d.scrollPosition) : b = d := by
  cases b; cases d; simp_all

private theorem constrain_mirror (b : Box) (c : Constraints) (h : c.Fits b.size) :
    Box.constrain (mirrorFrames b) c = mirrorFrames (b.constrain c) := by
  apply box_eq
  · simp [Box.constrain]
  · simp [Box.constrain]
  · simp only [Box.constrain_children,mirrorFrames_children]
    simp [Box.w,Box.constrain,Constraints.constrain_eq h]
  · have hm := fit_reflect b
    simp only [Box.childrenFit,Box.bounds,Box.w,Box.h] at hm
    simp only [Box.constrain,mirrorFrames_overflow,mirrorFrames_size,Constraints.constrain_eq h,
      Box.childrenFit,Box.bounds,Box.w,Box.h]
    simp only [mirrorFrames_size] at hm
    rw [hm]; rfl
  · simp [Box.constrain]
  · simp [Box.constrain]

private theorem parent_mirror (s : LinearStack) (c : Constraints) (bs : Array Box) :
    ({s with rtl := true} : LinearStack).parentBox c (bs.map mirrorFrames) =
    mirrorFrames (({s with rtl := false} : LinearStack).parentBox c bs) := by
  have he : ({s with rtl := true} : LinearStack).envelope (bs.map mirrorFrames) =
      ({s with rtl := false} : LinearStack).envelope bs := by
    simp only [mirrorFrames_size,mirrorFrames_baseline,LinearStack.envelope,BaselineSpan.ofBoxes,Array.foldl_map,Box.baselineGuide,Box.h]
  simp only [LinearStack.parentBox,he,Array.toList_map,List.map_map,Function.comp_def,
    mirrorFrames_size, Array.size_map]
  rw [mirrorFrames]
  simp [Box.leaf,Box.constrain]

/-- The complete native linear finish pass commutes with reflection. -/
theorem LinearStack.finish_native_mirror (s : LinearStack) (hx : s.alignment.horizontal.Stable)
    (hy : s.alignment.vertical.Stable) (c : Constraints) (bs : Array Box) :
    ({s with rtl := true} : LinearStack).finish c (bs.map mirrorFrames) =
      mirrorFrames (({s with rtl := false} : LinearStack).finish c bs) := by
  unfold finish
  rw [parent_mirror]
  simp only [Array.toList_map,s.place_native_mirror hx hy]
  refine Eq.trans ?_ (constrain_mirror _ c ?_)
  case refine_2 => exact Box.constrain_fits _ _
  apply congrArg (fun b => Box.constrain b c)
  apply box_eq <;> simp [mirrorFrames_children,Box.w]

/-- A node whose native RTL preparation implements structural reflection. -/
def LayoutNode.DirectionAware (n : LayoutNode) : Prop :=
  ∀ e : LayoutEnv, (n.prepare {e with rtl := false}).Mirrors (n.prepare {e with rtl := true})

/-- Native direction selection agrees with the structural mirror on a direction-aware node. -/
theorem LayoutNode.DirectionAware.layout {n : LayoutNode} (h : n.DirectionAware)
    (e : LayoutEnv) (c : Constraints) :
    LeanGtk.layout n {e with rtl := true} c =
      LeanGtk.layout (mirror n) {e with rtl := false} c := by
  rw [layout_mirror]
  exact ((h e).run c [] []).1

/-- Fixed-size and intrinsically measured constant leaves are direction-aware. -/
theorem LayoutNode.leaf_direction (x : Intrinsics) (base : Option Len) :
    (LayoutNode.leaf x base).DirectionAware := by
  intro e
  unfold leaf measured
  rw [LayoutNode.prepare,LayoutNode.prepare]
  refine ⟨rfl,rfl,fun c ds es => ⟨?_,rfl⟩⟩
  rw [mirrorFrames]
  simp [LayoutRule.prepare,LayoutPlan.checked,Box.constrain]

/-- Native rows and columns preserve direction awareness through every layout pass
when their child rules and custom guides are themselves direction-aware. -/
theorem LinearStack.direction (s : LinearStack) (hx : s.alignment.horizontal.Stable)
    (hy : s.alignment.vertical.Stable) (ns : List LayoutNode)
    (ih : ∀ n ∈ ns, n.DirectionAware) :
    (LayoutNode.dynamic (fun e => {s with rtl := e.rtl}) ns).DirectionAware := by
  intro e
  unfold LayoutNode.dynamic
  rw [LayoutNode.prepare,LayoutNode.prepare]
  simp only [List.attach_map_val (f := fun t : LayoutNode => t.prepare {e with rtl := false}),
    List.attach_map_val (f := fun t : LayoutNode => t.prepare {e with rtl := true})]
  apply LayoutRule.prepare_mirrors _ _ (fun n hn => ih n hn e)
  · intro xs; rfl
  · intro xs c; rfl
  · intro xs c bs; exact s.finish_native_mirror hx hy c bs

end LeanGtk

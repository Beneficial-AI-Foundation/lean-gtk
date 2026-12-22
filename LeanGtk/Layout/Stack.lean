import LeanGtk.Layout.Align
import LeanGtk.Layout.Distribute

/-!
# Linear stacks and depth stacks (Plan.md §4.5 L-3, L-4, §5.4)

Horizontal and vertical stacks issue tight main-axis proposals and loose cross-axis
proposals. Their final walk uses actual measured boxes and advances from the leading
edge. Overfull minima keep their sizes and trigger the usual overflow handling.
Depth stacks deliberately layer children in paint order on a shared alignment guide.
-/

namespace LeanGtk

/-- The two directions in which children occupy distinct slots. -/
inductive StackAxis where
  | horizontal
  | vertical
  deriving Inhabited, DecidableEq

/-- Main-axis length of a size. -/
def StackAxis.main : StackAxis → Size → Len
  | .horizontal => (·.w)
  | .vertical => (·.h)

/-- Cross-axis length of a size. -/
def StackAxis.cross : StackAxis → Size → Len
  | .horizontal => (·.h)
  | .vertical => (·.w)

/-- Assemble a size from its main and cross extents. -/
def StackAxis.size (axis : StackAxis) (main cross : Len) : Size :=
  match axis with
  | .horizontal => ⟨main,cross⟩
  | .vertical => ⟨cross,main⟩

/-- A horizontal row or vertical column. Only the cross-axis alignment is used. -/
structure LinearStack where
  axis : StackAxis
  spacing : Len := 0
  alignment : Alignment := .center
  rtl : Bool := false

namespace LinearStack

open Distribute

/-- Effective nonnegative gap. -/
def gap (s : LinearStack) : Len := max 0 s.spacing

/-- Main-axis demands in source order. -/
def demands (s : LinearStack) (xs : Array Intrinsics) : List Demand :=
  xs.toList.map (Demand.ofIntrinsic s.axis.main)

/-- Fill a finite main proposal when flexible. For an unbounded main axis use the
natural size or the parent's minimum, whichever is larger. -/
def available (s : LinearStack) (xs : Array Intrinsics) (c : Constraints) : Len :=
  let nat : Len := ⟨natural (s.demands xs) s.spacing⟩
  match s.axis with
  | .horizontal => match c.maxW with
    | .finite v => v
    | .infinity => max c.minW nat
  | .vertical => match c.maxH with
    | .finite v => v
    | .infinity => max c.minH nat

/-- Exact allocation, including the source index of each grant. -/
def grants (s : LinearStack) (xs : Array Intrinsics) (c : Constraints) : List Grant :=
  allocate (s.demands xs) (s.available xs c) s.spacing

/-- A fixed main size and the original cross-axis maximum. -/
def proposal (s : LinearStack) (c : Constraints) (g : Grant) : Constraints :=
  have hn : 0 ≤ g.size := Int.natCast_nonneg g.units
  have hf : (MaxLen.finite g.size).admits g.size := Int.le_refl _
  match s.axis with
  | .horizontal => ⟨g.size,0,.finite g.size,c.maxH,hn,by decide,hf,c.loosen.hValid⟩
  | .vertical => ⟨0,g.size,c.maxW,.finite g.size,by decide,hn,c.loosen.wValid,hf⟩

/-- Issue tight main proposals without a separate measurement pass. -/
def proposals (s : LinearStack) (xs : Array Intrinsics) (c : Constraints) : Array Constraints :=
  ((s.grants xs c).map (s.proposal c)).toArray

/-- A row's baseline span may exceed the maximum child height. -/
def envelope (s : LinearStack) (bs : Array Box) : Len × Option Len :=
  match s.axis, s.alignment.vertical with
  | .horizontal, .baseline =>
    let span := BaselineSpan.ofBoxes bs
    (span.height,some span.above)
  | _, _ => (bs.foldl (fun n b => max n (s.axis.cross b.size)) 0,none)

/-- Place a measured child at a given main distance from the leading edge. -/
def atDistance (s : LinearStack) (parent : Box) (d : Len) (b : Box) : Placed Box :=
  match s.axis with
  | .horizontal =>
    ⟨⟨leadingX s.rtl parent.w b.w d, s.alignment.vertical.offset parent b⟩,b⟩
  | .vertical =>
    ⟨⟨s.alignment.horizontal.offset s.rtl parent b, d⟩,b⟩

/-- Tail-recursive placement, with a reversed prefix of completed children. -/
def walk (s : LinearStack) (parent : Box) (d : Len) (acc : List (Placed Box)) :
    List Box → List (Placed Box)
  | [] => acc.reverse
  | b :: bs => s.walk parent (d + s.axis.main b.size + s.gap)
      (s.atDistance parent d b :: acc) bs

/-- Final placements from a given main-axis distance. -/
def place (s : LinearStack) (parent : Box) (d : Len) (bs : List Box) : List (Placed Box) :=
  s.walk parent d [] bs

/-- Expose one placement without referring to the accumulator. -/
theorem place_cons (s : LinearStack) (parent : Box) (d : Len) (b : Box) (bs : List Box) :
    s.place parent d (b :: bs) = s.atDistance parent d b ::
      s.place parent (d + s.axis.main b.size + s.gap) bs := by
  have aux (xs : List Box) (a : List (Placed Box)) (p : Placed Box) (k : Len) :
      s.walk parent k (a ++ [p]) xs = p :: s.walk parent k a xs := by
    induction xs generalizing a k with
    | nil => simp [walk]
    | cons x xs ih =>
      rw [walk,walk]
      exact ih (_ :: a) _
  exact aux bs [] _ _

/-- Placing a child never changes the measured result. -/
theorem place_boxes (s : LinearStack) (parent : Box) (d : Len) (bs : List Box) :
    (s.place parent d bs).map Placed.box = bs := by
  induction bs generalizing d with
  | nil => rfl
  | cons b bs ih =>
    rw [place_cons,List.map_cons,ih]
    simp only [atDistance]
    split <;> rfl

/-- Determine the actual parent size before matching alignment guides. -/
def parentBox (s : LinearStack) (c : Constraints) (bs : Array Box) : Box :=
  let main := Len.mk ((bs.toList.map (fun b => (s.axis.main b.size).units.toNat)).sum +
    gaps s.spacing bs.size)
  let (cross,baseline) := s.envelope bs
  Box.leaf c (s.axis.size main cross) baseline

/-- Place every measured child, then mark any overflow. -/
def finish (s : LinearStack) (c : Constraints) (bs : Array Box) : Box :=
  let parent := s.parentBox c bs
  Box.constrain {parent with children := (s.place parent 0 bs.toList).toArray} c

/-- Main-axis sums and cross-axis maxima for both intrinsic requests. -/
def summary (s : LinearStack) (xs : Array Intrinsics) : Intrinsics :=
  let ds := s.demands xs
  let cross := fun (f : Intrinsics → Size) => xs.foldl (fun v x => max v (s.axis.cross (f x))) 0
  { minimum := s.axis.size ⟨required ds s.spacing⟩ (cross Intrinsics.minimum)
    natural := s.axis.size ⟨natural ds s.spacing⟩ (cross Intrinsics.natural)
    flex := total Demand.flex ds }

instance : Layout LinearStack where
  intrinsic := summary
  layout s xs c := ⟨s.proposals xs c,s.finish c⟩

/-- The exact grant count and placement order satisfy the local layout protocol. -/
theorem sound (s : LinearStack) (xs : Array Intrinsics) (c : Constraints) :
    (Layout.layout s xs c).Sound xs c := by
  constructor
  · intro bs
    exact Box.constrain_fits _ _
  · intro bs p hp
    let b := s.finish c bs
    change p.Fits b.bounds ∨ b.overflow = true
    by_cases ho : b.overflow = true
    · exact Or.inr ho
    left
    have hf : b.childrenFit = true := by
      simp only [b, finish, Box.constrain, Bool.or_eq_true, Bool.not_eq_true, not_or] at ho
      exact (show ∀ x : Bool, (!x) = false → x = true by decide) _ ho.2
    change p ∈ b.children at hp
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hp
    simp only [Box.childrenFit,Array.all_eq_true,decide_eq_true_eq] at hf
    exact hf i hi
  · constructor
    · change (s.proposals xs c).size = xs.size
      simp [proposals,grants,demands]
    · intro bs
      change (s.finish c bs).children.map Placed.box = bs
      apply Array.toList_inj.mp
      simp [finish,place_boxes]

instance : LawfulLayout LinearStack := .ofSound sound

/-- Build a stack with an explicit choice of leading edge. -/
def node (s : LinearStack) (children : List LayoutNode) : LayoutNode :=
  .ofLayout s children

end LinearStack

/-- A layered stack: every child receives a loose proposal, and all layers contribute
to size. Their order is paint order. -/
structure DepthStack where
  alignment : Alignment := .center
  rtl : Bool := false

private def largest (xs : Array Size) : Size :=
  xs.foldl (fun acc x => ⟨max acc.w x.w,max acc.h x.h⟩) ⟨0,0⟩

instance : Layout DepthStack where
  intrinsic _ xs :=
    { minimum := largest (xs.map Intrinsics.minimum)
      natural := largest (xs.map Intrinsics.natural) }
  layout s xs c := LayoutPlan.checked xs c
    { proposals := xs.map (fun _ => c.loosen)
      finish := fun bs =>
        let parent := Box.leaf c (largest (bs.map Box.size))
        { parent with children := bs.map (fun b => ⟨s.alignment.origin s.rtl parent b,b⟩) } }

instance : LawfulLayout DepthStack := .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- A flexible leaf with configurable minimum size and weight. -/
structure Spacer where
  minimum : Size := ⟨0,0⟩
  weight : Nat := 1

instance : Layout Spacer where
  intrinsic sp _ := {minimum := sp.minimum, natural := sp.minimum, flex := sp.weight}
  layout sp xs c := LayoutPlan.checked xs c
    { proposals := xs.map (fun _ => c.loosen), finish := fun _ => {size := sp.minimum} }

instance : LawfulLayout Spacer := .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

namespace LayoutNode

/-- Place children along the horizontal leading direction. -/
def hstack (children : List LayoutNode) (spacing : Len := 0)
    (alignment : VerticalAlignment := .center) : LayoutNode :=
  .dynamic (fun e => LinearStack.mk .horizontal spacing { vertical := alignment } e.rtl) children

/-- Place children from top to bottom. -/
def vstack (children : List LayoutNode) (spacing : Len := 0)
    (alignment : HorizontalAlignment := .center) : LayoutNode :=
  .dynamic (fun e => LinearStack.mk .vertical spacing { horizontal := alignment } e.rtl) children

/-- Layer children on common alignment guides. -/
def zstack (children : List LayoutNode) (alignment : Alignment := .center) : LayoutNode :=
  .dynamic (fun e => DepthStack.mk alignment e.rtl) children

/-- A flexible spacer. -/
def spacer (minimum : Size := ⟨0,0⟩) (weight : Nat := 1) : LayoutNode :=
  .ofLayout (Spacer.mk minimum weight)

/-- Modify the summary passed to the parent without adding an extra layout node. -/
def mapSummary (f : Intrinsics → Intrinsics) : LayoutNode → LayoutNode
  | .mk rule cs => .mk {rule with intrinsic := fun e xs => f (rule.intrinsic e xs)} cs

/-- Override the flex weight. -/
def flex (n : LayoutNode) (weight : Nat) : LayoutNode :=
  mapSummary (fun x => {x with flex := weight}) n

/-- Higher priorities receive natural growth first. -/
def layoutPriority (n : LayoutNode) (priority : Int) : LayoutNode :=
  mapSummary (fun x => {x with priority}) n

end LayoutNode

namespace LinearStack

open Distribute

/-- Summaries passed to this stack by the actual layout driver. -/
def summaries (nodes : List LayoutNode) (e : LayoutEnv) : Array Intrinsics :=
  (nodes.map (fun t => t.intrinsic e)).toArray

/-- Measured batch passed to the final placement callback. -/
def measured (s : LinearStack) (nodes : List LayoutNode) (e : LayoutEnv)
    (c : Constraints) : Array Box :=
  let cs := s.proposals (summaries nodes e) c
  ((nodes.map (fun n => n.prepare e)).foldl (LayoutBatch.step cs) {}).boxes

/-- The stack's actual layout is the finish phase applied to that measured batch. -/
theorem layout_eq (s : LinearStack) (nodes : List LayoutNode) (e : LayoutEnv) (c : Constraints) :
    layout (s.node nodes) e c = s.finish c (s.measured nodes e c) := by
  unfold layout layoutPass node LayoutNode.ofLayout LayoutNode.dynamic
  rw [LayoutNode.prepare]
  simp only [List.attach_map_val (f := fun t : LayoutNode => t.prepare e)]
  simp only [measured, summaries, LayoutNode.intrinsic,LayoutRule.prepare,List.map_map,
    Function.comp_def]
  rfl

/-- The actual ordered list of child placements. -/
theorem children_eq (s : LinearStack) (nodes : List LayoutNode) (e : LayoutEnv) (c : Constraints) :
    (layout (s.node nodes) e c).children.toList =
      s.place (s.parentBox c (s.measured nodes e c)) 0 (s.measured nodes e c).toList := by
  rw [layout_eq]
  simp [finish]

/-- Any policy, including a user layout, obeys the size of its consumed proposal,
independently of the diagnostics already accumulated. -/
theorem run_fits (t : LayoutNode) (e : LayoutEnv) (c : Constraints) (ds : List LayoutOverflow) :
    c.Fits ((t.prepare e).run c ds).box.size := by
  cases t with
  | mk rule cs =>
    rw [LayoutNode.prepare]
    exact (rule.sound e _ c).size_within _

/-- Tight main-axis proposals force exactly the grant's size. -/
theorem proposal_eq (s : LinearStack) (c : Constraints) (g : Grant) {v : Size}
    (h : (s.proposal c g).Fits v) : s.axis.main v = g.size := by
  cases ha : s.axis <;>
    simp only [proposal,ha,Constraints.Fits,MaxLen.admits,StackAxis.main] at * <;> coord_omega Len

/-- Actual child sizes match grants, even when the child computes a new cross extent. -/
theorem measured_main (s : LinearStack) (nodes : List LayoutNode) (e : LayoutEnv)
    (c : Constraints) :
    ((s.measured nodes e c).toList.map (fun b => s.axis.main b.size)) =
      (s.grants (summaries nodes e) c).map Grant.size := by
  let main := fun (b : Box) => s.axis.main b.size
  have aux (ts : List LayoutNode) (gs : List Grant) (cs : Array Constraints)
      (a : LayoutBatch) (len : ts.length = gs.length)
      (ok : ∀ i g, gs[i]? = some g → cs[a.boxes.size + i]? = some (s.proposal c g)) :
      (((ts.map (fun t => t.prepare e)).foldl (LayoutBatch.step cs) a).boxes.toList.map main) =
        a.boxes.toList.map main ++ gs.map Grant.size := by
    induction ts generalizing gs a with
    | nil => cases gs <;> simp_all
    | cons t ts ih =>
      cases gs with
      | nil => simp at len
      | cons g gs =>
        have ht := ok 0 g rfl
        simp only [Nat.add_zero] at ht
        let b := LayoutBatch.step cs a (t.prepare e)
        have hnext : ∀ i v, gs[i]? = some v → cs[b.boxes.size+i]? = some (s.proposal c v) := by
          intro i v hv
          have hx := ok (i+1) v hv
          simp only [b, LayoutBatch.step, Array.size_push]
          rwa [show a.boxes.size + 1 + i = a.boxes.size + (i+1) by omega]
        rw [List.map_cons, List.foldl_cons, ih gs b (by simpa using len) hnext]
        have eq := s.proposal_eq c g (run_fits t e (s.proposal c g) a.diagnostics)
        simp [b, LayoutBatch.step, ht, main, eq]
  unfold measured
  simpa [main] using aux nodes (s.grants (summaries nodes e) c)
    (s.proposals (summaries nodes e) c) {} (by simp [grants,demands,summaries])
    (by intro i g hg; simp [proposals,hg])

/-- An L-4 total computed from the actual placed child boxes. -/
def used (s : LinearStack) (b : Box) : Nat :=
  (b.children.toList.map (fun p => (s.axis.main p.box.size).units.toNat)).sum +
    gaps s.spacing b.children.size

/-- The main sizes of placed boxes, in source order, are exactly the issued grants. -/
theorem actual_sizes (s : LinearStack) (nodes : List LayoutNode) (e : LayoutEnv)
    (c : Constraints) :
    ((layout (s.node nodes) e c).children.toList.map (fun p => s.axis.main p.box.size)) =
      (s.grants (summaries nodes e) c).map Grant.size := by
  rw [children_eq, ← measured_main]
  simpa [Function.comp_def] using congrArg (List.map (fun b : Box => s.axis.main b.size))
    (place_boxes s (s.parentBox c (s.measured nodes e c)) 0 (s.measured nodes e c).toList)

/-- Equality between actual occupied space and the allocator's total. -/
theorem used_eq (s : LinearStack) (nodes : List LayoutNode) (e : LayoutEnv)
    (c : Constraints) :
    s.used (layout (s.node nodes) e c) =
      occupied (s.grants (summaries nodes e) c) s.spacing := by
  have he := s.actual_sizes nodes e c
  have hl := congrArg List.length he
  simp only [List.length_map,Array.length_toList] at hl
  have hh := congrArg (List.map (fun l : Len => l.units.toNat)) he
  simp only [List.map_map,Function.comp_def,Grant.size,Int.toNat_natCast] at hh
  rw [used,occupied,hh,hl]

/-- Distance of the child's leading edge from the parent's leading edge. -/
def start (s : LinearStack) (parent : Box) (p : Placed Box) : Len :=
  match s.axis with
  | .horizontal => if s.rtl then parent.w - p.frame.x1 else p.frame.x0
  | .vertical => p.frame.y0

/-- Distance of the child's trailing edge from the parent's leading edge. -/
def stop (s : LinearStack) (parent : Box) (p : Placed Box) : Len :=
  match s.axis with
  | .horizontal => if s.rtl then parent.w - p.frame.x0 else p.frame.x1
  | .vertical => p.frame.y1

/-- Placement distances measure actual frame edges in either writing direction. -/
theorem endpoints (s : LinearStack) (p : Box) (d : Len) (b : Box) :
    s.start p (s.atDistance p d b) = d ∧
    s.stop p (s.atDistance p d b) = d + s.axis.main b.size := by
  cases ha : s.axis <;> cases hr : s.rtl <;>
    simp only [start,stop,atDistance,ha,hr,leadingX,Placed.frame,GRect.ofOriginSize,
      Box.w, StackAxis.main, Bool.false_eq_true, ↓reduceIte, and_self] <;> coord_omega Len

/-- Axis order implies half-open geometric disjointness. -/
theorem disjoint (s : LinearStack) (b : Box) (p q : Placed Box)
    (h : s.stop b p ≤ s.start b q) (x : Point) :
    ¬ (p.frame.contains x ∧ q.frame.contains x) := by
  cases ha : s.axis <;> cases hr : s.rtl <;>
    simp only [start,stop,ha,hr,GRect.contains,Bool.false_eq_true,↓reduceIte] at h ⊢ <;>
    coord_omega Len

/-- The exact gap between any two consecutive entries of the placed list. -/
theorem spacing_exact (s : LinearStack) (b : Box) (d : Len) (bs : List Box)
    (left : List (Placed Box)) (p q : Placed Box) (right : List (Placed Box))
    (h : s.place b d bs = left ++ p :: q :: right) :
    s.start b q = s.stop b p + s.gap := by
  induction bs generalizing d left with
  | nil => simp [place,walk] at h
  | cons a as ih =>
    rw [place_cons] at h
    cases left with
    | nil =>
      cases as with
      | nil => simp [place,walk] at h
      | cons y ys =>
        rw [place_cons] at h
        simp only [List.nil_append,List.cons.injEq] at h
        rw [← h.1,← h.2.1,(s.endpoints ..).1,(s.endpoints ..).2]
    | cons x xs => exact ih _ xs (List.cons.inj h).2

/-- Positive child lengths and gaps give ordered and disjoint sibling frames. -/
theorem ordered (s : LinearStack) (b : Box) (d : Len) (bs : List Box)
    (h : ∀ child ∈ bs, 0 ≤ s.axis.main child.size) :
    (∀ p ∈ s.place b d bs, d ≤ s.start b p) ∧
    (s.place b d bs).Pairwise (fun p q =>
      s.stop b p + s.gap ≤ s.start b q ∧ ∀ x, ¬ (p.frame.contains x ∧ q.frame.contains x)) := by
  have hg : 0 ≤ s.gap := by unfold gap; coord_omega Len
  change 0 ≤ s.gap.units at hg
  induction bs generalizing d with
  | nil => simp [place,walk]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (d + s.axis.main a.size + s.gap) (fun v hv => h v (by simp [hv]))
    rw [place_cons, List.pairwise_cons]
    refine ⟨?_,?_,ht.2⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · rw [(s.endpoints ..).1]
        exact Int.le_refl _
      · have := ht.1 p hm
        change 0 ≤ (s.axis.main a.size).units at ha
        simp only [Len.le_iff,Len.units_add] at this ⊢
        omega
    · intro q hq
      have hh := ht.1 q hq
      rw [← (s.endpoints b d a).2] at hh
      refine ⟨hh, s.disjoint b _ q ?_⟩
      simp only [Len.le_iff,Len.units_add] at hh ⊢
      omega

/-- Main lengths of the measured batch are nonnegative by the grant theorem. -/
theorem measured_nonneg (s : LinearStack) (nodes : List LayoutNode) (e : LayoutEnv)
    (c : Constraints) (b : Box) (h : b ∈ (s.measured nodes e c).toList) :
    0 ≤ s.axis.main b.size := by
  have hm := List.mem_map_of_mem (f := fun v : Box => s.axis.main v.size) h
  rw [measured_main] at hm
  obtain ⟨g,_,hg⟩ := List.mem_map.mp hm
  rw [← hg]
  exact Int.natCast_nonneg g.units

/-- The available main extent is a legal length for the chosen axis. -/
theorem capacity (s : LinearStack) (xs : Array Intrinsics) (c : Constraints) :
    0 ≤ s.available xs c ∧
      s.axis.main (c.constrain (s.axis.size (s.available xs c) 0)) = s.available xs c := by
  have hw := c.wValid
  have hh := c.hValid
  have hn := c.wNonneg
  have hk := c.hNonneg
  cases ha : s.axis <;> cases hw' : c.maxW <;> cases hh' : c.maxH <;>
    simp only [available,ha,hw',hh',MaxLen.admits,StackAxis.main,StackAxis.size,
      Constraints.constrain,MaxLen.clamp,MaxLen.cap] at * <;> coord_omega Len

/-- The parent's main length is the occupied extent clamped to its own proposal. -/
theorem finish_main (s : LinearStack) (c : Constraints) (bs : Array Box) :
    s.axis.main (s.finish c bs).size =
      s.axis.main (c.constrain (s.axis.size ⟨s.used (s.finish c bs)⟩ 0)) := by
  have he := s.place_boxes (s.parentBox c bs) 0 bs.toList
  have hl := congrArg List.length he
  simp only [List.length_map,Array.length_toList] at hl
  have hh := congrArg (List.map (fun b : Box => (s.axis.main b.size).units.toNat)) he
  simp only [List.map_map,Function.comp_def] at hh
  simp only [used,finish,Box.constrain_children,List.toList_toArray,List.size_toArray,hl,hh]
  simp only [parentBox,Box.leaf,Box.constrain,Constraints.constrain_idem]
  cases ha : s.axis <;> rfl

/-- When the occupied extent fits the available length it fits the actual frame.
Equality with the available length forces equality with the frame as well. -/
theorem finish_fit (s : LinearStack) (c : Constraints) (bs : Array Box) (xs : Array Intrinsics)
    (h : s.used (s.finish c bs) ≤ (s.available xs c).units.toNat) :
    s.used (s.finish c bs) ≤ (s.axis.main (s.finish c bs).size).units.toNat ∧
    (s.used (s.finish c bs) = (s.available xs c).units.toNat →
      s.axis.main (s.finish c bs).size = s.available xs c) := by
  obtain ⟨hn,he⟩ := s.capacity xs c
  change 0 ≤ (s.available xs c).units at hn
  rw [finish_main]
  let u := s.used (s.finish c bs)
  have hu : Len.mk u ≤ s.available xs c := by
    change (u : Int) ≤ (s.available xs c).units
    unfold u
    omega
  constructor
  · have hw := c.wValid
    have hh := c.hValid
    have hle : Len.mk u ≤ s.axis.main (c.constrain (s.axis.size ⟨u⟩ 0)) := by
      generalize s.available xs c = v at hu he
      cases ha : s.axis <;> cases hw' : c.maxW <;> cases hh' : c.maxH <;>
        simp only [ha,hw',hh',MaxLen.admits,StackAxis.main,StackAxis.size,
          Constraints.constrain,MaxLen.clamp,MaxLen.cap] at * <;> coord_omega Len
    simpa [u] using Int.toNat_le_toNat hle
  · intro ht
    have eq : Len.mk (s.used (s.finish c bs)) = s.available xs c := by
      rw [ht,Int.toNat_of_nonneg hn]
    rwa [eq]

end LinearStack

/-- The environment-resolved horizontal constructor uses the same certified policy. -/
theorem LayoutNode.hstack_layout (ns : List LayoutNode) (gap : Len) (a : VerticalAlignment)
    (e : LayoutEnv) (c : Constraints) :
    layout (LayoutNode.hstack ns gap a) e c =
    layout ((LinearStack.mk .horizontal gap { vertical := a } e.rtl).node ns) e c := by
  unfold layout layoutPass LayoutNode.hstack LinearStack.node LayoutNode.ofLayout LayoutNode.dynamic
  rw [LayoutNode.prepare,LayoutNode.prepare]
  rfl

/-- The environment-resolved vertical constructor uses the same certified policy. -/
theorem LayoutNode.vstack_layout (ns : List LayoutNode) (gap : Len) (a : HorizontalAlignment)
    (e : LayoutEnv) (c : Constraints) :
    layout (LayoutNode.vstack ns gap a) e c =
    layout ((LinearStack.mk .vertical gap { horizontal := a } e.rtl).node ns) e c := by
  unfold layout layoutPass LayoutNode.vstack LinearStack.node LayoutNode.ofLayout LayoutNode.dynamic
  rw [LayoutNode.prepare,LayoutNode.prepare]
  rfl

end LeanGtk

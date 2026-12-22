import LeanGtk.Layout.Grid
import LeanGtk.Layout.Lawful

/-!
# Executable layout invariants (Plan.md §4.5 L-1–L-4, L-12, §9)

Check the measured tree against its proposals and diagnostic log. Stack and grid
metadata is kept alongside the input tree because LayoutRule erases its policy type.
The debug checks use all sibling pairs, including non-neighbors. They do not issue
layout calls. The recursive checker recomputes intrinsic summaries and proposals.
-/

namespace LeanGtk.LayoutCheck

/-- L-1 for the supplied proposal. -/
def size (c : Constraints) (b : Box) : Bool := decide (c.Fits b.size)

/-- L-2: even clipped overruns require both the flag and the matching diagnostic. -/
def containment (ds : List LayoutOverflow) (b : Box) : Bool :=
  b.children.toList.all fun p =>
    decide (p.Fits b.bounds) ||
      (b.overflow && ds.any (fun d => d.bounds == b.bounds && d.frame == p.frame))

/-- The local size checker accepts exactly the stated interval. -/
theorem size_iff (c : Constraints) (b : Box) : size c b = true ↔ c.Fits b.size :=
  decide_eq_true_iff

/-- The executable diagnostic lookup coincides with the local certificate. -/
theorem containment_iff (ds : List LayoutOverflow) (b : Box) :
    containment ds b = true ↔ ∀ p ∈ b.children, p.Fits b.bounds ∨
      (b.overflow = true ∧ LayoutOverflow.mk b.bounds p.frame ∈ ds) := by
  have lookup (r t : Rect) :
      (∃ d ∈ ds, d.bounds = r ∧ d.frame = t) ↔ LayoutOverflow.mk r t ∈ ds := by
    constructor
    · rintro ⟨⟨x,y⟩,hd,rfl,rfl⟩
      exact hd
    · exact fun h => ⟨_,h,rfl,rfl⟩
  simp only [containment,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,lookup,Array.mem_toList_iff]

/-- Every standard layout pass satisfies both local checks with the actual log. -/
theorem pass_local (n : LayoutNode) (e : LayoutEnv) (c : Constraints) :
    size c (layout n e c) = true ∧
    containment (layoutPass n e c).diagnostics (layout n e c) = true := by
  cases layout_valid n e c with
  | intro fits inside _ _ => exact ⟨(size_iff ..).mpr fits,(containment_iff ..).mpr inside⟩

/-- Tail-recursive all-pairs predicate for checking ordered siblings. -/
def pairs {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if xs.all (f x) then pairs f xs else false

/-- Every pair in source order is checked. -/
theorem pairs_iff {α : Type} (f : α → α → Bool) (xs : List α) :
    pairs f xs = true ↔ xs.Pairwise (fun a b => f a b = true) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs,List.pairwise_cons]
    rw [← List.all_eq_true]
    split
    · next h => simp only [h,ih,true_and]
    · next h => exact iff_of_false (by decide) (fun z => h z.1)

/-- Half-open frames with no common point, including empty siblings. -/
def apart (p q : Placed Box) : Bool := decide ((p.frame ∩ q.frame).IsEmpty)

/-- The intersection test is equivalent to geometric disjointness. -/
theorem apart_iff (p q : Placed Box) :
    apart p q = true ↔ ∀ x, ¬ (p.frame.contains x ∧ q.frame.contains x) := by
  simp [apart,GRect.isEmpty_iff,GRect.contains_inter]

/-- Check adjacent distances without allocating overlapping suffix lists. -/
def neighbors (s : LinearStack) (b : Box) : List (Placed Box) → Bool
  | [] | [_] => true
  | p :: q :: ps =>
    if s.start b q = s.stop b p + s.gap then neighbors s b (q :: ps) else false

/-- An adjacency check covers every split into prefix, adjacent pair and suffix. -/
theorem neighbors_iff (s : LinearStack) (b : Box) (ps : List (Placed Box)) :
    neighbors s b ps = true ↔ ∀ left p q right, ps = left ++ p :: q :: right →
      s.start b q = s.stop b p + s.gap := by
  induction ps with
  | nil => simp [neighbors]
  | cons a ps ih =>
    cases ps with
    | nil =>
      refine ⟨?_,fun _ => rfl⟩
      intro _ left p q right h
      have := congrArg List.length h
      simp at this; omega
    | cons y ys =>
      rw [neighbors]
      constructor
      · intro h left p q right he
        split at h
        · next hgap =>
            cases left with
            | nil =>
              simp only [List.nil_append,List.cons.injEq] at he
              rwa [← he.1,← he.2.1]
            | cons v vs => exact ih.mp h vs p q right (List.cons.inj he).2
        · contradiction
      · intro h
        rw [ite_eq_left (h [] a y ys rfl)]
        exact ih.mpr (fun left p q right he => h (a :: left) p q right (by simp [he]))

/-- L-3 for a row or column in the resolved writing direction. Layers deliberately
overlap and do not use this predicate. -/
def stackOrder (s : LinearStack) (b : Box) : Bool :=
  pairs (fun p q => decide (s.stop b p + s.gap ≤ s.start b q) && apart p q)
      b.children.toList && neighbors s b b.children.toList

/-- The row/column checker is exactly pairwise separation and exact adjacency. -/
theorem stackOrder_iff (s : LinearStack) (b : Box) :
    stackOrder s b = true ↔
      b.children.toList.Pairwise (fun p q => s.stop b p + s.gap ≤ s.start b q ∧
        ∀ x, ¬ (p.frame.contains x ∧ q.frame.contains x)) ∧
      ∀ left p q right, b.children.toList = left ++ p :: q :: right →
        s.start b q = s.stop b p + s.gap := by
  simp only [stackOrder,Bool.and_eq_true,pairs_iff,neighbors_iff,decide_eq_true_eq,apart_iff]

/-- L-4: compare every actual size to the allocator and independently check total
space including interior gaps, flex fill, and minimum preservation on overflow. -/
def stackFill (s : LinearStack) (xs : Array Intrinsics) (c : Constraints) (b : Box) : Bool :=
  let ds := s.demands xs
  let a := s.available xs c
  let minimum := Distribute.required ds s.spacing
  let used := s.used b
  let main := s.axis.main b.size
  let actual := b.children.toList.map (fun p => s.axis.main p.box.size)
  actual == (s.grants xs c).map Distribute.Grant.size &&
    if minimum ≤ a.units.toNat then
      used ≤ a.units.toNat && used ≤ main.units.toNat &&
        (Distribute.total Distribute.Demand.flex ds == 0 || (used == a.units.toNat && main == a))
    else used == minimum

/-- Replay the closed-form allocation law on the measured children. -/
theorem stackFill_pass (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints) :
    stackFill s (LinearStack.summaries ns e) c (layout (s.node ns) e c) = true := by
  let xs := LinearStack.summaries ns e
  have h := s.used_eq ns e c
  rw [LinearStack.grants,Distribute.occupied_eq] at h
  simp only [stackFill,s.actual_sizes,beq_self_eq_true,Bool.true_and]
  split
  · next hfit =>
      have le : s.used (layout (s.node ns) e c) ≤ (s.available xs c).units.toNat := by
        unfold xs
        split at h <;> omega
      have hf := le
      rw [s.layout_eq] at hf
      have ht := s.finish_fit c (s.measured ns e c) xs hf
      rw [← s.layout_eq] at ht
      unfold xs at le ht
      simp only [Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
      refine ⟨⟨le,ht.1⟩,?_⟩
      split at h
      · exact .inl (by assumption)
      · exact .inr ⟨by omega,ht.2 (by omega)⟩
  · simp only [beq_iff_eq]
    split at h <;> omega

/-- L-12: independently sum every track and each internal gap in the requested
span. Verify absolute origins against the cached endpoints as well. -/
def gridCell (r : Grid.Geometry) (rtl : Bool) (x y : Array Nat) (v : GridCell)
    (p : Placed Box) : Bool :=
  p.frame == r.rect rtl x y v &&
    p.box.w.units == (r.x.span v.column v.columns : Int) &&
    p.box.h.units == (r.y.span v.row v.rows : Int)

/-- L-3 and L-12 for a measured grid. Check complete assignment, all sibling
pairs and the actual totals against both parent dimensions. -/
def grid (g : Grid) (xs : Array Intrinsics) (c : Constraints) (b : Box) : Bool :=
  let r := g.geometry xs c
  let x := r.x.cuts
  let y := r.y.cuts
  b.size == r.size && b.children.size == xs.size && b.children.size == g.cells.size &&
    r.x.lengths.length == g.columns.size && r.y.lengths.length == g.rows.size &&
    r.x.used ≤ b.w.units.toNat && r.y.used ≤ b.h.units.toNat &&
    pairs apart b.children.toList &&
    (g.cells.zip b.children).all (fun (v,p) => gridCell r g.rtl x y v p)

/-- Frame geometry gives the independently summed cell size test. -/
theorem gridCell_iff (r : Grid.Geometry) (rtl : Bool) (v : GridCell)
    (valid : v.Valid r.x.lengths.length r.y.lengths.length) (p : Placed Box) :
    gridCell r rtl r.x.cuts r.y.cuts v p = true ↔ p.frame = r.frame rtl v := by
  simp only [gridCell,Bool.and_eq_true,beq_iff_eq]
  refine ⟨fun h => h.1.1,fun h => ?_⟩
  have hs : p.box.size = (r.frame rtl v).size := by
    rw [← h]
    simp only [Placed.frame,GRect.ofOriginSize,GRect.size,GRect.width,GRect.height]
    generalize p.box.size = a
    cases a
    simp only [GSize.mk.injEq]
    coord_omega Len
  rw [r.frame_size rtl v valid] at hs
  exact ⟨⟨h,by rw [Box.w,hs]⟩,by rw [Box.h,hs]⟩

/-- Every properly assigned grid passes all checks on its actual measured output. -/
theorem grid_pass (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints)
    (arity : ns.length = g.cells.size) :
    grid g (LinearStack.summaries ns e) c (layout (.ofLayout g ns) e c) = true := by
  let xs := LinearStack.summaries ns e
  let b := layout (.ofLayout g ns) e c
  have hs : b.size = (g.geometry xs c).size := (g.actual ns e c).1
  have hl : b.children.size = ns.length := (g.actual ns e c).2.1
  have hn : xs.size = ns.length := by simp [xs,LinearStack.summaries]
  have hp : pairs apart b.children.toList = true := by
    rw [pairs_iff]
    simp only [apart_iff]
    exact g.separated ns e c
  change grid g xs c b = true
  have hcount := g.geometry_count xs c
  have hfit := g.geometry_fit xs c
  simp only [grid,Box.w,Box.h,hs,hl,hn,hp,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    hcount.1,hcount.2,arity,hfit.1,hfit.2,true_and,Array.all_eq_true]
  intro i hi
  have hcell : i < g.cells.size := by simp [hl,arity] at hi; exact hi
  have hchild : i < b.children.size := by omega
  rw [Array.getElem_zip]
  dsimp only
  rw [gridCell_iff _ _ _ (g.valid_cell xs c _ (Array.getElem_mem hcell))]
  have hh : b.children[i]?.map Placed.frame = some _ :=
    g.placed ns e c (i := i) (by omega) (Array.getElem?_eq_getElem hcell)
  rwa [Array.getElem?_eq_getElem hchild,Option.map_some,Option.some.injEq] at hh

/-- Optional policy-specific checks, in addition to size and containment. -/
inductive Kind where
  | ordinary
  | stack (s : LinearStack)
  | grid (g : Grid)
  deriving Inhabited

/-- An annotation for each node in source order. The caller resolves writing
direction at the same environment as the layout being checked. -/
inductive Schema where
  | node (kind : Kind) (children : List Schema)

/-- Run the specialized check appropriate for the node's actual policy. -/
def Kind.check (k : Kind) (xs : Array Intrinsics) (c : Constraints) (b : Box) : Bool :=
  match k with
  | .ordinary => true
  | .stack s => stackOrder s b && stackFill s xs c b
  | .grid g => LayoutCheck.grid g xs c b

/-- Recursively validate the output using the exact proposal at each input node.
The diagnostic log is shared through the whole traversal. -/
def tree (e : LayoutEnv) (ds : List LayoutOverflow) (n : LayoutNode) (schema : Schema)
    (c : Constraints) (b : Box) : Bool :=
  match n, schema with
  | .mk rule ns, .node kind marks =>
    let xs := LinearStack.summaries ns e
    let cs := (rule.plan e xs c).proposals
    let ms := marks.toArray
    size c b && containment ds b && ns.length == b.children.size && ms.size == ns.length &&
      cs.size == ns.length && kind.check xs c b &&
      ns.attach.zipIdx.all fun (t,i) =>
        match b.children[i]?, ms[i]?, cs[i]? with
        | some p, some mark, some proposal => tree e ds t.val mark proposal p.box
        | _, _, _ => false
termination_by sizeOf n
decreasing_by have h := List.sizeOf_lt_of_mem t.property; simp; omega

/-- Check one pass, including child visits and both intrinsic-query counts. -/
def pass (n : LayoutNode) (e : LayoutEnv) (schema : Schema) (c : Constraints) (p : LayoutPass) :
    Bool :=
  p.calls == n.count && p.intrinsicQueries == 2 * p.calls &&
    tree e p.diagnostics n schema c p.box

/-- The order and adjacency checker accepts every measured row or column. -/
theorem stackOrder_pass (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv)
    (c : Constraints) : stackOrder s (layout (s.node ns) e c) = true := by
  let b := layout (s.node ns) e c
  let p := s.parentBox c (s.measured ns e c)
  have hw : b.w = p.w := by
    simp only [b,p,s.layout_eq,Box.w,LinearStack.finish,LinearStack.parentBox,Box.leaf,
      Box.constrain,Constraints.constrain_idem]
  have hstart : s.start b = s.start p := by funext x; simp only [LinearStack.start,hw]
  have hstop : s.stop b = s.stop p := by funext x; simp only [LinearStack.stop,hw]
  rw [stackOrder_iff,s.children_eq]
  unfold b p at hstart hstop
  rw [hstart,hstop]
  exact ⟨(s.ordered _ _ _ (s.measured_nonneg ns e c)).2,s.spacing_exact _ _ _⟩

end LeanGtk.LayoutCheck

import LeanGtk.Layout.Stack

/-!
# Grid tracks and cell placement (Plan.md §4.5 L-3, L-12, §5.4)

Validate nonempty, in-range and mutually disjoint cells when constructing the grid.
A cell is a half-open range on each axis. Columns are counted from the leading edge.
Resolve the two axes independently in logical subpixels. Reserve gaps up to the
available extent, then fixed requests, then intrinsic auto requests. Fractional
tracks share any remaining subpixels. With no finite upper bound, use intrinsic
requests on fractional tracks as well. A cell fills its complete rectangular span.
-/

namespace LeanGtk

/-- One track on either grid axis. Fractional weights are nonnegative. -/
inductive GridTrack where
  /-- This length. It shrinks only if the grid has too little space. -/
  | fixed (length : Len)
  /-- As long as its cells ask for. -/
  | auto
  /-- A share of the space that the other tracks leave, in proportion to `weight`. -/
  | fraction (weight : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A rectangular cell, indexed from zero, with positive row and column counts. -/
structure GridCell where
  /-- First column, counted from zero. -/
  column : Nat
  /-- First row, counted from zero. -/
  row : Nat
  /-- Number of columns that the cell covers. At least 1. -/
  columns : Nat := 1
  /-- Number of rows that the cell covers. At least 1. -/
  rows : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- A shared track on one axis is allowed only if the other axis separates the cells. -/
def GridCell.Apart (a b : GridCell) : Prop :=
  a.column + a.columns ≤ b.column ∨ b.column + b.columns ≤ a.column ∨
  a.row + a.rows ≤ b.row ∨ b.row + b.rows ≤ a.row

instance : DecidableRel GridCell.Apart := fun a b => by
  unfold GridCell.Apart; infer_instance

/-- Check both endpoints and rule out empty spans. -/
def GridCell.Valid (w h : Nat) (x : GridCell) : Prop :=
  0 < x.columns ∧ x.column + x.columns ≤ w ∧ 0 < x.rows ∧ x.row + x.rows ≤ h

instance (w h : Nat) (x : GridCell) : Decidable (x.Valid w h) := by
  unfold GridCell.Valid; infer_instance

/-- A checked grid configuration. Cells are in child order. -/
structure Grid where
  /-- The columns, from the leading side. -/
  columns : Array GridTrack
  /-- The rows, from top to bottom. -/
  rows : Array GridTrack
  /-- The place of each child, in child order. Cells may not overlap. -/
  cells : Array GridCell
  /-- Space between columns. A negative gap counts as zero, and gaps shrink if the space is too
  small. -/
  columnGap : Len := 0
  /-- Space between rows, with the same rules. -/
  rowGap : Len := 0
  /-- Whether the columns run from right to left. `Grid.node` takes it from the environment. -/
  rtl : Bool := false
  valid : ∀ x ∈ cells, x.Valid columns.size rows.size
  apart : cells.toList.Pairwise GridCell.Apart

namespace Grid

open Distribute

private def allApart : List GridCell → Bool
  | [] => true
  | x :: xs => if xs.all (fun y => decide (x.Apart y)) then allApart xs else false

private theorem apart_of_all {xs : List GridCell} (h : allApart xs = true) :
    xs.Pairwise GridCell.Apart := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [allApart] at h
    split at h
    · next ht =>
        rw [List.pairwise_cons]
        exact ⟨fun y hy => of_decide_eq_true (List.all_eq_true.mp ht y hy), ih h⟩
    · contradiction

/-- Validate explicit placements once, before any layout passes. -/
def checked (columns rows : Array GridTrack) (cells : Array GridCell)
    (columnGap rowGap : Len := 0) : Result Grid :=
  if hv : cells.all (fun x => decide (x.Valid columns.size rows.size)) then
    if ha : allApart cells.toList then
      .ok ⟨columns,rows,cells,columnGap,rowGap,false,by
        intro x hx
        obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hx
        simp only [Array.all_eq_true,decide_eq_true_eq] at hv
        exact hv i h,apart_of_all ha⟩
    else .error (.invalidArgument "overlapping grid cells")
  else .error (.invalidArgument "empty or out-of-range grid span")

/-- Allocated track lengths and effective gap, in logical subpixels. -/
structure Tracks where
  lengths : List Nat
  gap : Nat
  deriving Repr

/-- Exact occupied extent including interior gaps only. -/
def Tracks.used (t : Tracks) : Nat := t.lengths.sum + t.gap * (t.lengths.length - 1)

/-- The logical width of a contiguous run of tracks, including interior gaps. -/
def Tracks.span (t : Tracks) (i n : Nat) : Nat :=
  ((t.lengths.drop i).take n).sum + t.gap * (n - 1)

/-- Cumulative lengths without gaps, cached for constant-time cell lookup. -/
def Tracks.cuts (t : Tracks) : Array Nat := (t.lengths.scanl (· + ·) 0).toArray

/-- Coordinate from the leading edge of the first track in a span. -/
def Tracks.start (t : Tracks) (cuts : Array Nat) (i : Nat) : Nat :=
  cuts[i]?.getD 0 + t.gap * i

/-- Trailing coordinate at an exclusive track index. -/
def Tracks.stop (t : Tracks) (cuts : Array Nat) (j : Nat) : Nat :=
  cuts[j]?.getD 0 + t.gap * (j - 1)

/-- A cached coordinate recovers exactly the sum before the given index. -/
theorem Tracks.cut_eq (t : Tracks) {i : Nat} (h : i ≤ t.lengths.length) :
    t.cuts[i]?.getD 0 = (t.lengths.take i).sum := by
  simp [cuts,List.getElem?_scanl,h,List.sum_eq_foldl_nat]

/-- A cell spans precisely the selected tracks and their interior gaps. -/
theorem Tracks.span_eq (t : Tracks) {i n : Nat} (hp : 0 < n)
    (h : i+n ≤ t.lengths.length) :
    t.stop t.cuts (i+n) = t.start t.cuts i + t.span i n := by
  rw [stop,start,t.cut_eq h,t.cut_eq (by omega),span,List.take_add,List.sum_append,
    show i+n-1 = i+(n-1) by omega,Nat.mul_add]
  omega

/-- Ordered exclusive endpoints leave at least one gap between neighboring cells. -/
theorem Tracks.separate (t : Tracks) {i j : Nat} (hi : 0 < i)
    (hij : i ≤ j) (hj : j ≤ t.lengths.length) :
    t.stop t.cuts i + t.gap ≤ t.start t.cuts j := by
  rw [start,stop,t.cut_eq hj,t.cut_eq (by omega)]
  have hm := Nat.mul_le_mul_left t.gap hij
  conv at hm => lhs; rw [show i = (i-1)+1 by omega,Nat.mul_add,Nat.mul_one]
  have hs : (t.lengths.take i).sum ≤ (t.lengths.take j).sum := by
    conv => rhs; rw [show j = i+(j-i) by omega,List.take_add,List.sum_append]
    omega
  omega

/-- Neighboring spans that use the same boundary leave exactly one gap. -/
theorem Tracks.adjacent (t : Tracks) (i : Nat) (hi : 0 < i) :
    t.stop t.cuts i + t.gap = t.start t.cuts i := by
  have h : t.gap * (i - 1) + t.gap = t.gap * i := by
    rw [← Nat.mul_succ,show (i-1).succ = i by omega]
  unfold stop start
  omega

/-- Reserve only as much uniform spacing as can fit on the axis. -/
def fitGap (gap : Len) (available count : Nat) : Nat :=
  min gap.units.toNat (available / (count - 1))

/-- Track pressure can shrink even fixed requests. No track has an unshrinkable
minimum, so allocation always fits the proposal. -/
def resolve (ds : List Demand) (gap : Len) (available : Nat) : Tracks :=
  let d := fitGap gap available ds.length
  let gs := allocate (ds.map (fun x => {x with minimum := 0})) ⟨available⟩ ⟨d⟩
  ⟨gs.map Grant.units,d⟩

/-- Resolution preserves the number of tracks. -/
@[simp] theorem resolve_count (ds : List Demand) (gap : Len) (a : Nat) :
    (resolve ds gap a).lengths.length = ds.length := by simp [resolve]

/-- Track lengths together with the effective gaps never exceed the available axis. -/
theorem resolve_bound (ds : List Demand) (gap : Len) (a : Nat) : (resolve ds gap a).used ≤ a := by
  let xs := ds.map (fun x => {x with minimum := 0})
  let d := fitGap gap a ds.length
  have hzero : total Demand.base xs = 0 := by
    unfold xs total
    induction ds with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_zero]; rfl
  have hgap : d * (ds.length - 1) ≤ a :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  have h := occupied_eq xs ⟨a⟩ ⟨d⟩
  have he : (resolve ds gap a).used = occupied (allocate xs ⟨a⟩ ⟨d⟩) ⟨d⟩ := by
    simp [resolve, Tracks.used, occupied,gaps,xs,d]
  rw [he,h]
  have hlen : xs.length = ds.length := List.length_map ..
  simp only [required,hzero,hlen,gaps,Int.toNat_natCast]
  split <;> omega

private def flexible (t : GridTrack) (intrinsic : Bool) : Bool :=
  match t with
  | .fixed _ => false
  | .auto => true
  | .fraction _ => intrinsic

private def request (tracks : Array GridTrack) (intrinsic : Bool) (gap : Len)
    (current : Array Nat) (start count : Nat) (length : Len) : Array Nat := Id.run do
  let mut reserved := gaps gap count
  let mut participants := 0
  for i in [start:start+count] do
    match tracks[i]? with
    | some (.fixed l) => reserved := reserved + l.units.toNat
    | some t => if flexible t intrinsic then participants := participants + 1
    | none => pure ()
  if participants == 0 then return current
  let each := (length.units.toNat - reserved + participants - 1) / participants
  let mut out := current
  for i in [start:start+count] do
    if let some t := tracks[i]? then
      if flexible t intrinsic then out := out.modify i (max each)
  return out

private def measuredRequests (tracks : Array GridTrack) (gap : Len) (cells : Array GridCell)
    (select : GridCell → Nat × Nat) (measure : Intrinsics → Len)
    (xs : Array Intrinsics) (intrinsic : Bool) : Array Nat := Id.run do
  let mut requests := Array.replicate tracks.size 0
  for i in [:xs.size] do
    if let some cell := cells[i]? then
      let (start,n) := select cell
      if start + n ≤ tracks.size then
        requests := request tracks intrinsic gap requests start n (measure (xs[i]?.getD {}))
  return requests

/-- Each cell contributes its unmet natural request evenly to participating auto
tracks, with maxima across cells. Fractional tracks participate during intrinsic sizing. -/
def demands (tracks : Array GridTrack) (gap : Len) (cells : Array GridCell)
    (select : GridCell → Nat × Nat) (measure : Intrinsics → Len)
    (xs : Array Intrinsics) (intrinsic : Bool) : List Demand :=
  let requests := measuredRequests tracks gap cells select measure xs intrinsic
  (tracks.mapIdx fun i t =>
    let l := Len.mk (requests[i]?.getD 0)
    match t with
    | .fixed v => ({natural := v, priority := 1} : Demand)
    | .auto => {natural := l}
    | .fraction w => {natural := l,flex := w}).toList

/-- Select the column indices and measure widths. -/
def horizontal (g : Grid) (xs : Array Intrinsics) (intrinsic : Bool)
    (measure : Intrinsics → Size := Intrinsics.natural) : List Demand :=
  demands g.columns g.columnGap g.cells (fun p => (p.column,p.columns))
    (fun x => (measure x).w) xs intrinsic

/-- Select the row indices and measure heights. -/
def vertical (g : Grid) (xs : Array Intrinsics) (intrinsic : Bool)
    (measure : Intrinsics → Size := Intrinsics.natural) : List Demand :=
  demands g.rows g.rowGap g.cells (fun p => (p.row,p.rows))
    (fun x => (measure x).h) xs intrinsic

/-- Intrinsic grid size, without running any child layouts. -/
def preferred (g : Grid) (xs : Array Intrinsics) (measure : Intrinsics → Size) : Size :=
  ⟨⟨natural (g.horizontal xs true measure) g.columnGap⟩,
   ⟨natural (g.vertical xs true measure) g.rowGap⟩⟩

/-- Main capacity for a track vector. -/
def capacity (ds : List Demand) (gap lo : Len) (hi : MaxLen) : Nat :=
  match hi with
  | .finite v => v.units.toNat
  | .infinity => max lo.units.toNat (natural ds gap)

/-- Data shared by all placements in a grid. -/
structure Geometry where
  x : Tracks
  y : Tracks
  size : Size

/-- Resolve tracks, then fit the combined natural extent into the parent. -/
def geometry (g : Grid) (xs : Array Intrinsics) (c : Constraints) : Geometry :=
  let dx := g.horizontal xs (c.maxW == .infinity)
  let dy := g.vertical xs (c.maxH == .infinity)
  let x := resolve dx g.columnGap (capacity dx g.columnGap c.minW c.maxW)
  let y := resolve dy g.rowGap (capacity dy g.rowGap c.minH c.maxH)
  ⟨x,y,c.constrain ⟨⟨x.used⟩,⟨y.used⟩⟩⟩

/-- Exact axis-aligned rectangular slot, with both endpoints in logical units. -/
def Geometry.rect (r : Geometry) (rtl : Bool) (cx cy : Array Nat) (v : GridCell) : Rect :=
  let left : Len := ⟨r.x.start cx v.column⟩
  let right : Len := ⟨r.x.stop cx (v.column + v.columns)⟩
  let top : Len := ⟨r.y.start cy v.row⟩
  let bottom : Len := ⟨r.y.stop cy (v.row + v.rows)⟩
  if rtl then ⟨r.size.w-right,top,r.size.w-left,bottom⟩ else ⟨left,top,right,bottom⟩

/-- Exact cell frame. -/
def Geometry.frame (r : Geometry) (rtl : Bool) (v : GridCell) : Rect :=
  r.rect rtl r.x.cuts r.y.cuts v

/-- Compute all target frames, caching prefix sums once per axis. Unassigned
children get a zero frame. The public constructor checks the child count. -/
def targets (g : Grid) (r : Geometry) (xs : Array Intrinsics) : Array Rect :=
  let cx := r.x.cuts
  let cy := r.y.cuts
  xs.mapIdx fun i _ => (g.cells[i]?.map (r.rect g.rtl cx cy)).getD ⟨0,0,0,0⟩

/-- Tight proposals ensure every measured box fills its complete span. -/
def plan (g : Grid) (xs : Array Intrinsics) (c : Constraints) : LayoutPlan :=
  let r := g.geometry xs c
  let frames := g.targets r xs
  LayoutPlan.checked xs c
    { proposals := frames.map (fun v => .tight v.size)
      finish := fun bs =>
        {size := r.size
         children := bs.mapIdx fun i b => ⟨(frames[i]?.getD ⟨0,0,0,0⟩).origin,b⟩} }

instance : Layout Grid where
  intrinsic g xs := { minimum := g.preferred xs Intrinsics.minimum
                      natural := g.preferred xs Intrinsics.natural }
  layout := plan

instance : LawfulLayout Grid := .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Install a grid in the current writing direction, rejecting missing cells. -/
def node (g : Grid) (ns : List LayoutNode) : Result LayoutNode :=
  if ns.length = g.cells.size then
    .ok (.dynamic (fun e => {g with rtl := e.rtl}) ns)
  else .error (.invalidArgument "grid child count differs from cell count")

/-- Track counts survive measuring and allocation. -/
theorem geometry_count (g : Grid) (xs : Array Intrinsics) (c : Constraints) :
    (g.geometry xs c).x.lengths.length = g.columns.size ∧
    (g.geometry xs c).y.lengths.length = g.rows.size := by
  simp [geometry,horizontal,vertical,demands]

/-- The allocated track totals fit the real constrained parent size. -/
theorem geometry_fit (g : Grid) (xs : Array Intrinsics) (c : Constraints) :
    (g.geometry xs c).x.used ≤ (g.geometry xs c).size.w.units.toNat ∧
    (g.geometry xs c).y.used ≤ (g.geometry xs c).size.h.units.toNat := by
  have aux (ds : List Demand) (gap lo : Len) (hi : MaxLen) :
      let n := (resolve ds gap (capacity ds gap lo hi)).used
      n ≤ (hi.clamp lo ⟨n⟩).units.toNat := by
    have ht := resolve_bound ds gap (capacity ds gap lo hi)
    generalize (resolve ds gap (capacity ds gap lo hi)).used = k at *
    cases hi with
    | infinity =>
      change k ≤ (max lo (Len.mk k)).units.toNat
      have h : Len.mk k ≤ max lo (Len.mk k) := by coord_omega Len
      simpa using Int.toNat_le_toNat h
    | finite v =>
      change k ≤ v.units.toNat at ht
      change k ≤ (min v (max lo (Len.mk k))).units.toNat
      by_cases h : k = 0
      · simp [h]
      have hv : Len.mk k ≤ v := by change (k : Int) ≤ v.units; omega
      have hle : Len.mk k ≤ min v (max lo (Len.mk k)) := by coord_omega Len
      simpa using Int.toNat_le_toNat hle
  exact ⟨aux _ _ _ _,aux _ _ _ _⟩

/-- Valid cells select the measured number of tracks on either axis. -/
theorem valid_cell (g : Grid) (xs : Array Intrinsics) (c : Constraints)
    (v : GridCell) (hv : v ∈ g.cells) :
    v.Valid (g.geometry xs c).x.lengths.length (g.geometry xs c).y.lengths.length := by
  rw [(g.geometry_count xs c).1,(g.geometry_count xs c).2]
  exact g.valid v hv

/-- A cell's target has exactly its selected width and height, in both directions. -/
theorem Geometry.frame_size (r : Geometry) (rtl : Bool) (v : GridCell)
    (h : v.Valid r.x.lengths.length r.y.lengths.length) :
    (r.frame rtl v).size =
      ⟨⟨r.x.span v.column v.columns⟩,⟨r.y.span v.row v.rows⟩⟩ := by
  obtain ⟨hp,hx,hq,hy⟩ := h
  cases rtl <;>
    simp only [frame,rect,GRect.size,GRect.width,GRect.height,GSize.mk.injEq,
      r.x.span_eq hp hx,r.y.span_eq hq hy,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> apply congrArg Len.mk (a₁ := Len.units _) <;>
      simp only [Len.units_sub,Int.natCast_add] <;> omega

/-- Adjacent or separated spans always yield disjoint frames, including RTL. -/
theorem Geometry.apart (r : Geometry) (rtl : Bool) (a b : GridCell)
    (ha : a.Valid r.x.lengths.length r.y.lengths.length)
    (hb : b.Valid r.x.lengths.length r.y.lengths.length)
    (h : a.Apart b) (p : Point) :
    ¬ ((r.frame rtl a).contains p ∧ (r.frame rtl b).contains p) := by
  unfold GridCell.Valid at ha hb
  have ht :
      r.x.stop r.x.cuts (a.column+a.columns) ≤ r.x.start r.x.cuts b.column ∨
      r.x.stop r.x.cuts (b.column+b.columns) ≤ r.x.start r.x.cuts a.column ∨
      r.y.stop r.y.cuts (a.row+a.rows) ≤ r.y.start r.y.cuts b.row ∨
      r.y.stop r.y.cuts (b.row+b.rows) ≤ r.y.start r.y.cuts a.row := by
    rcases h with h|h|h|h
    · exact .inl (Nat.le_of_add_right_le (r.x.separate (by omega) h (by omega)))
    · exact .inr (.inl (Nat.le_of_add_right_le (r.x.separate (by omega) h (by omega))))
    · exact .inr (.inr (.inl (Nat.le_of_add_right_le (r.y.separate (by omega) h (by omega)))))
    · exact .inr (.inr (.inr (Nat.le_of_add_right_le (r.y.separate (by omega) h (by omega)))))
  cases rtl <;>
    simp only [frame,rect,GRect.contains,Len.le_iff,Len.lt_iff,Len.units_sub,
      Bool.false_eq_true,↓reduceIte] <;> omega

/-- Requested geometry for child index i. -/
def slot (g : Grid) (r : Geometry) (i : Nat) : Rect :=
  (g.cells[i]?.map (r.frame g.rtl)).getD ⟨0,0,0,0⟩

/-- Slot sizes are nonnegative, including zero targets for unassigned children. -/
theorem slot_nonneg (g : Grid) (xs : Array Intrinsics) (c : Constraints) (i : Nat) :
    let sz := (g.slot (g.geometry xs c) i).size
    0 ≤ sz.w ∧ 0 ≤ sz.h := by
  unfold slot
  cases h : g.cells[i]? with
  | none => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    rw [Geometry.frame_size _ _ _ (g.valid_cell xs c v (Array.mem_of_getElem? h))]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩

private theorem measured (ts : List LayoutNode) (e : LayoutEnv) (cs : Array Constraints)
    (a : LayoutBatch)
    (ok : ∀ i, ∀ h : i < a.boxes.size, (cs[i]?.getD .unbounded).Fits a.boxes[i].size) :
    let bs := ((ts.map (fun n => n.prepare e)).foldl (LayoutBatch.step cs) a).boxes
    bs.size = a.boxes.size + ts.length ∧
      ∀ i, ∀ h : i < bs.size, (cs[i]?.getD .unbounded).Fits bs[i].size := by
  induction ts generalizing a with
  | nil => exact ⟨rfl,ok⟩
  | cons t ts ih =>
    let b := LayoutBatch.step cs a (t.prepare e)
    have hn : ∀ i, ∀ h : i < b.boxes.size, (cs[i]?.getD .unbounded).Fits b.boxes[i].size := by
      intro i hi
      simp only [b,LayoutBatch.step,Array.size_push] at hi
      by_cases hl : i < a.boxes.size
      · simpa only [b,LayoutBatch.step,Array.getElem_push_lt hl] using ok i hl
      · have he : i = a.boxes.size := by omega
        subst i
        simpa only [b,LayoutBatch.step, Array.getElem_push_eq] using
          LinearStack.run_fits t e (cs[a.boxes.size]?.getD .unbounded) a.diagnostics
    have hh := ih b hn
    refine ⟨?_,hh.2⟩
    apply hh.1.trans
    simp only [List.length_cons]
    simp only [b,LayoutBatch.step,Array.size_push]
    omega

private theorem finish_frame (g : Grid) (xs : Array Intrinsics) (c : Constraints)
    (bs : Array Box) (len : bs.size = xs.size) (i : Nat) (hi : i < bs.size)
    (fit : ((g.plan xs c).proposals[i]?.getD .unbounded).Fits bs[i].size) :
    ((g.plan xs c).finish bs).children[i]?.map Placed.frame = some (g.slot (g.geometry xs c) i) := by
  have hx : i < xs.size := len ▸ hi
  have ht : (g.targets (g.geometry xs c) xs)[i]? = some (g.slot (g.geometry xs c) i) := by
    simp [targets,hx,slot]; rfl
  have hf : (Constraints.tight (g.slot (g.geometry xs c) i).size).Fits bs[i].size := by
    simpa [plan,LayoutPlan.checked,Array.getElem?_mapIdx,hx,ht] using fit
  have he := Constraints.constrain_eq hf
  rw [Constraints.constrain_tight] at he
  have hn := g.slot_nonneg xs c i
  have hs : bs[i].size = (g.slot (g.geometry xs c) i).size := by
    rw [← he]
    generalize (g.slot (g.geometry xs c) i).size = q at hn ⊢
    cases q
    simp only [GSize.mk.injEq]
    coord_omega Len
  simp only [plan,LayoutPlan.checked,Box.constrain_children,Array.getElem?_mapIdx,
    Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,ht,Placed.frame,hs]
  congr 1
  simp only [GRect.ofOriginSize,GRect.origin,GRect.size,GRect.width,GRect.height]
  generalize (g.slot (g.geometry xs c) i) = q
  cases q
  simp only [GRect.mk.injEq,true_and]
  coord_omega Len

/-- Geometry supplied to the grid by the actual layout driver. -/
def resolved (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints) : Geometry :=
  g.geometry (LinearStack.summaries ns e) c

/-- The actual output has the resolved size and the ordered target frames. -/
theorem actual (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints) :
    let b := layout (.ofLayout g ns) e c
    b.size = (g.resolved ns e c).size ∧ b.children.size = ns.length ∧
    ∀ i, i < ns.length → b.children[i]?.map Placed.frame =
      some (g.slot (g.resolved ns e c) i) := by
  let xs := LinearStack.summaries ns e
  let plan := g.plan xs c
  let bs := ((ns.map (fun n => n.prepare e)).foldl (LayoutBatch.step plan.proposals) {}).boxes
  have he : layout (.ofLayout g ns) e c = plan.finish bs := by
    unfold layout layoutPass LayoutNode.ofLayout LayoutNode.dynamic
    rw [LayoutNode.prepare]
    simp only [List.attach_map_val (f := fun t : LayoutNode => t.prepare e)]
    simp only [bs,xs,plan,LinearStack.summaries,LayoutNode.intrinsic,LayoutRule.prepare,
      List.map_map,Function.comp_def]
    rfl
  have hb := measured ns e plan.proposals {} (by simp)
  have hl : bs.size = ns.length := by simpa [bs] using hb.1
  dsimp only
  rw [he]
  refine ⟨?_,?_,?_⟩
  · simp only [plan,Grid.plan,LayoutPlan.checked,Box.constrain,resolved,xs,geometry,
      Constraints.constrain_idem]
  · simp [plan,Grid.plan,LayoutPlan.checked,hl]
  · intro i hi
    have hi' : i < bs.size := by omega
    exact g.finish_frame xs c bs (by simp [hl,xs,LinearStack.summaries]) i hi' (hb.2 i hi')

/-- The end of any valid span lies before the end of the entire track vector. -/
theorem Tracks.stop_le (t : Tracks) {j : Nat} (h : j ≤ t.lengths.length) :
    t.stop t.cuts j ≤ t.used := by
  rw [stop,t.cut_eq h,used]
  apply Nat.add_le_add
  · have := congrArg List.sum (List.take_append_drop j t.lengths)
    rw [List.sum_append] at this
    omega
  · exact Nat.mul_le_mul_left _ (by omega)

/-- The actual frame of every assigned child is the corresponding full span. -/
theorem placed (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints)
    {i : Nat} (hi : i < ns.length) {v : GridCell} (hv : g.cells[i]? = some v) :
    (layout (.ofLayout g ns) e c).children[i]?.map Placed.frame =
      some ((g.resolved ns e c).frame g.rtl v) := by
  rw [(g.actual ns e c).2.2 i hi]
  simp [slot,hv]

/-- Every pair of actual child frames is disjoint. Missing assignments from a raw
policy call produce empty frames. -/
theorem separated (g : Grid) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints) :
    (layout (.ofLayout g ns) e c).children.toList.Pairwise
      (fun a b => ∀ p, ¬ (a.frame.contains p ∧ b.frame.contains p)) := by
  let b := layout (.ofLayout g ns) e c
  have act := g.actual ns e c
  have hl : b.children.size = ns.length := act.2.1
  have frame (i : Nat) (hi : i < b.children.size) :
      b.children[i].frame = g.slot (g.resolved ns e c) i := by
    have hh : b.children[i]?.map Placed.frame = some _ := act.2.2 i (by omega)
    rwa [Array.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at hh
  change b.children.toList.Pairwise _
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij p
  simp only [Array.length_toList] at hi hj
  simp only [Array.getElem_toList,frame i hi,frame j hj,slot]
  cases hx : g.cells[i]? with
  | none => simp [GRect.contains, Len.lt_iff, Len.le_iff]; omega
  | some a =>
    cases hy : g.cells[j]? with
    | none => simp [GRect.contains, Len.lt_iff, Len.le_iff]
    | some y =>
      have ha := g.valid_cell (LinearStack.summaries ns e) c a (Array.mem_of_getElem? hx)
      have hb := g.valid_cell (LinearStack.summaries ns e) c y (Array.mem_of_getElem? hy)
      have hap : a.Apart y := by
        obtain ⟨hi',rfl⟩ := getElem?_eq_some_iff.mp hx
        obtain ⟨hj',rfl⟩ := getElem?_eq_some_iff.mp hy
        exact List.pairwise_iff_getElem.mp g.apart i j (by simpa) (by simpa) hij
      exact Geometry.apart _ _ _ _ ha hb hap p

/-- The checked public constructor uses the environment's direction. -/
theorem node_eq (g : Grid) (ns : List LayoutNode) (n : LayoutNode)
    (h : g.node ns = .ok n) (e : LayoutEnv) (c : Constraints) :
    layout n e c = layout (.ofLayout {g with rtl := e.rtl} ns) e c := by
  unfold node at h
  split at h
  · cases h
    unfold layout layoutPass LayoutNode.ofLayout LayoutNode.dynamic
    rw [LayoutNode.prepare,LayoutNode.prepare]
    rfl
  · contradiction

/-- A resolved cell lies within its grid even when track pressure collapses an axis. -/
theorem cell_inside (g : Grid) (xs : Array Intrinsics) (c : Constraints)
    (v : GridCell) (hv : v ∈ g.cells) :
    let r := g.geometry xs c
    r.frame g.rtl v ⊆ (⟨0,0,r.size.w,r.size.h⟩ : Rect) := by
  let r := g.geometry xs c
  have h : v.Valid r.x.lengths.length r.y.lengths.length := g.valid_cell xs c _ hv
  have hw : r.x.stop r.x.cuts (v.column + v.columns) ≤ r.size.w.units.toNat :=
    Nat.le_trans (Tracks.stop_le _ h.2.1) (g.geometry_fit xs c).1
  have hh : r.y.stop r.y.cuts (v.row + v.rows) ≤ r.size.h.units.toNat :=
    Nat.le_trans (Tracks.stop_le _ h.2.2.2) (g.geometry_fit xs c).2
  have hp : 0 ≤ r.size.w ∧ 0 ≤ r.size.h := (c.constrain_fits _).nonneg
  change 0 ≤ r.size.w.units ∧ 0 ≤ r.size.h.units at hp
  change r.frame g.rtl v ⊆ (⟨0,0,r.size.w,r.size.h⟩ : Rect)
  intro p hin
  cases he : g.rtl <;>
    simp only [he,Geometry.frame,Geometry.rect,GRect.contains,Len.le_iff,Len.lt_iff,
      Len.units_sub,Bool.false_eq_true,↓reduceIte] at hin ⊢ <;>
    change 0 ≤ p.x.units ∧ _ ∧ 0 ≤ p.y.units ∧ _ <;> omega

end Grid
end LeanGtk

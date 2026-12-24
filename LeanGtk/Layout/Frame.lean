import LeanGtk.Layout.Align

/-! # Frame modifiers, aspect ratio and safe areas (Plan.md §4.5 L-11, §5.4)

Logical insets are normalized separately before adding them. Proposals and resulting
boxes use the same resolved distances. A negative request cannot cancel another inset.
-/

namespace LeanGtk

/-- Logical edges, resolved to physical insets in the current layout direction. -/
structure EdgeInsets where
  /-- Distance at the top. On every side a negative distance counts as zero. -/
  top : Len := 0
  /-- Distance at the side where lines start: left, or right in a right-to-left layout. -/
  leading : Len := 0
  /-- Distance at the bottom. -/
  bottom : Len := 0
  /-- Distance at the side where lines end. -/
  trailing : Len := 0
  deriving Inhabited, Repr

/-- Request the same distance on every edge. -/
def EdgeInsets.uniform (d : Len) : EdgeInsets := ⟨d,d,d,d⟩

/-- Resolve direction and reject negative contributions by clamping each to zero. -/
def EdgeInsets.resolve (i : EdgeInsets) (rtl : Bool) : Insets :=
  ⟨max 0 i.top, max 0 (if rtl then i.leading else i.trailing),
    max 0 i.bottom, max 0 (if rtl then i.trailing else i.leading)⟩

/-- Every resolved contribution is nonnegative, on each edge (L-11). -/
theorem EdgeInsets.nonneg (i : EdgeInsets) (rtl : Bool) : (i.resolve rtl).Nonneg := by
  have nn (x : Len) : 0 ≤ max 0 x := by coord_omega Len
  exact ⟨nn _, nn _, nn _, nn _⟩

private def shrinkMax (x : MaxLen) (d : Len) : MaxLen :=
  match x with
  | .finite v => .finite (max 0 (v - d))
  | .infinity => .infinity

private theorem shrink_valid {x : MaxLen} {lo : Len} (h : x.admits lo) (d : Len) :
    (shrinkMax x d).admits (max 0 (lo - d)) := by
  cases x <;> simp only [shrinkMax, MaxLen.admits] at * <;> coord_omega Len

/-- Reserve the supplied physical insets, saturating finite dimensions at zero. -/
def Constraints.inset (c : Constraints) (i : Insets) : Constraints :=
  let w := i.left + i.right
  let h := i.top + i.bottom
  ⟨max 0 (c.minW - w), max 0 (c.minH - h), shrinkMax c.maxW w, shrinkMax c.maxH h,
    by coord_omega Len, by coord_omega Len, shrink_valid c.wValid w, shrink_valid c.hValid h⟩

/-- A content box surrounded by padding, border widths and safe-area reservations. -/
structure Padding where
  padding : EdgeInsets := {}
  border : EdgeInsets := {}
  safeArea : EdgeInsets := {}
  rtl : Bool := false
  deriving Inhabited

namespace Padding

/-- Actual physical distances reserved on the four sides of the child. -/
def insets (p : Padding) : Insets :=
  let a := p.padding.resolve p.rtl
  let b := p.border.resolve p.rtl
  let s := p.safeArea.resolve p.rtl
  ⟨a.top + b.top + s.top, a.right + b.right + s.right,
    a.bottom + b.bottom + s.bottom, a.left + b.left + s.left⟩

/-- The three normalized contributions have a nonnegative total (L-11). -/
theorem nonneg (p : Padding) : p.insets.Nonneg := by
  have a := p.padding.nonneg p.rtl
  have b := p.border.nonneg p.rtl
  have s := p.safeArea.nonneg p.rtl
  simp only [insets, GInsets.Nonneg] at *
  coord_omega Len

/-- The inner rectangle is empty when the reserved distances exceed the outer size. -/
def content (p : Padding) (bounds : Rect) : Rect := bounds.inset p.insets

/-- Padding can only shrink the occupied set of points, even for inverted bounds. -/
theorem content_subset (p : Padding) (bounds : Rect) : p.content bounds ⊆ bounds :=
  bounds.inset_subset p.nonneg

/-- Preferred outer size of a padded box. -/
def expand (p : Padding) (s : Size) : Size :=
  let i := p.insets
  ⟨s.w + (i.left + i.right), s.h + (i.top + i.bottom)⟩

/-- Position the child from the leading edge, including in empty frames. -/
def origin (p : Padding) (outer inner : Size) : Point :=
  let lead := if p.rtl then p.insets.right else p.insets.left
  ⟨leadingX p.rtl outer.w inner.w lead, p.insets.top⟩

instance : Layout Padding where
  intrinsic p xs :=
    let x := xs[0]?.getD {}
    { x with minimum := p.expand x.minimum, natural := p.expand x.natural }
  layout p xs c := LayoutPlan.checked xs c
    { proposals := xs.map fun _ => c.inset p.insets
      finish := fun bs =>
        let b := bs[0]?.getD { size := ⟨0,0⟩ }
        let size := c.constrain (p.expand b.size)
        { size, baseline := b.baseline.map (p.insets.top + ·)
          children := bs.map fun child => ⟨p.origin size child.size, child⟩ } }

instance : LawfulLayout Padding :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

private theorem room {hi : MaxLen} {lo d v : Len} (ok : (shrinkMax hi d).admits v)
    (pos : 0 < v) : v + d ≤ hi.clamp lo (v + d) := by
  cases hi <;> simp only [shrinkMax, MaxLen.admits, MaxLen.clamp, MaxLen.cap] at * <;>
    coord_omega Len

/-- A child obeying its inset proposal fits inside the reserved content rectangle.
When the insets exhaust an axis the proposal forces the child to be empty. -/
theorem child_fits (p : Padding) (c : Constraints) (b : Box)
    (ok : (c.inset p.insets).Fits b.size) :
    let s := c.constrain (p.expand b.size)
    (Placed.mk (p.origin s b.size) b).Fits (p.content ⟨0,0,s.w,s.h⟩) := by
  have hz : Coord.key (0 : Len) = 0 := rfl
  by_cases hw : 0 < b.size.w
  · by_cases hh : 0 < b.size.h
    · have w := room (lo := c.minW) ok.2.1 hw
      have h := room (lo := c.minH) ok.2.2.2 hh
      right
      simp only [origin, leadingX, Placed.frame, GRect.ofOriginSize, content, GRect.inset,
        Constraints.constrain, expand]
      split <;> coord_omega Len
    · left
      simp only [Placed.frame, GRect.ofOriginSize, GRect.IsEmpty]
      coord_omega Len
  · left
    simp only [Placed.frame, GRect.ofOriginSize, GRect.IsEmpty]
    coord_omega Len

end Padding

/-- Reserve independently specified padding, borders and safe-area distances. -/
def LayoutNode.insets (node : LayoutNode) (padding border safeArea : EdgeInsets := {}) :
    LayoutNode :=
  .dynamic (fun e => Padding.mk padding border safeArea e.rtl) [node]

/-- Add uniform logical padding. -/
def LayoutNode.padding (node : LayoutNode) (distance : Len) : LayoutNode :=
  node.insets (.uniform distance)

/-- Apply logical safe areas in the environment's layout direction. -/
def LayoutNode.safeAreaInsets (node : LayoutNode) (areas : EdgeInsets) : LayoutNode :=
  node.insets (safeArea := areas)

/-- An omitted maximum hugs the child. An explicit infinite maximum fills any
finite available space, falling back to the child's size on an unbounded axis. -/
inductive FrameLimit where
  /-- No limit of its own. The frame is as large as its child. -/
  | natural
  /-- At most this length, but never less than the minimum of the same axis. -/
  | finite (value : Len)
  /-- Take all the space that the parent offers. -/
  | infinity
  deriving Inhabited, Repr

/-- Axis limits for a frame. A fixed length wins over both optional limits, and
the incoming proposal always wins over the local preferences. -/
structure Frame where
  /-- Fixed width. `minWidth` and `maxWidth` then have no effect. -/
  width : Option Len := none
  /-- Fixed height. `minHeight` and `maxHeight` then have no effect. -/
  height : Option Len := none
  /-- Smallest width. -/
  minWidth : Len := 0
  /-- Smallest height. -/
  minHeight : Len := 0
  /-- Largest width. -/
  maxWidth : FrameLimit := .natural
  /-- Largest height. -/
  maxHeight : FrameLimit := .natural
  /-- Where the child stands if the frame is larger. -/
  alignment : Alignment := .center
  /-- Whether the layout runs from right to left. `.frame` takes it from the environment. -/
  rtl : Bool := false
  deriving Inhabited

private def axisLimits (lo : Len) (hi : MaxLen) (fixed : Option Len) (lower : Len)
    (upper : FrameLimit) : Len × MaxLen :=
  let small := hi.clamp lo lower
  match fixed, upper with
  | some x, _ => (hi.clamp lo x, .finite (hi.clamp lo x))
  | none, .finite x => (small, .finite (hi.clamp lo (max lower x)))
  | none, .natural => (small, hi)
  | none, .infinity =>
    match hi with
    | .finite x => (x, hi)
    | .infinity => (small, hi)

private theorem axis_valid (lo : Len) (hi : MaxLen) (fixed : Option Len) (lower : Len)
    (upper : FrameLimit) (nn : 0 ≤ lo) (valid : hi.admits lo) :
    let a := axisLimits lo hi fixed lower upper
    0 ≤ a.1 ∧ a.2.admits a.1 := by
  cases fixed <;> cases upper <;> cases hi <;>
    simp only [axisLimits, MaxLen.clamp, MaxLen.cap, MaxLen.admits, and_true] at * <;> coord_omega Len

/-- Intersect the requested interval with the parent proposal. When they do not
overlap, use the nearest endpoint of the parent interval. -/
def Frame.limits (f : Frame) (c : Constraints) : Constraints :=
  let w := axisLimits c.minW c.maxW f.width f.minWidth f.maxWidth
  let h := axisLimits c.minH c.maxH f.height f.minHeight f.maxHeight
  let hw := axis_valid _ _ f.width f.minWidth f.maxWidth c.wNonneg c.wValid
  let hh := axis_valid _ _ f.height f.minHeight f.maxHeight c.hNonneg c.hValid
  ⟨w.1, h.1, w.2, h.2, hw.1, hh.1, hw.2, hh.2⟩

private def wrap (xs : Array Intrinsics) (c proposal : Constraints) (outer : Size → Size)
    (place : Box → Box → Point) : LayoutPlan :=
  LayoutPlan.checked xs c
    { proposals := xs.map fun _ => proposal
      finish := fun bs =>
        let b := bs[0]?.getD { size := ⟨0,0⟩ }
        let parent : Box := { size := c.constrain (outer b.size) }
        { parent with
          baseline := b.baseline.map ((place parent b).y + ·)
          children := bs.map fun child => ⟨place parent child, child⟩ } }

instance : Layout Frame where
  intrinsic f xs :=
    let x := xs[0]?.getD {}
    let limits := f.limits .unbounded
    { x with minimum := limits.constrain x.minimum, natural := limits.constrain x.natural }
  layout f xs c :=
    let limits := f.limits c
    wrap xs c limits.loosen limits.constrain (f.alignment.origin f.rtl)

instance : LawfulLayout Frame :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Set fixed dimensions, bounds or both, aligning the child in any remaining space. -/
def LayoutNode.frame (node : LayoutNode) (width height : Option Len := none)
    (minWidth minHeight : Len := 0) (maxWidth maxHeight : FrameLimit := .natural)
    (alignment : Alignment := .center) : LayoutNode :=
  .dynamic (fun e =>
    Frame.mk width height minWidth minHeight maxWidth maxHeight alignment e.rtl) [node]

/-- Move a child without changing its allocated size. Positive x moves toward trailing. -/
structure Offset where
  delta : Point
  rtl : Bool := false
  deriving Inhabited

instance : Layout Offset where
  intrinsic _ xs := xs[0]?.getD {}
  layout a xs c := wrap xs c c id fun parent child =>
    ⟨leadingX a.rtl parent.w child.w a.delta.x, a.delta.y⟩

instance : LawfulLayout Offset :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Offset the displayed content, keeping its layout footprint. -/
def LayoutNode.offset (node : LayoutNode) (delta : Point) : LayoutNode :=
  .dynamic (fun e => Offset.mk delta e.rtl) [node]

/-- Fit a child to a width-to-height ratio. Nonpositive ratios request a square.
The parent keeps its required minimum size and aligns the child in unused space. -/
structure AspectRatio where
  ratio : Rat
  alignment : Alignment := .center
  rtl : Bool := false
  deriving Inhabited

/-- With finite limits fit the largest proportional rectangle. On two unbounded
axes enclose both the intrinsic dimensions and the incoming minima. Round once per
axis to the nearest logical subpixel. -/
def AspectRatio.fit (a : AspectRatio) (c : Constraints) (preferred : Size) : Size :=
  let r := if 0 < a.ratio then a.ratio else 1
  let h := match c.maxW, c.maxH with
    | .finite w, .finite h => min (w.toRat / r) h.toRat
    | .finite w, .infinity => w.toRat / r
    | .infinity, .finite h => h.toRat
    | .infinity, .infinity =>
      max ((max c.minW preferred.w).toRat / r) (max c.minH preferred.h).toRat
  c.loosen.constrain ⟨.ofRat (h * r), .ofRat h⟩

instance : Layout AspectRatio where
  intrinsic a xs :=
    let x := xs[0]?.getD {}
    { x with minimum := a.fit .unbounded x.minimum, natural := a.fit .unbounded x.natural }
  layout a xs c :=
    let size := a.fit c (xs[0]?.getD ({} : Intrinsics)).natural
    wrap xs c (.tight size) id (a.alignment.origin a.rtl)

instance : LawfulLayout AspectRatio :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Proportional fit, with optional alignment when the proposal forces letterboxing. -/
def LayoutNode.aspectRatio (node : LayoutNode) (ratio : Rat)
    (alignment : Alignment := .center) : LayoutNode :=
  .dynamic (fun e => AspectRatio.mk ratio alignment e.rtl) [node]

end LeanGtk

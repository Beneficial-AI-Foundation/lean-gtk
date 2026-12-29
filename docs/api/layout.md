<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Layout

Sizes and positions are exact: a `Len` is a whole number of 1/64 logical pixels. The stacks and
`.frame` of [Views](view.md) cover most needs. A layout of your own is an instance of `Layout`;
`Layout.clamped` makes any layout safe to use without a proof.

[All pages](README.md)

## LeanGtk.Core.Len

Defined in [LeanGtk/Core/Len.lean](../../LeanGtk/Core/Len.lean).

### `Len`

```lean
structure Len : Type
```

A logical length: `units` counts 1/64 logical pixel (Plan.md §3.5).

- `units : Int` — The length in 1/64 logical pixel.

### `Len.ofPx`

```lean
def Len.ofPx (n : Int) : Len
```

Whole logical pixels as a length.

### `Len.toRat`

```lean
def Len.toRat (x : Len) : Rat
```

The exact value of a length in logical pixels.

### `Len.ofRat`

```lean
def Len.ofRat (q : Rat) : Len
```

The nearest length to `q` logical pixels (nearest 1/64 px, halves upwards).

## LeanGtk.Core.Geom

Defined in [LeanGtk/Core/Geom.lean](../../LeanGtk/Core/Geom.lean).

### `GPoint`

```lean
structure GPoint (α : Type) : Type
```

A point with coordinates in `α`.

- `x : α` — Horizontal coordinate (grows rightwards).
- `y : α` — Vertical coordinate (grows downwards).

### `GSize`

```lean
structure GSize (α : Type) : Type
```

A size (width, height) in `α`.

- `w : α` — Width.
- `h : α` — Height.

### `GRect`

```lean
structure GRect (α : Type) : Type
```

A half-open rectangle `[x0, x1) × [y0, y1)` given by its corners.

- `x0 : α` — Left edge (inclusive).
- `y0 : α` — Top edge (inclusive).
- `x1 : α` — Right edge (exclusive).
- `y1 : α` — Bottom edge (exclusive).

### `Point`

```lean
abbrev Point : Type := GPoint Len
```

A logical point (`Len` coordinates).

### `Size`

```lean
abbrev Size : Type := GSize Len
```

A logical size.

### `Rect`

```lean
abbrev Rect : Type := GRect Len
```

A logical rectangle.

## LeanGtk.Core.Scale

Defined in [LeanGtk/Core/Scale.lean](../../LeanGtk/Core/Scale.lean).

### `Scale`

```lean
structure Scale : Type
```

A device scale factor: one logical pixel is `factor` device pixels.

- `factor : Rat` — Device pixels per logical pixel.
- `pos : 0 < factor` — The factor is positive.

### `Scale.one`

```lean
def Scale.one : Scale
```

Scale 1.

### `Scale.ofRat?`

```lean
def Scale.ofRat? (q : Rat) : Option Scale
```

A scale from a rational factor, if it is positive.

## LeanGtk.Layout.Frame

Defined in [LeanGtk/Layout/Frame.lean](../../LeanGtk/Layout/Frame.lean).

### `EdgeInsets`

```lean
structure EdgeInsets : Type
```

Logical edges, resolved to physical insets in the current layout direction.

- `top : Len := 0` — Distance at the top. On every side a negative distance counts as zero.
- `leading : Len := 0` — Distance at the side where lines start: left, or right in a right-to-left layout.
- `bottom : Len := 0` — Distance at the bottom.
- `trailing : Len := 0` — Distance at the side where lines end.

### `EdgeInsets.uniform`

```lean
def EdgeInsets.uniform (d : Len) : EdgeInsets
```

Request the same distance on every edge.

### `FrameLimit`

```lean
inductive FrameLimit : Type
```

An omitted maximum hugs the child. An explicit infinite maximum fills any
finite available space, falling back to the child's size on an unbounded axis.

- `.natural` — No limit of its own. The frame is as large as its child.
- `.finite (value : Len)` — At most this length, but never less than the minimum of the same axis.
- `.infinity` — Take all the space that the parent offers.

### `Frame`

```lean
structure Frame : Type
```

Axis limits for a frame. A fixed length wins over both optional limits, and
the incoming proposal always wins over the local preferences.

- `width : Option Len := none` — Fixed width. `minWidth` and `maxWidth` then have no effect.
- `height : Option Len := none` — Fixed height. `minHeight` and `maxHeight` then have no effect.
- `minWidth : Len := 0` — Smallest width.
- `minHeight : Len := 0` — Smallest height.
- `maxWidth : FrameLimit := FrameLimit.natural` — Largest width.
- `maxHeight : FrameLimit := FrameLimit.natural` — Largest height.
- `alignment : Alignment := Alignment.center` — Where the child stands if the frame is larger.
- `rtl : Bool := false` — Whether the layout runs from right to left. `.frame` takes it from the environment.

## LeanGtk.Layout.Align

Defined in [LeanGtk/Layout/Align.lean](../../LeanGtk/Layout/Align.lean).

### `HorizontalAlignment`

```lean
inductive HorizontalAlignment : Type
```

A horizontal guide, in logical units from the leading edge.

- `.leading` — Align the sides where lines start.
- `.center` — Align the middles.
- `.trailing` — Align the sides where lines end.
- `.guide (position : Box → Len)` — Align a line of your own. `position` gives its distance from the leading edge, for the parent and for the child.

### `VerticalAlignment`

```lean
inductive VerticalAlignment : Type
```

A vertical guide, in logical units from the top edge.

- `.top` — Align the top edges.
- `.center` — Align the middles.
- `.bottom` — Align the bottom edges.
- `.baseline` — Align the text baselines. A box without a baseline uses its bottom edge.
- `.guide (position : Box → Len)` — Align a line of your own. `position` gives its distance from the top edge, for the parent and for the child.

### `Alignment`

```lean
structure Alignment : Type
```

A pair of guides for positioning one box relative to another.

- `horizontal : HorizontalAlignment := HorizontalAlignment.center` — Position from side to side.
- `vertical : VerticalAlignment := VerticalAlignment.center` — Position from top to bottom.

## LeanGtk.Layout.Grid

Defined in [LeanGtk/Layout/Grid.lean](../../LeanGtk/Layout/Grid.lean).

### `GridTrack`

```lean
inductive GridTrack : Type
```

One track on either grid axis. Fractional weights are nonnegative.

- `.fixed (length : Len)` — This length. It shrinks only if the grid has too little space.
- `.auto` — As long as its cells ask for.
- `.fraction (weight : Nat)` — A share of the space that the other tracks leave, in proportion to `weight`.

### `GridCell`

```lean
structure GridCell : Type
```

A rectangular cell, indexed from zero, with positive row and column counts.

- `column : Nat` — First column, counted from zero.
- `row : Nat` — First row, counted from zero.
- `columns : Nat := 1` — Number of columns that the cell covers. At least 1.
- `rows : Nat := 1` — Number of rows that the cell covers. At least 1.

### `Grid`

```lean
structure Grid : Type
```

A checked grid configuration. Cells are in child order.

- `columns : Array GridTrack` — The columns, from the leading side.
- `rows : Array GridTrack` — The rows, from top to bottom.
- `cells : Array GridCell` — The place of each child, in child order. Cells may not overlap.
- `columnGap : Len := 0` — Space between columns. A negative gap counts as zero, and gaps shrink if the space is too small.
- `rowGap : Len := 0` — Space between rows, with the same rules.
- `rtl : Bool := false` — Whether the columns run from right to left. `Grid.node` takes it from the environment.
- `valid : ∀ (x : GridCell), x ∈ cells → GridCell.Valid columns.size rows.size x` — A proof.
- `apart : List.Pairwise GridCell.Apart cells.toList` — A proof.

### `Grid.checked`

```lean
def Grid.checked (columns rows : Array GridTrack) (cells : Array GridCell)
    (columnGap rowGap : Len := 0) : Result Grid
```

Validate explicit placements once, before any layout passes.

## LeanGtk.Layout.Constraints

Defined in [LeanGtk/Layout/Constraints.lean](../../LeanGtk/Layout/Constraints.lean).

### `MaxLen`

```lean
inductive MaxLen : Type
```

A finite upper bound or an unrestricted axis, with no numeric sentinel.

- `.finite (value : Len)` — At most this length, which is itself allowed.
- `.infinity` — No upper bound.

### `Constraints`

```lean
structure Constraints : Type
```

A parent's layout proposal. The maximum on either axis may be unbounded.

- `minW : Len` — Smallest width. Never negative.
- `minH : Len` — Smallest height. Never negative.
- `maxW : MaxLen` — Largest width. Never below `minW`.
- `maxH : MaxLen` — Largest height. Never below `minH`.
- `wNonneg : 0 ≤ minW` — A proof.
- `hNonneg : 0 ≤ minH` — A proof.
- `wValid : maxW.admits minW` — A proof.
- `hValid : maxH.admits minH` — A proof.

### `Constraints.unbounded`

```lean
def Constraints.unbounded : Constraints
```

Natural-size layout with no upper bounds.

### `Constraints.tight`

```lean
def Constraints.tight (s : Size) : Constraints
```

Fix both axes to a nonnegative size, treating a negative dimension as zero.

### `Constraints.loose`

```lean
def Constraints.loose (s : Size) : Constraints
```

A finite space in which a child may shrink to zero.

## LeanGtk.Layout.Box

Defined in [LeanGtk/Layout/Box.lean](../../LeanGtk/Layout/Box.lean).

### `Placed`

```lean
structure Placed (α : Type) : Type
```

A child and the origin assigned to it by its parent.

- `origin : Point` — Top left corner of the child, relative to that of the parent.
- `box : α` — The child.

### `Box`

```lean
structure Box : Type
```

A laid-out subtree, with an optional distance from the top edge to the baseline,
children in layout order, and separate overflow and clipping flags.

- `size : Size` — Width and height in logical pixels.
- `baseline : Option Len := none` — Distance from the top edge to the baseline of the text. `none` if there is no text line to align with.
- `children : Array (Placed Box) := #[]` — The placed children, in layout order.
- `overflow : Bool := false` — The content does not fit into the size. This is a diagnostic and does not cut anything.
- `clip : Bool := false` — Cut the children to this box, for painting and for pointer input.
- `scrollPosition : Option Len := none` — Preserved viewport position when an animated first child moves independently of its allocated slot. Ordinary boxes infer it from placement.

## LeanGtk.Layout.Target

Defined in [LeanGtk/Layout/Target.lean](../../LeanGtk/Layout/Target.lean).

### `Target.minimum`

```lean
def Target.minimum : Len
```

Each axis of a minimum target is 24 logical pixels.

### `LayoutNode.minimumTarget`

```lean
def LayoutNode.minimumTarget (child : LayoutNode) (alignment : Alignment := Alignment.center)
    : LayoutNode
```

Wrap a visual child in a target-sized frame. Keep its original alignment
relative to the leading edge, including under right-to-left layout.

### `Target.Admits`

```lean
def Target.Admits (c : Constraints) : Prop
```

Both parent maxima allow a minimum target.

### `Target.Meets`

```lean
def Target.Meets (s : Size) : Prop
```

The outer logical box supplies the required hit area.

### `Target.incompatible`

```lean
def Target.incompatible : Error
```

The parent has no solution meeting both size laws.

### `Target.outside`

```lean
def Target.outside : Error
```

An externally supplied measurement does not fit the original proposal.

### `Target.undersized`

```lean
def Target.undersized : Error
```

An externally supplied hit box undershoots the minimum on at least one axis.

### `Target.check`

```lean
def Target.check (c : Constraints) (b : Box) : Result Unit
```

Validate an existing target without rerunning layout.

### `Target.place`

```lean
def Target.place (child : LayoutNode) (e : LayoutEnv) (c : Constraints)
    (alignment : Alignment := Alignment.center) : Result LayoutPass
```

Reject an incompatible proposal before measuring. Retain the complete original
layout result on success, including child positions and overflow diagnostics.

## LeanGtk.Layout.Node

Defined in [LeanGtk/Layout/Node.lean](../../LeanGtk/Layout/Node.lean).

### `LayoutEnv`

```lean
structure LayoutEnv : Type
```

Context supplied to environment-dependent node constructors.

- `rtl : Bool := false` — Whether the layout runs from right to left.
- `textScale : Rat := 1` — Factor for text sizes.

### `Intrinsics`

```lean
structure Intrinsics : Type
```

One summary combines both intrinsic queries on both axes.

- `minimum : Size := { w := 0, h := 0 }` — The size that a stack reserves before it gives space to others.
- `natural : Size := { w := 0, h := 0 }` — The size wanted if there is enough space.
- `flex : Nat := 0` — Share of the space left in a stack once every child has its natural size. Zero takes none.
- `priority : Int := 0` — In a stack with too little space, children with a higher number reach their natural size first.

### `LayoutPlan`

```lean
structure LayoutPlan : Type
```

The two phases of a local layout decision.

- `proposals : Array Constraints` — The constraints for each child, in child order.
- `finish : Array Box → Box` — Build the box of the container from the boxes of the children.

### `LayoutPlan.Sound`

```lean
structure LayoutPlan.Sound (plan : LayoutPlan) (xs : Array Intrinsics) (c : Constraints) : Prop
```

The three local obligations of a layout policy.

- `size_within : ∀ (bs : Array Box), c.Fits (plan.finish bs).size` — A proof.
- `children_inside : ∀ (bs : Array Box) (p : Placed Box), p ∈ (plan.finish bs).children → p.Fits (plan.finish bs).bounds ∨ (plan.finish bs).overflow = true` — A proof.
- `each_child_once : plan.proposals.size = xs.size ∧ ∀ (bs : Array Box), Array.map Placed.box (plan.finish bs).children = bs` — A proof.

### `Layout`

```lean
class Layout (α : Type) : Type
```

A container or leaf policy. Intrinsics can be queried without running layout.

- `intrinsic : α → Array Intrinsics → Intrinsics := fun x x_1 => { }` — The size to ask the parent for, from the sizes that the children ask for. The default asks for nothing.
- `layout : α → Array Intrinsics → Constraints → LayoutPlan` — Decide the layout from the children's sizes and the parent's constraints.

### `LawfulLayout`

```lean
class LawfulLayout (α : Type) [Layout α] : Prop
```

A direct implementation proves all local laws, including preservation of order.

- `size_within : ∀ (self : α) (xs : Array Intrinsics) (c : Constraints) (bs : Array Box), c.Fits ((Layout.layout self xs c).finish bs).size` — A proof.
- `children_inside : ∀ (self : α) (xs : Array Intrinsics) (c : Constraints) (bs : Array Box) (p : Placed Box), p ∈ ((Layout.layout self xs c).finish bs).children → p.Fits ((Layout.layout self xs c).finish bs).bounds ∨ ((Layout.layout self xs c).finish bs).overflow = true` — A proof.
- `each_child_once : ∀ (self : α) (xs : Array Intrinsics) (c : Constraints), (Layout.layout self xs c).proposals.size = xs.size ∧ ∀ (bs : Array Box), Array.map Placed.box ((Layout.layout self xs c).finish bs).children = bs` — A proof.

### `Layout.clamped`

```lean
structure Layout.clamped (α : Type) : Type
```

Adapt a user policy without requiring local proofs.

- `value : α` — The layout to make safe.

### `LayoutPlan.checked`

```lean
def LayoutPlan.checked (xs : Array Intrinsics) (c : Constraints) (raw : LayoutPlan) : LayoutPlan
```

Preserve origins by index, discard invented children, restore missing children
at the origin, and normalize sizes and overflow. Missing proposals inherit loose bounds.

### `LayoutRule`

```lean
structure LayoutRule : Type
```

Erase the policy type when mixing different containers in one layout tree.

- `intrinsic : LayoutEnv → Array Intrinsics → Intrinsics` — As `Layout.intrinsic`, with the environment.
- `plan : LayoutEnv → Array Intrinsics → Constraints → LayoutPlan` — As `Layout.layout`, with the environment.
- `sound : ∀ (e : LayoutEnv) (xs : Array Intrinsics) (c : Constraints), (plan e xs c).Sound xs c` — A proof.

### `LayoutNode`

```lean
inductive LayoutNode : Type
```

An ordered tree of lawful policies, including checked user layouts.

- `.mk (rule : LayoutRule) (children : List LayoutNode)` — A layout and the children that it places.

### `LayoutNode.dynamic`

```lean
def LayoutNode.dynamic {α : Type} [Layout α] [LawfulLayout α] (self : LayoutEnv → α)
    (children : List LayoutNode := []) : LayoutNode
```

Resolve a policy against the layout environment.

### `LayoutNode.ofLayout`

```lean
def LayoutNode.ofLayout {α : Type} [Layout α] [LawfulLayout α] (self : α)
    (children : List LayoutNode := []) : LayoutNode
```

Use a constant policy.

### `LayoutNode.measured`

```lean
def LayoutNode.measured (summary : LayoutEnv → Intrinsics)
    (measure : LayoutEnv → Constraints → Box) : LayoutNode
```

A leaf may compute height and baseline from its actual width proposal.

### `LayoutNode.leaf`

```lean
def LayoutNode.leaf (summary : Intrinsics) (baseline : Option Len := none) : LayoutNode
```

A leaf requesting its natural size with optional baseline.

### `LayoutNode.children`

```lean
def LayoutNode.children : LayoutNode → List LayoutNode
```

The children that a layout places.

<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Views

A view is a block of nodes that send messages of type `μ`. Containers take the block as their
first argument; modifiers wrap or change what stands before them.

[All pages](README.md)

## LeanGtk.View.Basic

Defined in [LeanGtk/View/Basic.lean](../../LeanGtk/View/Basic.lean).

### `ViewM`

```lean
structure ViewM (μ α : Type) : Type
```

Pure builder state. The array belongs to the current block and receives its siblings.

- `run : Array (Node μ) → α × Array (Node μ)` — Append the block's nodes to the array and return the block's result.

### `View`

```lean
abbrev View (μ : Type) : Type := ViewM μ PUnit
```

A block of views emitting messages of type `μ`. Write its loops with `for` or `ForEach`. In a block with tens
of thousands of rounds, `foldlM`, `foldrM` and `Nat.forM` can overflow the stack.

### `Group`

```lean
def Group {μ : Type} (content : ViewM μ PUnit) : View μ
```

Supply the expected monad for a bare block without adding an identity level.

## LeanGtk.View.Builder

Defined in [LeanGtk/View/Builder.lean](../../LeanGtk/View/Builder.lean).

### `VStack`

```lean
def VStack {μ : Type} (content : ViewM μ PUnit) (spacing : Len := 8)
    (alignment : HorizontalAlignment := HorizontalAlignment.center) : View μ
```

Vertical stack with a horizontal cross-axis guide.

### `HStack`

```lean
def HStack {μ : Type} (content : ViewM μ PUnit) (spacing : Len := 8)
    (alignment : VerticalAlignment := VerticalAlignment.center) : View μ
```

Horizontal stack with a vertical cross-axis guide.

### `ZStack`

```lean
def ZStack {μ : Type} (content : ViewM μ PUnit) (alignment : Alignment := Alignment.center) : View μ
```

Depth stack, back to front in declaration order.

### `View.Grid`

```lean
def View.Grid {μ : Type} (content : ViewM μ PUnit) (grid : Option Grid := none) : View μ
```

Also written `Grid`.

A checked grid description or, when omitted, the automatic single-column layout.
The grid layout policy checks that the number of children matches the declared cells.

### `ScrollView`

```lean
def ScrollView {μ : Type} (content : ViewM μ PUnit) : View μ
```

A clipped scroll content block. Offset handling belongs to the retained viewport.

## LeanGtk.View.Primitives

Defined in [LeanGtk/View/Primitives.lean](../../LeanGtk/View/Primitives.lean).

### `Text`

```lean
def Text {μ : Type} (s : String) : View μ
```

A label with inherited typography.

### `Button`

```lean
def Button {μ α : Type} [TapAction α μ] (label : String) (action : α) : View μ
```

A labelled button sending its message on activation.

### `TextField`

```lean
def TextField {μ : Type} (label : String) (text : Binding String μ) : View μ
```

A field showing the current bound value. Its handler emits edits for later dispatch.

### `View.Image`

```lean
def View.Image {μ : Type} (image : Image) (label : Option String := none) : View μ
```

Also written `Image`.

A decoded image and optional accessibility label.

### `View.Spacer`

```lean
def View.Spacer {μ : Type} (minimum : Size := { w := 0, h := 0 }) (weight : Nat := 1) : View μ
```

Also written `Spacer`.

A blank flexible child with a minimum size and a weight for surplus space.

## LeanGtk.View.ForEach

Defined in [LeanGtk/View/ForEach.lean](../../LeanGtk/View/ForEach.lean).

### `ForEach`

```lean
def ForEach {ρ α κ μ : Type} [ForIn Id ρ α] [Storable κ] (items : ρ) (key : α → κ)
    (content : α → ViewM μ PUnit) : View μ
```

Emit one keyed child per item, in iteration order. An empty or multi-root
item gets a group so its key still names exactly one child.

## LeanGtk.View.Modifiers

Defined in [LeanGtk/View/Modifiers.lean](../../LeanGtk/View/Modifiers.lean).

### `ViewM.insets`

```lean
def ViewM.insets {μ : Type} (v : ViewM μ PUnit) (edges : EdgeInsets) : View μ
```

Wrap the block in directional edge insets.

### `ViewM.padding`

```lean
def ViewM.padding {μ : Type} (v : ViewM μ PUnit) (distance : Len) : View μ
```

Request the same inset on all four sides.

### `ViewM.frame`

```lean
def ViewM.frame {μ : Type} (v : ViewM μ PUnit) (width height : Option Len := none)
    (minWidth minHeight : Len := 0) (maxWidth maxHeight : FrameLimit := FrameLimit.natural)
    (alignment : Alignment := Alignment.center) : View μ
```

Align the block inside fixed dimensions or a minimum and maximum range.

### `ViewM.background`

```lean
def ViewM.background {μ : Type} (v : ViewM μ PUnit) (color : ColorValue) : View μ
```

Set the background fill of each emitted node.

### `ViewM.foreground`

```lean
def ViewM.foreground {μ : Type} (v : ViewM μ PUnit) (color : ColorValue) : View μ
```

Set the foreground color of each emitted node.

### `ViewM.font`

```lean
def ViewM.font {μ : Type} (v : ViewM μ PUnit) (style : Font) : View μ
```

Select a semantic font for the block.

### `ViewM.monospacedDigits`

```lean
def ViewM.monospacedDigits {μ : Type} (v : ViewM μ PUnit) : View μ
```

Request equal advances for digits.

### `ViewM.opacity`

```lean
def ViewM.opacity {μ : Type} (v : ViewM μ PUnit) (amount : Rat) : View μ
```

Store normalized opacity, saturated to [0,1] and rounded to the nearest byte.

### `ViewM.hidden`

```lean
def ViewM.hidden {μ : Type} (v : ViewM μ PUnit) (flag : Bool := true) : View μ
```

Hide drawing while retaining the node's layout slot.

### `ViewM.pointer`

```lean
def ViewM.pointer {μ : Type} (v : ViewM μ PUnit) (shape : PointerShape) : View μ
```

Give the mouse pointer this shape while it is over the block. The innermost view that names a
shape wins. While a button is held, the view that was pressed decides, wherever the pointer is.

### `ViewM.pointerAt`

```lean
def ViewM.pointerAt {μ : Type} (v : ViewM μ PUnit) (shape : Point → Option PointerShape) : View μ
```

Choose the shape of the mouse pointer by its place, for a view that draws several things itself.
The place is in logical pixels from the upper left corner of the view. Where `shape` says `none`, the
views around this one decide. While a button is held on this view, places outside its frame are asked
for too.

### `ViewM.disabled`

```lean
def ViewM.disabled {μ : Type} (v : ViewM μ PUnit) (flag : Bool := true) : View μ
```

Mark the node unavailable for interaction. Its handlers remain part of the view.

### `ViewM.clipped`

```lean
def ViewM.clipped {μ : Type} (v : ViewM μ PUnit) (flag : Bool := true) : View μ
```

Clip descendant drawing to the node bounds.

### `ViewM.overlay`

```lean
def ViewM.overlay {μ : Type} (v decoration : ViewM μ PUnit)
    (alignment : Alignment := Alignment.center) : View μ
```

Paint an aligned decoration after the primary block.

### `ViewM.backgroundView`

```lean
def ViewM.backgroundView {μ : Type} (v decoration : ViewM μ PUnit)
    (alignment : Alignment := Alignment.center) : View μ
```

Paint a view behind the primary block, retaining back-to-front order.

### `ViewM.id`

```lean
def ViewM.id {μ α : Type} [Storable α] (v : ViewM μ PUnit) (key : α) : View μ
```

Assign a serializable sibling key once to the whole block.

### `ViewM.accessibilityLabel`

```lean
def ViewM.accessibilityLabel {μ : Type} (v : ViewM μ PUnit) (label : String) : View μ
```

Replace the spoken label.

### `ViewM.onTap`

```lean
def ViewM.onTap {μ α : Type} [TapAction α μ] (v : ViewM μ PUnit) (action : α) : View μ
```

Register the message sent on activation. A tap on a view lasts at most 250 ms and moves at most 8
pixels. A button has no such limits: it acts whenever the mouse button is released over it.

### `ViewM.onHover`

```lean
def ViewM.onHover {μ : Type} (v : ViewM μ PUnit) (handler : Bool → μ) : View μ
```

Register a handler receiving true on entry and false on exit.

### `ViewM.onMagnify`

```lean
def ViewM.onMagnify {μ : Type} (v : ViewM μ PUnit) (handler : MagnifyEvent → μ) : View μ
```

Register a handler for the pinch gesture of a trackpad. The innermost view under the mouse pointer
that has one gets the whole gesture: `began`, any number of `changed`, and always one `ended` or
`cancelled`, also if the window loses the focus or the view goes away. The place is in logical pixels
from the upper left corner of the view. `MagnifyEvent.zoom` gives the new scale.

A view does not get clicks, hover or scrolling by this. A pinch that begins while a mouse button is
held goes to nobody.

## LeanGtk.View.Offset

Defined in [LeanGtk/View/Offset.lean](../../LeanGtk/View/Offset.lean).

### `ViewM.offset`

```lean
def ViewM.offset {μ : Type} (v : ViewM μ PUnit) (byPoint : Point) : View μ
```

Translate each emitted root by the given displacement. Repeated offsets
add. Keep a zero declaration when animating back to the original position.

### `View.offset`

```lean
abbrev View.offset {μ : Type} (v : View μ) (byPoint : Point) : View μ := ViewM.offset v byPoint
```

Namespace form of the offset modifier.

## LeanGtk.View.Theme

Defined in [LeanGtk/View/Theme.lean](../../LeanGtk/View/Theme.lean).

### `ViewM.theme`

```lean
def ViewM.theme {μ : Type} (v : ViewM μ PUnit) (theme : Theme) : View μ
```

Select the appearance of a block, without introducing a layout wrapper.

### `ViewM.tint`

```lean
def ViewM.tint {μ : Type} (v : ViewM μ PUnit) (token : ColorToken) : View μ
```

Set the inherited tint for controls in the current block.

### `ViewM.buttonStyle`

```lean
def ViewM.buttonStyle {μ : Type} (v : ViewM μ PUnit) (style : ButtonStyle) : View μ
```

Set the default button appearance for this subtree.

## LeanGtk.View.Environment

Defined in [LeanGtk/View/Environment.lean](../../LeanGtk/View/Environment.lean).

### `ViewM.environment`

```lean
def ViewM.environment {μ α : Type} [Storable α] (v : ViewM μ PUnit) (k : EnvKey α) (x : α) : View μ
```

Override the key on every root emitted by the block. Repeated modifiers on
the same node are applied in order, with the last setting taking precedence.

## LeanGtk.View.Binding

Defined in [LeanGtk/View/Binding.lean](../../LeanGtk/View/Binding.lean).

### `Update`

```lean
abbrev Update (σ : Type) : Type := σ → σ
```

Simple applications handle a message by transforming the current model.

### `Binding`

```lean
structure Binding (α μ : Type) : Type
```

Current value and the message to send on an edit.

- `get : α` — The value to show.
- `set : α → μ` — The message for an edit to a new value.

### `Binding.Iso`

```lean
structure Binding.Iso (α β : Type) : Type
```

A reversible conversion between the stored and displayed values.

- `forward : α → β` — From the stored to the displayed value.
- `inverse : β → α` — From the displayed back to the stored value.
- `left : ∀ (a : α), inverse (forward a) = a` — A proof.
- `right : ∀ (b : β), forward (inverse b) = b` — A proof.

### `Binding.ofLens`

```lean
def Binding.ofLens {σ α : Type} (l : Lens σ α) [LawfulLens l] (s : σ) : Binding α (Update σ)
```

Read from the snapshot, but apply the edit to the model at dispatch time.

### `Binding.field`

```lean
def Binding.field {α β μ : Type} (b : Binding α μ) (l : Lens α β) [LawfulLens l] : Binding β μ
```

Focus a message binding on a field of its current value. For queued edits
to nested state, compose lenses before calling `ofLens` to read siblings at dispatch.

### `Binding.map`

```lean
def Binding.map {α β μ : Type} (b : Binding α μ) (i : Binding.Iso α β) : Binding β μ
```

Present an isomorphic value, reversing the conversion for edits.

### `Binding.index`

```lean
def Binding.index {α μ : Type} (b : Binding (Array α) μ) (i : Nat) : Option (Binding α μ)
```

An absent index supplies no binding. An existing index retains the other elements.

### `Binding.some`

```lean
def Binding.some {α μ : Type} (b : Binding (Option α) μ) : Option (Binding α μ)
```

Focus a present value, leaving an absent value without an editor.

## LeanGtk.Dev.ViewMacros

Defined in [LeanGtk/Dev/ViewMacros.lean](../../LeanGtk/Dev/ViewMacros.lean).

### `bind%`

Bind a model field, including nested fields such as `bind% s.profile.first`.

## LeanGtk.Dev.Stateful

Defined in [LeanGtk/Dev/Stateful.lean](../../LeanGtk/Dev/Stateful.lean).

### `stateful%`

Bind a typed state value and its setter at this declaration site.

## LeanGtk.View.Stateful

Defined in [LeanGtk/View/Stateful.lean](../../LeanGtk/View/Stateful.lean).

### `View.withLocalState`

```lean
def View.withLocalState {μ : Type} (v : View μ) : View (LocalMsg μ)
```

Lift ordinary handlers into a view that also sends local edits.

## LeanGtk.View.Map

Defined in [LeanGtk/View/Map.lean](../../LeanGtk/View/Map.lean).

### `View.map`

```lean
def View.map {μ ν : Type} (f : μ → ν) (v : View μ) : View ν
```

Embed a view in a larger message type. Previously emitted siblings are untouched.

## LeanGtk.View.Memo

Defined in [LeanGtk/View/Memo.lean](../../LeanGtk/View/Memo.lean).

### `Memo`

```lean
structure Memo {κ μ : Type} (buildView : κ → View μ) : Type
```

The cached forest is certified for one input of exactly this builder.

- `key : κ` — The input that the nodes were built from.
- `nodes : Array (Node μ)` — The nodes of the block, ready to be reused.
- `valid : nodes = ViewM.nodes (buildView key)` — A proof.

### `Memo.view`

```lean
def Memo.view {κ μ : Type} {buildView : κ → View μ} (entry : Memo buildView) : View μ
```

Insert the isolated cached block at the current sibling position.

### `memo`

```lean
def memo {κ μ : Type} [BEq κ] [LawfulBEq κ] (buildView : κ → View μ) (key : κ)
    (cache : Option (Memo buildView) := none) : Memo buildView
```

Materialize a block on a cold start or key change. Only a lawful key match
can return the previous forest, including its closures.

## LeanGtk.Dev.Preview

Defined in [LeanGtk/Dev/Preview.lean](../../LeanGtk/Dev/Preview.lean).

### `#preview`

Render a closed view to a PNG in Lean's infoview.

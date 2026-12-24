<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Animation

`.animation` animates a subtree when a value changes, `withAnimation` animates what one action
changes, and `.transition` says how a view appears and disappears.

[All pages](README.md)

## LeanGtk.Anim.Timeline

Defined in [LeanGtk/Anim/Timeline.lean](../../LeanGtk/Anim/Timeline.lean).

### `Animation`

```lean
inductive Animation : Type
```

Finite animation requests. Repetition is outside this type.

- `.curve (easing : Anim.Curve) (duration : Nat)`
- `.oscillator (config : Anim.Spring.Config)`

### `Animation.immediate`

```lean
def Animation.immediate : Animation
```

Immediate transition, including when reduce motion is active.

### `Animation.linear`

```lean
def Animation.linear (duration : Nat := 300000000) : Animation
```

Constant rate. The default duration is 300 ms.

### `Animation.easeIn`

```lean
def Animation.easeIn (duration : Nat := 300000000) : Animation
```

Accelerate from rest.

### `Animation.easeOut`

```lean
def Animation.easeOut (duration : Nat := 300000000) : Animation
```

Decelerate to rest.

### `Animation.easeInOut`

```lean
def Animation.easeInOut (duration : Nat := 300000000) : Animation
```

Accelerate and decelerate symmetrically.

### `Animation.spring`

```lean
def Animation.spring (response : Rat := 0.35) (damping : Rat := 0.8) : Animation
```

Spring with exact response in seconds and dimensionless damping ratio.

### `Animation.duration`

```lean
def Animation.duration (a : Animation) (lim : Limits) : Nat
```

Effective lifetime after applying all relevant caps.

### `Animation.diagnostic`

```lean
def Animation.diagnostic (a : Animation) (lim : Limits) : Option Error
```

Cap and parameter diagnostics accompany the effective lifetime.

## LeanGtk.Anim.Curve

Defined in [LeanGtk/Anim/Curve.lean](../../LeanGtk/Anim/Curve.lean).

### `Anim.Curve`

```lean
inductive Anim.Curve : Type
```

Non-overshooting easing functions with unit-square cubic controls.

- `.linear`
- `.easeIn`
- `.easeOut`
- `.easeInOut`
- `.cubic (x₁ : Anim.Progress) (y₁ : Anim.Progress) (x₂ : Anim.Progress) (y₂ : Anim.Progress)`

## LeanGtk.Anim.Spring

Defined in [LeanGtk/Anim/Spring.lean](../../LeanGtk/Anim/Spring.lean).

### `Anim.Spring.Config`

```lean
structure Anim.Spring.Config : Type
```

Natural period in seconds and dimensionless damping ratio. Decimal
literals are exact. Zero response requests immediate completion.

- `response : Rat := 0.35`
- `damping : Rat := 0.8`

## LeanGtk.Anim.Transition

Defined in [LeanGtk/Anim/Transition.lean](../../LeanGtk/Anim/Transition.lean).

### `Transition`

```lean
structure Transition : Type
```

A finite transition. Positive horizontal distances point toward the
trailing edge. Insertion and removal may travel toward different edges.

- `enterX : Int := 0`
- `exitX : Int := 0`
- `y : Int := 0`
- `factor : Rat := 1`
- `fade : Bool := false`

### `Transition.Phase`

```lean
inductive Transition.Phase : Type
```

A transition's direction of playback.

`.insertion`, `.removal`

### `Transition.Edge`

```lean
inductive Transition.Edge : Type
```

Horizontal sides are semantic, independent of the current locale.

`.leading`, `.trailing`, `.top`, `.bottom`

### `Transition.identity`

```lean
def Transition.identity : Transition
```

Keep the resting appearance.

### `Transition.opacity`

```lean
def Transition.opacity : Transition
```

Fade the group between its resting opacity and clear.

### `Transition.move`

```lean
def Transition.move (edge : Transition.Edge := Transition.Edge.leading) : Transition
```

Enter and leave at the same edge, one whole extent away.

### `Transition.slide`

```lean
def Transition.slide : Transition
```

Insert from leading and remove toward trailing.

### `Transition.scale`

```lean
def Transition.scale (factor : Rat := 0) : Transition
```

Centre scale at the inactive endpoint. Negative factors collapse to
zero. Values above one start or finish larger than the resting frame.

### `Transition.combined`

```lean
def Transition.combined (a b : Transition) : Transition
```

Compose simultaneous effects. Displacements add, scales multiply and
two opacity transitions still fade the group only once.

### `Transition.Pose`

```lean
structure Transition.Pose : Type
```

One presentation sample. Replace the group opacity with this byte.
The map applies once to the whole subtree, including text and icons.

- `transform : Aff`
- `opacity : UInt8`

### `Transition.Pose.deviceMap`

```lean
def Transition.Pose.deviceMap (s : Transition.Pose) (device : Scale) : Aff
```

Use on an absolute device-space display list. Conjugating by uniform
device scaling leaves the linear part unchanged. Skip painting when the
scale collapses to zero, since that map is singular.

### `Transition.Pose.point`

```lean
def Transition.Pose.point (s : Transition.Pose) (p : Point) : Point
```

Map a logical point and round it once to the Len grid.

### `Transition.Pose.rect`

```lean
def Transition.Pose.rect (s : Transition.Pose) (r : Rect) : Rect
```

Transform two corners, including those of descendant clip rectangles.

### `Transition.Pose.descendant`

```lean
def Transition.Pose.descendant (s : Transition.Pose) (a : Anim.Attributes) : Anim.Attributes
```

Transform a descendant's geometry without applying group opacity again.

### `Transition.Pose.root`

```lean
def Transition.Pose.root (s : Transition.Pose) (a : Anim.Attributes) : Anim.Attributes
```

Present the root of the transitioning group.

### `Transition.away`

```lean
def Transition.away (phase : Transition.Phase) (progress : Int) : Anim.Progress
```

Fraction of the way from resting to inactive. Spring overshoot and
undershoot clamp to the endpoints before either geometry or opacity changes.

### `Transition.pose`

```lean
def Transition.pose (t : Transition) (phase : Transition.Phase) (a : Anim.Attributes)
    (progress : Int) (rtl : Bool := false) : Transition.Pose
```

One affine map and alpha at signed 1/65536 progress. The unrounded
centre is shared by the frame, text origin and all descendant visuals.

### `Transition.sample`

```lean
def Transition.sample (t : Transition) (phase : Transition.Phase) (a : Anim.Attributes)
    (progress : Int) (rtl : Bool := false) : Anim.Attributes
```

Sample the root geometry and opacity without changing either colour.

### `Transition.transaction`

```lean
def Transition.transaction (t : Transition) (phase : Transition.Phase) (a : Anim.Attributes)
    (request : Option Animation) (reduceMotion : Bool) (rtl : Bool := false)
    : Anim.Transaction
```

Project endpoints onto the same channels used by matched transactions.
For paint-time scaling use pose at the shared progress to preserve the
unrounded transform between endpoints.

## LeanGtk.View.Animation

Defined in [LeanGtk/View/Animation.lean](../../LeanGtk/View/Animation.lean).

### `AnimatedAction`

```lean
structure AnimatedAction (μ : Type) : Type
```

An explicit transaction attached to a typed action before view construction.

- `animation : Animation`
- `message : μ`

### `withAnimation`

```lean
def withAnimation {μ : Type} (animation : Animation) (message : μ) : AnimatedAction μ
```

Request an animation when this action is accepted.

### `ViewM.animation`

```lean
def ViewM.animation {μ α : Type} [Storable α] (v : ViewM μ PUnit) (a : Animation) (value : α) : View μ
```

Append an implicit scope without changing identity. Repeated modifiers
remain distinct and are ordered from inner to outer.

## LeanGtk.View.Transition

Defined in [LeanGtk/View/Transition.lean](../../LeanGtk/View/Transition.lean).

### `ViewM.transition`

```lean
def ViewM.transition {μ : Type} (v : ViewM μ PUnit) (effect : Transition) : View μ
```

Set a transition on every emitted root. The last modifier wins.
Use Transition.combined for simultaneous effects on the same subtree.

### `View.transition`

```lean
abbrev View.transition {μ : Type} (v : View μ) (effect : Transition) : View μ := ViewM.transition v effect
```

The same operation with an explicit View namespace.

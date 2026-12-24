<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Colors, themes, fonts and symbols

Views name colors and fonts by role. The theme, the contrast setting and the text scale of the
environment decide what they look like.

[All pages](README.md)

## LeanGtk.Core.Color

Defined in [LeanGtk/Core/Color.lean](../../LeanGtk/Core/Color.lean).

### `Straight`

```lean
structure Straight : Type
```

A straight-alpha (non-premultiplied) colour, 8 bits per channel, sRGB-encoded.

- `r : UInt8` — Red.
- `g : UInt8` — Green.
- `b : UInt8` — Blue.
- `a : UInt8` — Alpha (`0` transparent, `255` opaque).

### `Rgba`

```lean
structure Rgba : Type
```

A premultiplied colour, 8 bits per channel, sRGB-encoded: every colour channel is at most
alpha (and alpha is at most 255 by its type).

- `r : UInt8` — Red, premultiplied.
- `g : UInt8` — Green, premultiplied.
- `b : UInt8` — Blue, premultiplied.
- `a : UInt8` — Alpha (`0` transparent, `255` opaque).
- `r_le : r.toNat ≤ a.toNat` — Premultiplied invariant for red.
- `g_le : g.toNat ≤ a.toNat` — Premultiplied invariant for green.
- `b_le : b.toNat ≤ a.toNat` — Premultiplied invariant for blue.

### `Rgba.transparent`

```lean
def Rgba.transparent : Rgba
```

Fully transparent black, the clear colour.

### `Rgba.ofRgb`

```lean
def Rgba.ofRgb (r g b : UInt8) : Rgba
```

An opaque colour from its three channels.

### `Rgba.ofStraight`

```lean
def Rgba.ofStraight (c : Straight) : Rgba
```

Premultiplies a straight colour (each channel `round (c · a / 255)`, half up).

## LeanGtk.Style.Tokens

Defined in [LeanGtk/Style/Tokens.lean](../../LeanGtk/Style/Tokens.lean).

### `ColorToken`

```lean
inductive ColorToken : Type
```

Palette slots, resolved at each node using its presentation environment.

`.canvas`, `.surface`, `.control`, `.field`, `.primary`, `.secondary`, `.accent`, `.onAccent`, `.positive`, `.destructive`, `.boundary`, `.focusRing`

### `ColorValue`

```lean
inductive ColorValue : Type
```

Accept explicit premultiplied color values as well as adaptive palette slots.

- `.fixed (color : Rgba)`
- `.token (slot : ColorToken)`

### `ButtonStyle`

```lean
inductive ButtonStyle : Type
```

Stable button appearance independent of action or identity.

`.standard`, `.prominent`, `.plain`, `.destructive`

## LeanGtk.Style.Theme

Defined in [LeanGtk/Style/Theme.lean](../../LeanGtk/Style/Theme.lean).

### `Theme`

```lean
inductive Theme : Type
```

Three built-in appearances, with both polarities of increased contrast.

`.light`, `.dark`, `.highContrast`, `.highContrastDark`

### `Theme.select`

```lean
def Theme.select (dark strong : Bool) : Theme
```

Appearance flags are independent. Increasing contrast preserves polarity.

### `Theme.color`

```lean
def Theme.color : Theme → ColorToken → Rgba
```

Look up a semantic token in one palette.

## LeanGtk.Tree.Node

Defined in [LeanGtk/Tree/Node.lean](../../LeanGtk/Tree/Node.lean).

### `Font`

```lean
inductive Font : Type
```

Semantic type styles for declarative labels (Plan.md §5.2 and §5.5).

`.body`, `.title`, `.headline`, `.caption`, `.monospaced`

## LeanGtk.Tree.Env

Defined in [LeanGtk/Tree/Env.lean](../../LeanGtk/Tree/Env.lean).

### `EnvKey`

```lean
structure EnvKey (α : Type) : Type
```

A named setting for values of type `α`. The same name denotes the same storage slot.

- `name : String`
- `defaultValue : α`

### `ColorScheme`

```lean
inductive ColorScheme : Type
```

Light or dark appearance.

`.light`, `.dark`

### `Contrast`

```lean
inductive Contrast : Type
```

Standard or increased contrast.

`.standard`, `.increased`

### `LayoutDirection`

```lean
inductive LayoutDirection : Type
```

Leading edge of direction-aware layout.

`.ltr`, `.rtl`

### `EnvKey.colorScheme`

```lean
def EnvKey.colorScheme : EnvKey ColorScheme
```

Preferred color scheme.

### `EnvKey.contrast`

```lean
def EnvKey.contrast : EnvKey Contrast
```

Preferred contrast.

### `EnvKey.layoutDirection`

```lean
def EnvKey.layoutDirection : EnvKey LayoutDirection
```

Logical leading direction.

### `EnvKey.textScale`

```lean
def EnvKey.textScale : EnvKey Rat
```

Font scale in exact logical units.

### `EnvKey.reduceMotion`

```lean
def EnvKey.reduceMotion : EnvKey Bool
```

Request reduced motion.

## LeanGtk.Style.Symbols

Defined in [LeanGtk/Style/Symbols.lean](../../LeanGtk/Style/Symbols.lean).

### `Symbol`

```lean
inductive Symbol : Type
```

Bundled Lucide symbols. Every constructor has an outline.

`.arrowDown`, `.arrowLeft`, `.arrowRight`, `.arrowUp`, `.bell`, `.calendar`, `.check`, `.chevronDown`, `.chevronLeft`, `.chevronRight`, `.chevronUp`, `.chevronsUpDown`, `.circle`, `.circleCheck`, `.circleMinus`, `.circlePlus`, `.circleQuestionMark`, `.circleX`, `.clipboard`, `.clock`, `.copy`, `.download`, `.ellipsis`, `.ellipsisVertical`, `.externalLink`, `.eye`, `.eyeOff`, `.file`, `.folder`, `.folderOpen`, `.funnel`, `.heart`, `.house`, `.image`, `.info`, `.layoutGrid`, `.link`, `.list`, `.loaderCircle`, `.lock`, `.lockOpen`, `.mail`, `.maximize`, `.menu`, `.minimize`, `.minus`, `.moon`, `.panelLeft`, `.pause`, `.pencil`, `.play`, `.plus`, `.redo2`, `.refreshCw`, `.rotateCcw`, `.save`, `.scissors`, `.search`, `.settings`, `.skipBack`, `.skipForward`, `.square`, `.squareStop`, `.star`, `.sun`, `.trash`, `.exclamationmarkTriangle`, `.undo2`, `.upload`, `.user`, `.volume2`, `.volumeX`, `.x`, `.zoomIn`, `.zoomOut`

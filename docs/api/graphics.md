<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Drawing and images

A `Canvas` or a custom painter returns a `DisplayList`. Pictures come from `Png.decode` or from
pixels that the program computes.

[All pages](README.md)

## LeanGtk.Graphics.DisplayList

Defined in [LeanGtk/Graphics/DisplayList.lean](../../LeanGtk/Graphics/DisplayList.lean).

### `ImageFilter`

```lean
inductive ImageFilter : Type
```

Reconstruction filter for decoded premultiplied image pixels.

- `.nearest` — Take the pixel under the sample point. Enlarged pixels stay sharp squares.
- `.bilinear` — Blend the four pixels around the sample point. Enlarged images look smooth.

### `DisplayList`

```lean
inductive DisplayList : Type
```

Retained drawing commands. Leaves supply sources, and interior nodes scope drawing state.

- `.fill (path : Path) (rule : FillRule) (paint : Paint)` — Fill the path, closing open contours.
- `.stroke (path : Path) (style : StrokeStyle) (paint : Paint)` — Fill the outline swept by the stroke pen.
- `.roundedRect (rect : Rect) (radius : Len) (paint : Paint)` — Fill a logical rectangle with circular corner arcs.
- `.border (rect : Rect) (radius : Len) (width : Len) (paint : Paint)` — A uniform inward border around a rounded rectangle.
- `.shadow (shape : Mask) (style : Shadow)` — Blur a shape's coverage in its own pixel grid, then offset and colour it.
- `.image (source : Image) (filter : ImageFilter)` — Place a decoded image at its natural size, with its top left at the local origin.
- `.glyphRun (glyphs : Array OutlineGlyph) (paint : Paint)` — Paint positioned, nonzero-filled glyph outlines in run order.
- `.clip (region : Clip) (child : DisplayList)` — Intersect the current clip with a local rectangle, mask or intersection.
- `.transform (map : Aff) (child : DisplayList)` — Map the child's coordinates into the parent's.
- `.opacityGroup (alpha : UInt8) (child : DisplayList)` — Composite the children on clear, then apply opacity to the result once.
- `.container (children : List DisplayList)` — Paint children from back to front.

## LeanGtk.Graphics.Paint

Defined in [LeanGtk/Graphics/Paint.lean](../../LeanGtk/Graphics/Paint.lean).

### `GradientShape`

```lean
inductive GradientShape : Type
```

The geometry of a gradient, in gradient space.

- `.linear (p0 : Pt) (p1 : Pt)` — Linear: parameter `0` at `p0`, `1` at `p1`, constant on lines perpendicular to the axis.
- `.radial (center : Pt) (radius : Rat)` — Radial: parameter `|q - center| / radius`.

### `Gradient`

```lean
structure Gradient : Type
```

A gradient: shape, colour stops `(position, premultiplied colour)` in drawing order,
and the map from device space to gradient space.

- `shape : GradientShape` — The geometry.
- `stops : List (Rat × Rgba)` — The colour stops; positions should be non-decreasing.
- `toGrad : Aff := Aff.id` — Device space → gradient space.

### `Paint`

```lean
inductive Paint : Type
```

What fills a shape: a solid colour or a gradient.

- `.solid (c : Rgba)` — One colour everywhere.
- `.gradient (g : Gradient)` — A gradient.

### `Paint.linear`

```lean
def Paint.linear (p0 p1 : Pt) (stops : List (Rat × Rgba)) : Paint
```

A linear gradient from `p0` to `p1` in device space.

### `Paint.radial`

```lean
def Paint.radial (center : Pt) (radius : Rat) (stops : List (Rat × Rgba)) : Paint
```

A radial gradient around `center` with radius `radius`, in device space.

## LeanGtk.Graphics.Path

Defined in [LeanGtk/Graphics/Path.lean](../../LeanGtk/Graphics/Path.lean).

### `PathCmd`

```lean
inductive PathCmd : Type
```

One drawing command of a `Path`.

- `.moveTo (p : Pt)` — Start a new subpath at `p`.
- `.lineTo (p : Pt)` — Straight line from the current point to `p`.
- `.quadTo (c : Pt) (p : Pt)` — Quadratic Bézier from the current point with control `c`, ending at `p`.
- `.cubicTo (c1 : Pt) (c2 : Pt) (p : Pt)` — Cubic Bézier from the current point with controls `c1`, `c2`, ending at `p`.
- `.close` — Close the current subpath (line back to its start).

### `Path`

```lean
structure Path : Type
```

A path: a sequence of drawing commands over exact rational points.

- `cmds : Array PathCmd := #[]` — The commands, in drawing order.

### `Path.empty`

```lean
def Path.empty : Path
```

The empty path.

### `Path.moveTo`

```lean
def Path.moveTo (p : Path) (q : Pt) : Path
```

Start a new subpath at `q`.

### `Path.lineTo`

```lean
def Path.lineTo (p : Path) (q : Pt) : Path
```

Line to `q`.

### `Path.quadTo`

```lean
def Path.quadTo (p : Path) (c q : Pt) : Path
```

Quadratic Bézier with control `c` to `q`.

### `Path.cubicTo`

```lean
def Path.cubicTo (p : Path) (c1 c2 q : Pt) : Path
```

Cubic Bézier with controls `c1`, `c2` to `q`.

### `Path.close`

```lean
def Path.close (p : Path) : Path
```

Close the current subpath.

### `Path.append`

```lean
def Path.append (p q : Path) : Path
```

The commands of `p` followed by those of `q`.

### `Path.rect`

```lean
def Path.rect (x y w h : Rat) : Path
```

The rectangle with top-left corner `(x, y)`, width `w` and height `h`: one closed
subpath, clockwise on screen.

### `Path.roundedRect`

```lean
def Path.roundedRect (x y w h r : Rat) : Path
```

The rectangle `(x, y, w, h)` with every corner rounded by a quarter-circle arc of radius
`r` (clamped by `clampRadius`), as one closed subpath, clockwise on screen, starting at the
end of the top-left arc. With radius `0` the arcs are degenerate (all their points coincide).

### `Path.ellipse`

```lean
def Path.ellipse (cx cy rx ry : Rat) : Path
```

The ellipse with centre `(cx, cy)` and radii `rx`, `ry`: four cubic quarter arcs (constant
`kappa`), one closed subpath, clockwise on screen, starting and ending at `(cx + rx, cy)`.

### `Path.circle`

```lean
def Path.circle (cx cy r : Rat) : Path
```

The circle with centre `(cx, cy)` and radius `r` (`ellipse cx cy r r`).

## LeanGtk.Graphics.Stroke

Defined in [LeanGtk/Graphics/Stroke.lean](../../LeanGtk/Graphics/Stroke.lean).

### `LineCap`

```lean
inductive LineCap : Type
```

How an open subpath or a dash ends (Cairo `cairo_line_cap_t`, ISO 32000-2 §8.4.3.3).

- `.butt` — The stroke stops at the end point.
- `.round` — A half disc of diameter `width` around the end point.
- `.square` — A half square of side `width` beyond the end point.

### `LineJoin`

```lean
inductive LineJoin : Type
```

How two segments meet at a vertex (Cairo `cairo_line_join_t`, ISO 32000-2 §8.4.3.4).

- `.miter` — Sharp corner, unless the mitre is longer than `miterLimit · width / 2`: then bevel.
- `.round` — A disc of diameter `width` at the vertex.
- `.bevel` — The triangle cutting the corner.

### `StrokeStyle`

```lean
structure StrokeStyle : Type
```

The parameters of a stroke, in the path's own (user) units. Defaults: width 1, butt caps,
mitre joins with limit 10, solid.

- `width : Rat := 1` — Line width (a negative width acts as its absolute value; 0 is a one-device-pixel hairline).
- `cap : LineCap := LineCap.butt` — Cap at the ends of open subpaths and dashes.
- `join : LineJoin := LineJoin.miter` — Join at the vertices.
- `miterLimit : Rat := 10` — Mitre limit: the largest ratio of mitre length to line width before a mitre join becomes a bevel (values below 1 act as 1).
- `dash : Array Rat := #[]` — Dash pattern: alternating on and off lengths (empty: solid; an odd count is repeated; a negative entry or an all-zero pattern means solid).
- `dashOffset : Rat := 0` — Distance into the dash pattern at which each subpath starts.

## LeanGtk.Graphics.Image

Defined in [LeanGtk/Graphics/Image.lean](../../LeanGtk/Graphics/Image.lean).

### `Image`

```lean
abbrev Image : Type := Surface
```

An image: a premultiplied RGBA8 surface (`Surface`; see its module doc for the layout).

### `Image.ofFn`

```lean
def Image.ofFn (w h : Nat) (f : Nat → Nat → Rgba) : Image
```

The `w × h` image whose pixel `(x, y)` is `f x y`: one pre-sized buffer filled by two
nested tail-recursive folds.

### `Image.generate`

```lean
def Image.generate (lim : Limits) (w h : Nat) (f : Nat → Nat → Rgba) : Result Image
```

The `w × h` image `f`, or `Error.limitExceeded .side` when a side exceeds `lim.side`
(S-7: an oversized image is refused before anything is allocated).

## LeanGtk.Graphics.Png.Decode

Defined in [LeanGtk/Graphics/Png/Decode.lean](../../LeanGtk/Graphics/Png/Decode.lean).

### `Png.decode`

```lean
def Png.decode (lim : Limits) (input : ByteArray) : Result Surface
```

Decode a PNG into a premultiplied surface. Check both image and surface side limits
before inflation and never allocate the entire claimed output size on the header alone.

## LeanGtk.Graphics.Png.Encode

Defined in [LeanGtk/Graphics/Png/Encode.lean](../../LeanGtk/Graphics/Png/Encode.lean).

### `Png.encode`

```lean
def Png.encode (s : Surface) (mode : Png.Compression := Png.Compression.fixed)
    : Except Error ByteArray
```

**Encode a surface as PNG** (RGBA8, straight alpha, filter None, deterministic).
Fails when a side is `0` or at least `2³¹` (PNG forbids both).

## LeanGtk.Tree.PixelStore

Defined in [LeanGtk/Tree/PixelStore.lean](../../LeanGtk/Tree/PixelStore.lean).

### `PixelBuffer`

```lean
inductive PixelBuffer : Type
```

Packed sRGB sources. RGBA input has straight alpha. Dimensions are in pixels.
Indexed frames use one byte per pixel and 1–256 premultiplied palette
entries. A 64-colour table enforces six-bit indices without masking.

- `.indexed (bytes : ByteArray) (palette : Array Rgba) (width : Nat) (height : Nat)` — One byte per pixel, a position in the palette. A byte beyond the palette is an error.
- `.rgb24 (bytes : ByteArray) (width : Nat) (height : Nat)` — Three bytes per pixel: red, green, blue.
- `.rgba (bytes : ByteArray) (width : Nat) (height : Nat)` — Four bytes per pixel: red, green, blue, and alpha that is not multiplied into the others.

import LeanGtk.View.Primitives

/-! # RGB24 and RGBA frame views (Plan.md §5.5, §4.3 R-8, R-NES-1)

Frames are packed row-major, starting at the top left. Convert once per
submitted source and retain only the owned premultiplied image. Scaling
uses the display list, without allocating a second image at the target size.
-/

namespace LeanGtk

/-- Packed sRGB sources. RGBA input has straight alpha. Dimensions are in pixels. -/
inductive PixelBuffer where
  | rgb24 (bytes : ByteArray) (width height : Nat)
  | rgba (bytes : ByteArray) (width height : Nat)

namespace PixelBuffer

-- One output byte per iteration. Do not build a temporary array of colours.
private def channel (bytes : ByteArray) (alpha : Bool) (i : Nat) : UInt8 :=
  if alpha then
    if i % 4 = 3 then Buf.rd bytes i
    else Rgba.premulChan (Buf.rd bytes i) (Buf.rd bytes (4 * (i / 4) + 3))
  else if i % 4 = 3 then 255
  else Buf.rd bytes (i - i / 4)

private def convert (bytes : ByteArray) (alpha : Bool) (w h : Nat) : Image :=
  let g := channel bytes alpha
  ⟨w,h,Buf.build (4*w*h) g,(Buf.build_spec _ g).1⟩

private def checked (lim : Limits) (bytes : ByteArray) (alpha : Bool) (w h : Nat) :
    Result Image := do
  if w == 0 || h == 0 then throw (.invalidArgument "empty pixel buffer")
  lim.check .imageSide (max w h)
  lim.check .side (max w h)
  if bytes.size != (if alpha then 4 else 3) * w * h then
    throw (.invalidArgument "pixel buffer length does not match its dimensions")
  return convert bytes alpha w h

/-- Validate both dimensions and the exact packed length before allocating. -/
def decode (buffer : PixelBuffer) (lim : Limits := .default) : Result Image :=
  match buffer with
  | .rgb24 bytes w h => checked lim bytes false w h
  | .rgba bytes w h => checked lim bytes true w h

private theorem convert_premul (bytes : ByteArray) (alpha : Bool) (w h : Nat) :
    (convert bytes alpha w h).Premul := by
  intro x y k hk
  by_cases inside : (convert bytes alpha w h).InB x y
  · rw [Surface.chanAt_of_inB inside,Surface.chanAt_of_inB inside]
    simp only [Surface.InB,convert] at inside
    have hi := Surface.off_add_le (w := w) (h := h) (x := x.toNat) (y := y.toNat)
      (n := 1) (by omega) (by omega)
    simp only [convert]
    rw [(Buf.build_spec _ _).2 _ (by omega),(Buf.build_spec _ _).2 _ (by omega)]
    have a : (Surface.off w x.toNat y.toNat + k) % 4 ≠ 3 := by unfold Surface.off; omega
    have b : (Surface.off w x.toNat y.toNat + 3) % 4 = 3 := by unfold Surface.off; omega
    have c : 4 * ((Surface.off w x.toNat y.toNat + k) / 4) = Surface.off w x.toNat y.toNat :=
      by unfold Surface.off; omega
    cases alpha
    · simp [channel,a,b]; exact Nat.le_of_lt_succ (UInt8.toNat_lt _)
    · simp only [channel,↓reduceIte,a,b,c]
      exact Rgba.premulChan_le _ _
  · rw [Surface.chanAt_of_not_inB inside,Surface.chanAt_of_not_inB inside]
    exact Nat.le_refl _

/-- Successful conversion stores canonical premultiplied bytes. -/
theorem decode_premul {buffer : PixelBuffer} {lim : Limits} {img : Image}
    (h : buffer.decode lim = .ok img) : img.Premul := by
  cases buffer <;> simp only [decode,checked,bind,Except.bind] at h
  all_goals
    repeat split at h <;> try contradiction
    cases h
    exact convert_premul _ _ _ _

end PixelBuffer

/-- Stretch to the assigned frame or preserve aspect ratio with centred bars. -/
inductive PixelScaling where
  | nearest
  | letterboxNearest
  deriving DecidableEq, Repr, Inhabited

namespace PixelView

private def bars (frame box : IRect) (color : Rgba) : List DisplayList :=
  let pieces : List IRect :=
    [⟨frame.x0,frame.y0,frame.x1,box.y0⟩,⟨frame.x0,box.y1,frame.x1,frame.y1⟩,
     ⟨frame.x0,box.y0,box.x0,box.y1⟩,⟨box.x1,box.y0,frame.x1,box.y1⟩]
  pieces.filterMap fun r =>
    if r.IsEmpty then none else
      some (.roundedRect ⟨.ofPx r.x0,.ofPx r.y0,.ofPx r.x1,.ofPx r.y1⟩ 0 (.solid color))

/-- Device placement using the same integer box and source indices as
`Image.letterboxMap`. The half-pixel offset moves the sampling origin to
the first pixel centre, so output column i reads floor(i * w / dw).
The bars exclude the image, preserving transparency in RGBA frames. -/
def draw (img : Image) (scaling : PixelScaling) (border : Rgba) (frame : IRect) : DisplayList :=
  let w := (frame.x1 - frame.x0).toNat
  let h := (frame.y1 - frame.y0).toNat
  let (ox,oy,dw,dh) := match scaling with
    | .nearest => (0,0,w,h)
    | .letterboxNearest => Image.fitBox img.w img.h w h
  let x := frame.x0 + ox
  let y := frame.y0 + oy
  let box : IRect := ⟨x,y,x + dw,y + dh⟩
  let margin := bars frame box border
  if dw == 0 || dh == 0 || img.w == 0 || img.h == 0 then .container margin
  else if x == 0 && y == 0 && dw == img.w && dh == img.h && margin.isEmpty then
    .image img .nearest
  else
    let t : Aff := ⟨(dw : Rat)/img.w,0,0,(dh : Rat)/img.h,(x : Rat)+1/2,(y : Rat)+1/2⟩
    .container (margin ++ [.transform t (.image img .nearest)])

/-- Use a decoded frame directly, with source dimensions as the natural size by default. -/
def ofImage {μ : Type} (img : Image) (scaling : PixelScaling := .letterboxNearest)
    (size : Option Size := none) (border : Rgba := .ofRgb 0 0 0)
    (label : Option String := none) : View μ :=
  let natural := size.getD ⟨.ofPx img.w,.ofPx img.h⟩
  .emit { kind := .custom "PixelView", props := {
    minimum := natural, image := some img, clipped := true, accessibilityLabel := label
    accessibilityRole := some .image, draw := some fun frame _ _ => draw img scaling border frame } }

/-- Validate the frame before constructing a view, reporting any source error. -/
def checked {μ : Type} (lim : Limits) (buffer : PixelBuffer)
    (scaling : PixelScaling := .letterboxNearest) (size : Option Size := none)
    (border : Rgba := .ofRgb 0 0 0) (label : Option String := none) : Result (View μ) := do
  return ofImage (← buffer.decode lim) scaling size border label

end PixelView

/-- Display a packed frame. An invalid frame becomes an explicit text placeholder.
Use `PixelView.checked` to handle errors or enforce application-specific limits. -/
def PixelView {μ : Type} (buffer : PixelBuffer) (scaling : PixelScaling := .letterboxNearest)
    (size : Option Size := none) (border : Rgba := .ofRgb 0 0 0)
    (label : Option String := none) : View μ :=
  match PixelView.checked .default buffer scaling size border label with
  | .ok view => view
  | .error _ => Text "Invalid pixel buffer"

end LeanGtk

import LeanGtk.Graphics.Image

/-! # Owned frame storage (Plan.md §5.8, R-NES-1, R-NES-4)

Build fresh packed pixels before constructing retained view callbacks.
No source buffer or palette escapes through the stored image.
-/

namespace LeanGtk

/-- Packed sRGB sources. RGBA input has straight alpha. Dimensions are in pixels.
Indexed frames use one byte per pixel and 1–256 premultiplied palette
entries. A 64-colour table enforces six-bit indices without masking. -/
inductive PixelBuffer where
  | indexed (bytes : ByteArray) (palette : Array Rgba) (width height : Nat)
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

private def validate (lim : Limits) (bytes : ByteArray) (stride w h : Nat) : Result Unit := do
  if w == 0 || h == 0 then throw (.invalidArgument "empty pixel buffer")
  lim.check .imageSide (max w h)
  lim.check .side (max w h)
  if bytes.size != stride * w * h then
    throw (.invalidArgument "pixel buffer length does not match its dimensions")

private def indexedImage (bytes : ByteArray) (palette : Array Rgba) (w h : Nat) : Image :=
  Image.ofFn w h fun x y =>
    palette[(Buf.rd bytes (y*w+x)).toNat]?.getD .transparent

/-- Validate both dimensions and the exact packed length before allocating. -/
def decode (buffer : PixelBuffer) (lim : Limits := .default) : Result Image :=
  match buffer with
  | .rgb24 bytes w h => do
    validate lim bytes 3 w h
    return convert bytes false w h
  | .rgba bytes w h => do
    validate lim bytes 4 w h
    return convert bytes true w h
  | .indexed bytes palette w h => do
    validate lim bytes 1 w h
    if palette.isEmpty || palette.size > 256 then throw (.invalidArgument "invalid palette size")
    if bytes.foldl (fun bad i => bad || i.toNat ≥ palette.size) false then
      throw (.invalidArgument "pixel index outside palette")
    return indexedImage bytes palette w h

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
  cases buffer <;> simp only [decode,bind,Except.bind] at h
  all_goals
    repeat split at h <;> try contradiction
    cases h
    first | exact convert_premul _ _ _ _ | exact Image.ofFn_premul _ _ _

end PixelBuffer

/-- A retained snapshot with eagerly materialized, premultiplied pixels. -/
structure PixelStore where
  private mk ::
  image : Image
  premul : image.Premul

/-- Validate and convert directly into the retained store in one allocation. -/
def PixelStore.decode (buffer : PixelBuffer) (lim : Limits := .default) : Result PixelStore :=
  match h : buffer.decode lim with
  | .ok img => .ok ⟨img,PixelBuffer.decode_premul h⟩
  | .error e => .error e

/-- Detach even a pre-decoded image, clamping noncanonical input as in Surface.get. -/
def PixelStore.copy (img : Image) : PixelStore :=
  ⟨Image.ofFn img.w img.h (fun x y => img.get x y),Image.ofFn_premul _ _ _⟩

/-- Detaching a frame preserves every visible pixel, including translucent input. -/
theorem PixelStore.copy_get (img : Image) (x y : Int) :
    (copy img).image.get x y = img.get x y := by
  simp only [copy,Image.get_ofFn]
  split
  · rename_i h
    rw [Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2.2.1]
  · exact (Surface.get_of_not_inB (by assumption)).symm

end LeanGtk

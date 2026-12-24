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
  /-- One byte per pixel, a position in the palette. A byte beyond the palette is an error. -/
  | indexed (bytes : ByteArray) (palette : Array Rgba) (width height : Nat)
  /-- Three bytes per pixel: red, green, blue. -/
  | rgb24 (bytes : ByteArray) (width height : Nat)
  /-- Four bytes per pixel: red, green, blue, and alpha that is not multiplied into the others. -/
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

end LeanGtk

/-!
# Single-pass packed frame expansion (Plan.md §4 P-1, §8.4, R-NES-1)

After the dimension and length checks, each iteration reads one source
pixel and appends all four premultiplied channels to a reserved buffer.
Indexed input checks and expands each index together. The first invalid
index discards the unpublished output. No intermediate colour array.
-/

namespace LeanGtk.PixelBuffer.Fast

-- Definitionally equal to the private checks in PixelStore. The final
-- equality with decode covers the order and payload of every error.
private def validate (lim : Limits) (bytes : ByteArray) (stride w h : Nat) : Result Unit := do
  if w == 0 || h == 0 then throw (.invalidArgument "empty pixel buffer")
  lim.check .imageSide (max w h)
  lim.check .side (max w h)
  if bytes.size != stride * w * h then
    throw (.invalidArgument "pixel buffer length does not match its dimensions")

@[inline] private def emit (dst : ByteArray) (c : Rgba) : ByteArray :=
  (((dst.push c.r).push c.g).push c.b).push c.a

@[specialize] private def scan (read : Nat → Option Rgba) :
    Nat → Nat → ByteArray → Option ByteArray
  | 0, _, dst => some dst
  | n+1, i, dst =>
    match read i with
    | none => none
    | some c => scan read n (i+1) (emit dst c)

@[inline] private def expand (w h : Nat) (read : Nat → Option Rgba) : Result Image :=
  match scan read (w*h) 0 (.emptyWithCapacity (4*w*h)) with
  | some dst =>
    if ok : dst.size = 4*w*h then .ok ⟨w,h,dst,ok⟩
    else .error (.invalidArgument "pixel buffer length does not match its dimensions")
  | none => .error (.invalidArgument "pixel index outside palette")

@[inline] private def rgb (src : ByteArray) (i : Nat) : Rgba :=
  let p := 3*i
  .ofRgb (Buf.rd src p) (Buf.rd src (p+1)) (Buf.rd src (p+2))

@[inline] private def rgba (src : ByteArray) (i : Nat) : Rgba :=
  let p := 4*i
  let a := Buf.rd src (p+3)
  ⟨Rgba.premulChan (Buf.rd src p) a, Rgba.premulChan (Buf.rd src (p+1)) a,
    Rgba.premulChan (Buf.rd src (p+2)) a, a, Rgba.premulChan_le _ _,
    Rgba.premulChan_le _ _, Rgba.premulChan_le _ _⟩

/-- Validate and expand directly into RGBA8, checking palette indices as they are read. -/
def decode (buffer : PixelBuffer) (lim : Limits := .default) : Result Image :=
  match buffer with
  | .rgb24 bytes w h => do
    validate lim bytes 3 w h
    expand w h (fun i => some (rgb bytes i))
  | .rgba bytes w h => do
    validate lim bytes 4 w h
    expand w h (fun i => some (rgba bytes i))
  | .indexed bytes palette w h => do
    validate lim bytes 1 w h
    if palette.isEmpty || palette.size > 256 then throw (.invalidArgument "invalid palette size")
    expand w h (fun i => palette[(Buf.rd bytes i).toNat]?)

private def Prefix (target dst : ByteArray) (i : Nat) : Prop :=
  dst.size = 4*i ∧ ∀ j, j < dst.size → Buf.rd dst j = Buf.rd target j

private theorem emit_prefix {target dst : ByteArray} {i : Nat} {c : Rgba}
    (old : Prefix target dst i)
    (pixel : ∀ k, k < 4 → Buf.rd target (4*i+k) = c.chan k) :
    Prefix target (emit dst c) (i+1) := by
  obtain ⟨size, prior⟩ := old
  constructor
  · simp only [emit, ByteArray.size_push]; omega
  intro j hj
  simp only [emit, ByteArray.size_push] at hj
  simp only [emit, Buf.rd_push, ByteArray.size_push]
  by_cases h : j < dst.size
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h]
    exact prior j h
  · have cases : j = 4*i ∨ j = 4*i+1 ∨ j = 4*i+2 ∨ j = 4*i+3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp [size, pixel, Rgba.chan] <;> (repeat split <;> try omega)
    exact (pixel 0 (by decide)).symm

private theorem scan_eq (read : Nat → Option Rgba) (target : ByteArray) (n i : Nat)
    (dst : ByteArray) (size : target.size = 4*(i+n)) (old : Prefix target dst i)
    (pixels : ∀ j, i ≤ j → j < i+n → ∃ c, read j = some c ∧
      ∀ k, k < 4 → Buf.rd target (4*j+k) = c.chan k) :
    scan read n i dst = some target := by
  induction n generalizing i dst with
  | zero =>
    exact congrArg some (Buf.ext_rd (by rw [old.1, size, Nat.add_zero]) old.2)
  | succ n ih =>
    obtain ⟨c, found, pixel⟩ := pixels i (by omega) (by omega)
    rw [scan, found]
    exact ih _ _ (by omega) (emit_prefix old pixel) (fun j lo hi => pixels j (by omega) (by omega))

private theorem expand_eq (read : Nat → Option Rgba) (target : Image)
    (pixels : ∀ j, j < target.w * target.h → ∃ c, read j = some c ∧
      ∀ k, k < 4 → Buf.rd target.bytes (4*j+k) = c.chan k) :
    expand target.w target.h read = .ok target := by
  cases target with
  | mk w h bytes size =>
    change expand w h read = _
    unfold expand
    rw [scan_eq read bytes _ _ _ (by rw [size, Nat.zero_add, Nat.mul_assoc])
      ⟨rfl, by simp [Buf.size_emptyWithCapacity]⟩ (fun j _ hj => pixels j (by simpa using hj))]
    simp [size]

-- The private reference converter is definitionally this channel function.
private def channel (bytes : ByteArray) (alpha : Bool) (i : Nat) : UInt8 :=
  if alpha then
    if i % 4 = 3 then Buf.rd bytes i
    else Rgba.premulChan (Buf.rd bytes i) (Buf.rd bytes (4 * (i / 4) + 3))
  else if i % 4 = 3 then 255
  else Buf.rd bytes (i - i / 4)

private def reference (bytes : ByteArray) (alpha : Bool) (w h : Nat) : Image :=
  let g := channel bytes alpha
  ⟨w,h,Buf.build (4*w*h) g,(Buf.build_spec _ g).1⟩

private theorem packed_eq (src : ByteArray) (alpha : Bool) (w h : Nat) :
    expand w h (fun i => some (if alpha then rgba src i else rgb src i)) =
      .ok (reference src alpha w h) := by
  apply expand_eq _ (reference src alpha w h)
  intro j hj
  refine ⟨_, rfl, ?_⟩
  intro k hk
  change j < w*h at hj
  simp only [reference]
  rw [(Buf.build_spec _ _).2 _ (by rw [Nat.mul_assoc]; omega)]
  have a : (4*j+k) % 4 = k := by omega
  have b : (4*j+k) / 4 = j := by omega
  have d : 4*j+k-j = 3*j+k := by omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  simp only [channel, a, b, d]
  rcases cases with rfl | rfl | rfl | rfl <;> cases alpha <;> rfl

private def invalid (limit : Nat) (bad : Bool) (index : UInt8) : Bool :=
  bad || index.toNat ≥ limit

private theorem valid_iff (src : ByteArray) (limit : Nat) :
    src.foldl (invalid limit) false = false ↔
      ∀ i, i < src.size → (Buf.rd src i).toNat < limit := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte]
  have loop (n i : Nat) (bad : Bool) (len : i+n = src.size) :
      (ByteArray.foldlM.loop (m := Id) (fun x y => pure (invalid limit x y)) src
        src.size (Nat.le_refl _) n i bad).run = false ↔
        bad = false ∧ ∀ j, i ≤ j → j < src.size → (Buf.rd src j).toNat < limit := by
    induction n generalizing i bad with
    | zero =>
      rw [ByteArray.foldlM.loop, dite_eq_right (by omega)]
      exact ⟨fun h => ⟨h, fun j lo hi => by omega⟩, fun h => h.1⟩
    | succ n ih =>
      have hi : i < src.size := by omega
      rw [ByteArray.foldlM.loop, dite_eq_left hi]
      change (ByteArray.foldlM.loop (m := Id) _ src _ _ n (i+1)
        (invalid limit bad src[i])).run = false ↔ _
      rw [ih _ _ (by omega)]
      simp only [invalid, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
      constructor
      · rintro ⟨⟨hb, here⟩, tail⟩
        refine ⟨hb, fun j lo hj => ?_⟩
        by_cases e : i = j
        · subst j; simpa [Buf.rd, hi] using here
        exact tail j (by omega) hj
      · rintro ⟨hb, all⟩
        exact ⟨⟨hb, by simpa [Buf.rd, hi] using all i (by omega) hi⟩,
          fun j lo hj => all j (by omega) hj⟩
  simpa using loop src.size 0 false (by omega)

private theorem scan_none (read : Nat → Option Rgba) (n i : Nat) (dst : ByteArray)
    (j : Nat) (lo : i ≤ j) (hi : j < i+n) (bad : read j = none) :
    scan read n i dst = none := by
  induction n generalizing i dst with
  | zero => omega
  | succ n ih =>
    rw [scan]
    split
    · rfl
    · rename_i c ok
      have : i ≠ j := by intro e; subst j; simp [ok] at bad
      exact ih _ _ (by omega) (by omega)

private theorem indexed_ok (src : ByteArray) (palette : Array Rgba) (w h : Nat)
    (valid : ∀ i, i < w*h → (Buf.rd src i).toNat < palette.size) :
    expand w h (fun i => palette[(Buf.rd src i).toNat]?) =
      .ok (Image.ofFn w h fun x y => palette[(Buf.rd src (y*w+x)).toNat]?.getD .transparent) := by
  apply expand_eq _ (Image.ofFn w h _)
  intro j hj
  change j < w*h at hj
  have hw : 0 < w := by
    by_cases e : w = 0
    · simp [e] at hj
    omega
  let x := j % w
  let y := j / w
  have hx : x < w := Nat.mod_lt j hw
  have hy : y < h := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])
  have pos : y*w+x = j := by unfold x y; rw [Nat.mul_comm, Nat.div_add_mod]
  have ok := Array.getElem?_eq_getElem (xs := palette) (valid j hj)
  refine ⟨_, ok, ?_⟩
  intro k hk
  let f := fun x y => palette[(Buf.rd src (y*w+x)).toNat]?.getD Rgba.transparent
  have inside : (Image.ofFn w h f).InB x y := by simp [Surface.InB, hx, hy]
  have read := Image.chanAt_ofFn f hx hy hk
  rw [Surface.chanAt_of_inB inside, Int.toNat_natCast, Int.toNat_natCast, Surface.off, Image.ofFn_w, pos] at read
  simpa only [f, pos, ok, Option.getD_some] using read

private theorem indexed_eq (src : ByteArray) (palette : Array Rgba) (w h : Nat)
    (len : src.size = w*h) :
    expand w h (fun i => palette[(Buf.rd src i).toNat]?) =
      (if src.foldl (invalid palette.size) false then
        .error (.invalidArgument "pixel index outside palette")
      else .ok (Image.ofFn w h fun x y =>
        palette[(Buf.rd src (y*w+x)).toNat]?.getD .transparent)) := by
  cases hv : src.foldl (invalid palette.size) false with
  | false =>
    apply indexed_ok
    rw [valid_iff, len] at hv
    exact hv
  | true =>
    have bad := mt (valid_iff src palette.size).mpr (by simp [hv])
    rw [len] at bad
    obtain ⟨j, fail⟩ := Classical.not_forall.mp bad
    have hj : j < w*h := Classical.byContradiction (fun e => fail (fun a => absurd a e))
    have idx : palette.size ≤ (Buf.rd src j).toNat := Nat.le_of_not_gt (fun a => fail (fun _ => a))
    unfold expand
    rw [scan_none (fun i => palette[(Buf.rd src i).toNat]?) (w*h) 0 _ j
      (by omega) (by omega) (Array.getElem?_eq_none idx)]
    rfl

private theorem checked_size (lim : Limits) (src : ByteArray) (w h : Nat) (u : Unit)
    (ok : validate lim src 1 w h = .ok u) : src.size = w*h := by
  simp only [validate, bind, Except.bind, Nat.one_mul] at ok
  repeat split at ok <;> try contradiction
  grind

/-- The fused decoder returns the exact same image or error as the reference. -/
theorem decode_eq (buffer : PixelBuffer) (lim : Limits) :
    decode buffer lim = buffer.decode lim := by
  cases buffer with
  | rgb24 src w h =>
    have eq := packed_eq src false w h
    simp only [Bool.false_eq_true, ↓reduceIte] at eq
    simp only [decode, eq]
    rfl
  | rgba src w h =>
    have eq := packed_eq src true w h
    simp only [↓reduceIte] at eq
    simp only [decode, eq]
    rfl
  | indexed src palette w h =>
    change decode _ _ = (do
      validate lim src 1 w h
      if palette.isEmpty || palette.size > 256 then throw (.invalidArgument "invalid palette size")
      if src.foldl (invalid palette.size) false then throw (.invalidArgument "pixel index outside palette")
      return Image.ofFn w h fun x y => palette[(Buf.rd src (y*w+x)).toNat]?.getD .transparent)
    simp only [decode, bind, Except.bind]
    split
    · rfl
    · rename_i u ok
      rw [indexed_eq src palette w h (checked_size lim src w h u ok)]
      split <;> rfl

/-!
## Direct indexed reads (Plan.md §4.12 P-1, §8.4, R-NES-8)

Check the byte count and palette size before narrowing. The cursor stops
at the exact source length. Each successful iteration performs one byte
read, one palette read and four pushes. Only termination returns an Option.
-/

private theorem cursor_next {i stop : USize} (lt : i < stop) :
    (i+1).toNat = i.toNat+1 := by
  have := USize.lt_iff_toNat_lt.mp lt
  have := USize.toNat_lt_size stop
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (show i.toNat+1 < USize.size by omega)]

private def cursor (src : ByteArray) (palette : Array Rgba) (stop count : USize)
    (hs : stop.toNat = src.size) (hc : count.toNat = palette.size)
    (i : USize) (dst : ByteArray) : Option ByteArray :=
  if lt : i < stop then
    let byte := src.uget i (by rw [← hs]; exact USize.lt_iff_toNat_lt.mp lt)
    let index := byte.toUSize
    if ok : index < count then
      let c := palette.uget index (by rw [← hc]; exact USize.lt_iff_toNat_lt.mp ok)
      cursor src palette stop count hs hc (i+1) (emit dst c)
    else none
  else some dst
termination_by stop.toNat - i.toNat
decreasing_by
  rw [cursor_next lt]
  have := USize.lt_iff_toNat_lt.mp lt
  omega

private theorem cursor_eq (src : ByteArray) (palette : Array Rgba) (stop count : USize)
    (hs : stop.toNat = src.size) (hc : count.toNat = palette.size)
    (n : Nat) (i : USize) (dst : ByteArray) (len : i.toNat+n = stop.toNat) :
    cursor src palette stop count hs hc i dst =
      scan (fun j => palette[(Buf.rd src j).toNat]?) n i.toNat dst := by
  induction n generalizing i dst with
  | zero =>
    rw [cursor, dite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega), scan]
  | succ n ih =>
    have lt : i < stop := USize.lt_iff_toNat_lt.mpr (by omega)
    have valid : i.toNat < src.size := by omega
    have index : (src.uget i valid).toUSize.toNat = (Buf.rd src i.toNat).toNat := by
      rw [UInt8.toNat_toUSize, Buf.rd, dite_eq_left valid]
      cases src
      rfl
    rw [cursor, dite_eq_left lt, scan]
    dsimp only
    split
    · rename_i ok
      have bound := USize.lt_iff_toNat_lt.mp ok
      rw [index, hc] at bound
      rw [Array.getElem?_eq_getElem bound, ih _ _ (by rw [cursor_next lt]; omega)]
      simp only [Array.uget, index, cursor_next lt]
    · rename_i bad
      rw [USize.lt_iff_toNat_lt, index, hc] at bad
      rw [Array.getElem?_eq_none (Nat.le_of_not_gt bad)]

private def indexedCursor (src : ByteArray) (palette : Array Rgba) (w h : Nat) : Result Image :=
  if fits : src.size < USize.size ∧ palette.size < USize.size then
    let hs : src.size.toUSize.toNat = src.size := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt fits.1]
    let hc : palette.size.toUSize.toNat = palette.size := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt fits.2]
    match cursor src palette src.size.toUSize palette.size.toUSize hs hc 0
        (.emptyWithCapacity (4*w*h)) with
    | some dst =>
      if ok : dst.size = 4*w*h then .ok ⟨w,h,dst,ok⟩
      else .error (.invalidArgument "pixel buffer length does not match its dimensions")
    | none => .error (.invalidArgument "pixel index outside palette")
  else expand w h (fun i => palette[(Buf.rd src i).toNat]?)

private theorem indexedCursor_eq (src : ByteArray) (palette : Array Rgba)
    (w h : Nat) (len : src.size = w*h) :
    indexedCursor src palette w h =
      expand w h (fun i => palette[(Buf.rd src i).toNat]?) := by
  unfold indexedCursor
  split
  · rename_i fits
    dsimp only
    rw [cursor_eq _ _ _ _ _ _ (w*h) _ _ (by
      rw [USize.toNat_zero, Nat.zero_add, Nat.toUSize, USize.toNat_ofNat',
        Nat.mod_eq_of_lt fits.1, len])]
    rfl
  · rfl

/-- Indexed frames use a checked machine-word cursor. Other formats keep
the existing packed conversion. This candidate awaits the §8.2 trial. -/
def decodeCursor (buffer : PixelBuffer) (lim : Limits := .default) : Result Image :=
  match buffer with
  | .indexed src palette w h => do
    validate lim src 1 w h
    if palette.isEmpty || palette.size > 256 then throw (.invalidArgument "invalid palette size")
    indexedCursor src palette w h
  | other => decode other lim

/-- All dimensions, output bytes and validation errors agree with the packed decoder. -/
theorem decodeCursor_eq : @decodeCursor = @decode := by
  funext buffer lim
  cases buffer with
  | rgb24 | rgba => rfl
  | indexed src palette w h =>
    simp only [decodeCursor, decode, bind, Except.bind]
    split
    · rfl
    · rename_i u ok
      rw [indexedCursor_eq src palette w h (checked_size lim src w h u ok)]

end LeanGtk.PixelBuffer.Fast

namespace LeanGtk
private theorem packed_decode_equiv :
    @PixelBuffer.decode = @PixelBuffer.Fast.decode := by
  funext buffer lim
  exact (PixelBuffer.Fast.decode_eq buffer lim).symm

private theorem cursor_decode_equiv : @PixelBuffer.decode = @PixelBuffer.Fast.decodeCursor :=
  packed_decode_equiv.trans PixelBuffer.Fast.decodeCursor_eq.symm

-- The paired trial selects cursor_decode_equiv here in its candidate checkout.
attribute [local csimp] cursor_decode_equiv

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

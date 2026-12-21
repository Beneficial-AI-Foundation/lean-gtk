import LeanGtk.Tree.PixelStore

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

end LeanGtk.PixelBuffer.Fast

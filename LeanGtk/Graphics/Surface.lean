import LeanGtk.Core.Limits
import LeanGtk.Core.Error
import LeanGtk.Core.Fold
import LeanGtk.Core.Color
import LeanGtk.Core.Geom

/-!
# Surfaces: premultiplied RGBA8 pixel maps (Plan.md §3.2, §3.5, §3.7, §4.1 S-7)

A `Surface` is a `w × h` pixel map stored row-major in one `ByteArray`, four bytes per pixel,
with the proof `bytes.size = 4·w·h` carried in the structure. Pixel `(x, y)` occupies bytes
`4·(y·w + x) … 4·(y·w + x) + 3`, in the memory order **R, G, B, A** (premultiplied, sRGB
encoded, Plan.md §3.5). That is the byte order of a PNG RGBA8 scanline (before
un-premultiplying), so the PNG encoder (task 1.8) reads rows straight from `bytes` (`row`).
Server formats are converted in `Graphics/PixelFormat.lean` (R-10).

Coordinates of `get`/`set` are device pixels `Int × Int` (Plan.md §4.0 `Px`); outside the
surface `get` returns `Rgba.transparent` and `set` changes nothing. `fillRect` and
`copyRows` take `IRect`s and clip them to the surface.

**The premultiplied invariant.** Bytes may come from anywhere (`ofBytes?`, a decoder), so the
type does not carry the invariant `channel ≤ alpha`. Instead `get` **clamps** each colour
channel to alpha. Consequences:

* `get` is total and always returns a valid `Rgba`, and `get (set s p c) p = c` holds with no
  hypothesis, because a written colour already satisfies the invariant (clamping is the
  identity on it);
* `Surface.Premul` (every pixel's raw channels are ≤ its alpha) holds for `new` and is
  preserved by `set`, `fillRect` and `copyRows`; under it `get` returns the raw bytes
  unchanged (`get_chan_of_premul`).

Storing the invariant as a proof field would force every loop to carry a proof through each
write; clamping keeps the loops plain and costs two comparisons per read.

**In-place updates.** `set`, `fillRect` and `copyRows` destructure the surface once and
thread its `ByteArray` linearly through tail-recursive loops (`Fold.range`), so a uniquely
referenced surface is updated in place. Buffers are pre-sized with
`ByteArray.emptyWithCapacity` and filled by pushing; no boxed `Array UInt8` is built.

**S-7 (surface part).** `new lim w h` fails with `Error.limitExceeded .side` when a side
exceeds `lim.side`; on success the surface is `Bounded lim`, so its byte size is
`4·w·h ≤ 4·lim.side²`. Every operation keeps `w` and `h`.
-/

namespace LeanGtk

/-! ## Byte buffers -/

namespace Buf

/-- Byte `i` of `b`, or `0` past the end. The total read every specification uses. -/
@[inline] def rd (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- `b` with byte `i` replaced by `v`; unchanged when `i` is past the end. In place when `b`
is unshared. -/
@[inline] def wr (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v h else b

/-- `ByteArray.set` keeps the size. -/
theorem size_set (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set i v h).size = b.size := by
  show (b.set i v h).data.size = b.data.size
  simp

/-- Writing keeps the size. -/
@[simp] theorem size_wr (b : ByteArray) (i : Nat) (v : UInt8) : (wr b i v).size = b.size := by
  unfold wr; split
  · exact size_set _ _ _ _
  · rfl

/-- `if` with a true condition (the 4.36 replacement for the deprecated `if_pos`). -/
theorem ite_pos {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- `if` with a false condition. -/
theorem ite_neg {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Reading after a write. -/
theorem rd_wr (b : ByteArray) (i : Nat) (v : UInt8) (j : Nat) :
    rd (wr b i v) j = if i = j ∧ i < b.size then v else rd b j := by
  unfold rd wr
  by_cases hi : i < b.size
  · simp only [hi, dite_true, and_true]
    have hs := size_set b i v hi
    by_cases hj : j < b.size
    · have hj' : j < (b.set i v hi).size := by omega
      simp only [hj', hj, dite_true]
      simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_set, Array.getElem_set]
    · have hj' : ¬ j < (b.set i v hi).size := by omega
      simp only [hj', hj, dite_false]
      have e : ¬ i = j := fun e => hj (e ▸ hi)
      simp [e]
  · simp [hi]

/-- Reading after a push. -/
theorem rd_push (b : ByteArray) (v : UInt8) (j : Nat) :
    rd (b.push v) j = if j < b.size then rd b j else if j = b.size then v else 0 := by
  unfold rd
  have hs : (b.push v).size = b.size + 1 := ByteArray.size_push
  by_cases hj : j < b.size
  · have : j < (b.push v).size := by omega
    simp only [this, hj, dite_true, ite_true]
    simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
    rw [Array.getElem_push_lt]
  · by_cases e : j = b.size
    · subst e
      have : b.size < (b.push v).size := by omega
      simp only [this, Nat.lt_irrefl, dite_true, ite_false, ite_true]
      simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
      exact Array.getElem_push_eq
    · have : ¬ j < (b.push v).size := by omega
      simp only [this, hj, e, dite_false, ite_false]

/-- Two buffers with the same size and the same bytes are equal. -/
theorem ext_rd {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ j, j < a.size → rd a j = rd b j) : a = b := by
  apply ByteArray.ext_getElem hs
  intro i hi hi'
  have := h i hi
  unfold rd at this
  simpa [hi, hi'] using this

/-- An empty buffer with room for `n` bytes has size `0`. -/
theorem size_emptyWithCapacity (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 :=
  rfl

/-- A buffer of `rows · cols` bytes, row-major, byte `(r, c)` being `g r c`: one pre-sized
allocation filled by pushing (two nested tail-recursive folds). -/
def buildRows (rows cols : Nat) (g : Nat → Nat → UInt8) : ByteArray :=
  Fold.range 0 rows (ByteArray.emptyWithCapacity (rows * cols)) fun b r =>
    Fold.range 0 cols b fun b c => b.push (g r c)

/-- One row of `buildRows`: pushing `g r 0 … g r (cols - 1)` after `r · cols` bytes. -/
theorem buildRows_row (cols : Nat) (g : Nat → Nat → UInt8) (i : Nat) (b : ByteArray)
    (hs : b.size = i * cols) (hb : ∀ r c, r < i → c < cols → rd b (r * cols + c) = g r c) :
    let b' := Fold.range 0 cols b fun b c => b.push (g i c)
    b'.size = (i + 1) * cols ∧
      ∀ r c, r < i + 1 → c < cols → rd b' (r * cols + c) = g r c := by
  intro b'
  have key := Fold.range_induction (β := ByteArray)
    (fun j b' => b'.size = i * cols + j ∧
      (∀ r c, r < i → c < cols → rd b' (r * cols + c) = g r c) ∧
      ∀ c, c < j → rd b' (i * cols + c) = g i c)
    (Nat.zero_le cols) b (fun b c => b.push (g i c))
    ⟨by omega, hb, fun c h => absurd h (Nat.not_lt_zero c)⟩
    (by
      intro j b' _ hj ⟨hs', hold, hnew⟩
      refine ⟨by rw [ByteArray.size_push, hs']; omega, fun r c hr hc => ?_, fun c hc => ?_⟩
      · have hm := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at hm
        rw [rd_push, ite_pos (by omega)]
        exact hold r c hr hc
      · rw [rd_push]
        by_cases e : c < j
        · rw [ite_pos (by omega)]; exact hnew c e
        · have : c = j := by omega
          subst this
          rw [ite_neg (by omega), ite_pos (by omega)])
  obtain ⟨hs', hold, hnew⟩ := key
  refine ⟨by rw [hs', Nat.succ_mul], fun r c hr hc => ?_⟩
  by_cases e : r = i
  · subst e; exact hnew c hc
  · exact hold r c (by omega) hc

/-- The specification of `buildRows`: its size, and byte `r · cols + c` is `g r c`. -/
theorem buildRows_spec (rows cols : Nat) (g : Nat → Nat → UInt8) :
    (buildRows rows cols g).size = rows * cols ∧
      ∀ r c, r < rows → c < cols → rd (buildRows rows cols g) (r * cols + c) = g r c :=
  Fold.range_induction (β := ByteArray)
    (fun i b => b.size = i * cols ∧ ∀ r c, r < i → c < cols → rd b (r * cols + c) = g r c)
    (Nat.zero_le rows) _ _
    ⟨by rw [size_emptyWithCapacity]; omega, fun r _ h _ => absurd h (Nat.not_lt_zero r)⟩
    (fun i b _ _ ⟨hs, hb⟩ => buildRows_row cols g i b hs hb)

/-- A buffer of `n` bytes, byte `j` being `g j`. -/
def build (n : Nat) (g : Nat → UInt8) : ByteArray := buildRows 1 n fun _ c => g c

/-- The specification of `build`. -/
theorem build_spec (n : Nat) (g : Nat → UInt8) :
    (build n g).size = n ∧ ∀ j, j < n → rd (build n g) j = g j := by
  have ⟨hs, hb⟩ := buildRows_spec 1 n fun _ c => g c
  refine ⟨by rw [build, hs]; omega, fun j hj => ?_⟩
  have := hb 0 j (by omega) hj
  simpa [build] using this

end Buf

/-! ## Colour channels by index -/

/-- Channel `k` of a colour in surface byte order: `0` red, `1` green, `2` blue, `3` (and
above) alpha. -/
def Rgba.chan (c : Rgba) : Nat → UInt8
  | 0 => c.r
  | 1 => c.g
  | 2 => c.b
  | _ => c.a

/-- Every channel of a colour is at most its alpha. -/
theorem Rgba.chan_le (c : Rgba) (k : Nat) : (c.chan k).toNat ≤ (c.chan 3).toNat := by
  match k with
  | 0 => exact c.r_le
  | 1 => exact c.g_le
  | 2 => exact c.b_le
  | _ + 3 => exact Nat.le_refl _

/-- Two colours with the same four channels are equal. -/
theorem Rgba.ext_chan {c d : Rgba} (h : ∀ k, k < 4 → c.chan k = d.chan k) : c = d :=
  Rgba.ext (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))

/-! ## Writing one pixel -/

namespace Buf

/-- Writes the four bytes `R, G, B, A` of `c` at offsets `o … o + 3`. -/
@[inline] def wr4 (b : ByteArray) (o : Nat) (c : Rgba) : ByteArray :=
  wr (wr (wr (wr b o c.r) (o + 1) c.g) (o + 2) c.b) (o + 3) c.a

/-- Writing a pixel keeps the size. -/
@[simp] theorem size_wr4 (b : ByteArray) (o : Nat) (c : Rgba) : (wr4 b o c).size = b.size := by
  simp [wr4]

/-- Reading after a pixel write inside the buffer. -/
theorem rd_wr4 (b : ByteArray) (o : Nat) (c : Rgba) (j : Nat) (h : o + 4 ≤ b.size) :
    rd (wr4 b o c) j = if o ≤ j ∧ j < o + 4 then c.chan (j - o) else rd b j := by
  simp only [wr4, rd_wr, size_wr]
  by_cases h3 : o + 3 = j
  · subst h3; simp [Rgba.chan]; omega
  by_cases h2 : o + 2 = j
  · subst h2; simp [Rgba.chan]; omega
  by_cases h1 : o + 1 = j
  · subst h1; simp [Rgba.chan]; omega
  by_cases h0 : o = j
  · subst h0; simp [Rgba.chan]; omega
  simp only [h3, h2, h1, h0, false_and, ite_false]
  rw [ite_neg (by omega)]

/-- Reading after `copySlice` of a slice that fits in both buffers. -/
theorem rd_copySlice (src dest : ByteArray) (so d len : Nat) (hs : so + len ≤ src.size)
    (hd : d + len ≤ dest.size) (j : Nat) :
    rd (src.copySlice so dest d len) j =
      if d ≤ j ∧ j < d + len then rd src (so + (j - d)) else rd dest j := by
  have hss : src.data.size = src.size := rfl
  have hds : dest.data.size = dest.size := rfl
  have e1 : (dest.extract 0 d).size = d := by rw [ByteArray.size_extract]; omega
  have e2 : (src.extract so (so + len)).size = len := by rw [ByteArray.size_extract]; omega
  have e3 : (dest.extract (d + min len (src.data.size - so)) dest.data.size).size =
      dest.size - (d + len) := by rw [ByteArray.size_extract]; omega
  have hsz : (src.copySlice so dest d len).size = dest.size := by
    rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append, e1, e2, e3]
    omega
  unfold rd
  by_cases hj : j < dest.size
  · have hj' : j < (src.copySlice so dest d len).size := by omega
    simp only [hj', hj, dite_true]
    simp only [ByteArray.copySlice_eq_append]
    have a12 : (dest.extract 0 d ++ src.extract so (so + len)).size = d + len := by
      rw [ByteArray.size_append, e1, e2]
    by_cases hlo : j < d
    · rw [ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_left (by omega),
        ByteArray.getElem_extract, ite_neg (by omega)]
      simp
    · by_cases hmid : j < d + len
      · rw [ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_right (by omega),
          ByteArray.getElem_extract, ite_pos (by omega)]
        have : so + (j - d) < src.size := by omega
        simp only [this, dite_true]
        congr 1
        omega
      · rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract,
          ite_neg (by omega)]
        congr 1
        omega
  · have : ¬ j < (src.copySlice so dest d len).size := by omega
    simp only [this, hj, dite_false]
    rw [ite_neg (by omega)]

/-- `copySlice` of a slice that fits keeps the destination's size. -/
theorem size_copySlice (src dest : ByteArray) (so d len : Nat) (hd : d + len ≤ dest.size) :
    (src.copySlice so dest d len).size = dest.size := by
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  have : src.data.size = src.size := rfl
  have : dest.data.size = dest.size := rfl
  omega

end Buf

/-! ## Offsets -/

namespace Surface

/-- The byte offset of pixel `(x, y)` in a row-major buffer `w` pixels wide. -/
def off (w x y : Nat) : Nat := 4 * (y * w + x)

/-- A run of `n` pixels starting at `(x, y)` inside a `w × h` buffer ends inside it. -/
theorem off_add_le {w h x y n : Nat} (hx : x + n ≤ w) (hy : y < h) :
    off w x y + 4 * n ≤ 4 * w * h := by
  have hm := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hy)
  rw [Nat.succ_mul] at hm
  have e : 4 * w * h = 4 * (h * w) := by rw [Nat.mul_assoc, Nat.mul_comm w h]
  unfold off; omega

/-- Byte `k < 4` of pixel `(xN, yN)` lies in the run of pixels `x0 … x1 - 1` of row `y`
exactly when `yN = y` and `x0 ≤ xN < x1`. -/
theorem off_window {w x0 x1 y xN yN k : Nat} (hx1 : x1 ≤ w) (hxN : xN < w) (hk : k < 4) :
    (off w x0 y ≤ off w xN yN + k ∧ off w xN yN + k < off w x0 y + 4 * (x1 - x0)) ↔
      (yN = y ∧ x0 ≤ xN ∧ xN < x1) := by
  unfold off
  constructor
  · intro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy yN y with hlt | heq | hgt
    · have hm := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hm
      omega
    · subst heq; omega
    · have hm := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hm
      omega
  · intro ⟨e, h1, h2⟩
    subst e; omega

end Surface

/-! ## Surfaces -/

/-- A `w × h` surface of premultiplied RGBA8 pixels, row-major, bytes `R, G, B, A` per pixel
(see the module doc). The size proof makes every in-bounds offset valid. -/
structure Surface where
  /-- Width in device pixels. -/
  w : Nat
  /-- Height in device pixels. -/
  h : Nat
  /-- The pixels: `4·w·h` bytes, row-major, `R, G, B, A` (premultiplied). -/
  bytes : ByteArray
  /-- The buffer holds exactly the pixels. -/
  size_eq : bytes.size = 4 * w * h

namespace Surface

/-- `(x, y)` is a pixel of the surface: `0 ≤ x < w` and `0 ≤ y < h`. -/
def InB (s : Surface) (x y : Int) : Prop := 0 ≤ x ∧ x < s.w ∧ 0 ≤ y ∧ y < s.h

instance (s : Surface) (x y : Int) : Decidable (s.InB x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The surface's pixels as a device rectangle `[0, w) × [0, h)`. -/
def bounds (s : Surface) : IRect := ⟨0, 0, s.w, s.h⟩

/-- Raw byte `k` (`0` R, `1` G, `2` B, `3` A) of pixel `(x, y)`; `0` outside the surface. -/
def chanAt (s : Surface) (x y : Int) (k : Nat) : UInt8 :=
  if s.InB x y then Buf.rd s.bytes (off s.w x.toNat y.toNat + k) else 0

/-- `c` clamped to at most `a`. -/
@[inline] def clampTo (c a : UInt8) : UInt8 := if c.toNat ≤ a.toNat then c else a

/-- A clamped channel is at most the bound. -/
theorem clampTo_le (c a : UInt8) : (clampTo c a).toNat ≤ a.toNat := by
  unfold clampTo; split <;> omega

/-- Clamping a channel that is already at most the bound changes nothing. -/
theorem clampTo_of_le {c a : UInt8} (h : c.toNat ≤ a.toNat) : clampTo c a = c := by
  unfold clampTo; simp [h]

/-- The colour of pixel `(x, y)`; `Rgba.transparent` outside the surface. Colour channels
are clamped to alpha, so the result is always premultiplied (see the module doc). -/
def get (s : Surface) (x y : Int) : Rgba :=
  let a := s.chanAt x y 3
  ⟨clampTo (s.chanAt x y 0) a, clampTo (s.chanAt x y 1) a, clampTo (s.chanAt x y 2) a, a,
    clampTo_le _ _, clampTo_le _ _, clampTo_le _ _⟩

/-- A pixel whose four raw bytes are those of a colour reads back as that colour. -/
theorem get_eq_of_chan {s : Surface} {x y : Int} {c : Rgba}
    (h : ∀ k, k < 4 → s.chanAt x y k = c.chan k) : s.get x y = c := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [Rgba.chan] at h0 h1 h2 h3
  apply Rgba.ext <;> simp only [get, h0, h1, h2, h3]
  · exact clampTo_of_le c.r_le
  · exact clampTo_of_le c.g_le
  · exact clampTo_of_le c.b_le

/-- Two pixels with the same raw bytes have the same colour. -/
theorem get_congr {s t : Surface} {x y x' y' : Int}
    (h : ∀ k, k < 4 → s.chanAt x y k = t.chanAt x' y' k) : s.get x y = t.get x' y' := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [get, h0, h1, h2, h3]

/-- Outside the surface every raw byte is `0`. -/
theorem chanAt_of_not_inB {s : Surface} {x y : Int} (h : ¬ s.InB x y) (k : Nat) :
    s.chanAt x y k = 0 := by
  unfold chanAt; simp [h]

/-- Outside the surface `get` is transparent. -/
theorem get_of_not_inB {s : Surface} {x y : Int} (h : ¬ s.InB x y) :
    s.get x y = Rgba.transparent :=
  get_eq_of_chan fun k _ => by
    rw [chanAt_of_not_inB h]
    match k with
    | 0 | 1 | 2 | 3 => rfl

/-- The premultiplied invariant of the raw bytes: at every pixel each colour byte is at most
the alpha byte. Holds for `new`; preserved by `set`, `fillRect`, `copyRows`. -/
def Premul (s : Surface) : Prop :=
  ∀ (x y : Int) (k : Nat), k < 3 → (s.chanAt x y k).toNat ≤ (s.chanAt x y 3).toNat

/-- Under `Premul`, `get` returns the raw bytes unchanged (clamping is the identity). -/
theorem get_chan_of_premul {s : Surface} (hp : s.Premul) (x y : Int) {k : Nat} (hk : k < 4) :
    (s.get x y).chan k = s.chanAt x y k := by
  match k, hk with
  | 0, _ => exact clampTo_of_le (hp x y 0 (by decide))
  | 1, _ => exact clampTo_of_le (hp x y 1 (by decide))
  | 2, _ => exact clampTo_of_le (hp x y 2 (by decide))
  | 3, _ => rfl

/-- In-bounds raw bytes are bytes of the buffer. -/
theorem chanAt_of_inB {s : Surface} {x y : Int} (h : s.InB x y) (k : Nat) :
    s.chanAt x y k = Buf.rd s.bytes (off s.w x.toNat y.toNat + k) := by
  unfold chanAt; simp [h]

/-! ### Creation (S-7) -/

/-- The surface is within the side limit: `w ≤ lim.side` and `h ≤ lim.side` (S-7). -/
def Bounded (s : Surface) (lim : Limits) : Prop := s.w ≤ lim.side ∧ s.h ≤ lim.side

/-- A new transparent `w × h` surface; fails with `Error.limitExceeded .side` when a side
exceeds `lim.side` (Plan.md §3.7, S-7). -/
def new (lim : Limits) (w h : Nat) : Result Surface :=
  if w ≤ lim.side then
    if h ≤ lim.side then
      .ok ⟨w, h, Buf.build (4 * w * h) (fun _ => 0), (Buf.build_spec _ _).1⟩
    else .error (.limitExceeded .side h lim.side)
  else .error (.limitExceeded .side w lim.side)

/-- A surface from raw bytes (`R, G, B, A` premultiplied, row-major), if the size matches.
Clamping in `get` keeps reads premultiplied even when the bytes are not. -/
def ofBytes? (w h : Nat) (b : ByteArray) : Option Surface :=
  if hs : b.size = 4 * w * h then some ⟨w, h, b, hs⟩ else none

/-- `new` succeeds exactly when both sides are within `lim.side`, with a bounded surface of
the requested size whose every byte is `0` (transparent). -/
theorem new_eq_ok {lim : Limits} {w h : Nat} {s : Surface} (hn : new lim w h = .ok s) :
    s.w = w ∧ s.h = h ∧ s.Bounded lim ∧ ∀ x y k, s.chanAt x y k = 0 := by
  unfold new at hn
  by_cases hw : w ≤ lim.side
  · by_cases hh : h ≤ lim.side
    · simp only [hw, hh, ite_true, Except.ok.injEq] at hn
      subst hn
      refine ⟨rfl, rfl, ⟨hw, hh⟩, fun x y k => ?_⟩
      unfold chanAt
      split
      · unfold Buf.rd
        split
        · next hj =>
          have := (Buf.build_spec (4 * w * h) (fun _ => (0 : UInt8))).2 _ (by
            rw [(Buf.build_spec _ _).1] at hj; exact hj)
          unfold Buf.rd at this
          simpa [hj] using this
        · rfl
      · rfl
    · simp [hw, hh] at hn
  · simp [hw] at hn

/-- `new` fails exactly when a side exceeds `lim.side`, with the error naming the side
limit and the offending side. -/
theorem new_eq_error {lim : Limits} {w h : Nat} {e : Error} (hn : new lim w h = .error e) :
    (lim.side < w ∧ e = .limitExceeded .side w lim.side) ∨
      (w ≤ lim.side ∧ lim.side < h ∧ e = .limitExceeded .side h lim.side) := by
  unfold new at hn
  by_cases hw : w ≤ lim.side
  · by_cases hh : h ≤ lim.side
    · simp [hw, hh] at hn
    · simp only [hw, hh, ite_true, ite_false, Except.error.injEq] at hn
      exact Or.inr ⟨hw, by omega, hn.symm⟩
  · simp only [hw, ite_false, Except.error.injEq] at hn
    exact Or.inl ⟨by omega, hn.symm⟩

/-- `new` succeeds when both sides are within the limit. -/
theorem new_isOk {lim : Limits} {w h : Nat} (hw : w ≤ lim.side) (hh : h ≤ lim.side) :
    ∃ s, new lim w h = .ok s := by
  unfold new; simp [hw, hh]

/-- A new surface is premultiplied. -/
theorem new_premul {lim : Limits} {w h : Nat} {s : Surface} (hn : new lim w h = .ok s) :
    s.Premul := by
  have ⟨_, _, _, h0⟩ := new_eq_ok hn
  intro x y k _
  rw [h0, h0]; exact Nat.le_refl _

/-- A bounded surface's buffer holds `4·w·h ≤ 4·lim.side²` bytes (S-7). -/
theorem size_le_of_bounded {s : Surface} {lim : Limits} (hb : s.Bounded lim) :
    s.bytes.size = 4 * s.w * s.h ∧ s.bytes.size ≤ 4 * lim.side * lim.side := by
  refine ⟨s.size_eq, ?_⟩
  rw [s.size_eq, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hb.1 hb.2)

/-! ### Writing one pixel -/

/-- `s` with pixel `(x, y)` set to `c`; unchanged when `(x, y)` is outside the surface. In
place when `s` is unshared. -/
def set (s : Surface) (x y : Int) (c : Rgba) : Surface :=
  if s.InB x y then
    match s with
    | ⟨w, h, b, hs⟩ =>
      ⟨w, h, Buf.wr4 b (off w x.toNat y.toNat) c, by rw [Buf.size_wr4]; exact hs⟩
  else s

/-- `set` keeps the width. -/
@[simp] theorem set_w (s : Surface) (x y : Int) (c : Rgba) : (s.set x y c).w = s.w := by
  unfold set; split <;> rfl

/-- `set` keeps the height. -/
@[simp] theorem set_h (s : Surface) (x y : Int) (c : Rgba) : (s.set x y c).h = s.h := by
  unfold set; split <;> rfl

/-- The buffer after `set`. -/
theorem set_bytes (s : Surface) (x y : Int) (c : Rgba) :
    (s.set x y c).bytes =
      if s.InB x y then Buf.wr4 s.bytes (off s.w x.toNat y.toNat) c else s.bytes := by
  unfold set; split <;> rfl

/-- The raw bytes after `set`: pixel `(x, y)` (if inside) holds `c`, every other pixel is
unchanged. -/
theorem chanAt_set (s : Surface) (x y : Int) (c : Rgba) (x' y' : Int) {k : Nat} (hk : k < 4) :
    (s.set x y c).chanAt x' y' k =
      if x' = x ∧ y' = y ∧ s.InB x y then c.chan k else s.chanAt x' y' k := by
  have hs := s.size_eq
  have eB : (s.set x y c).InB x' y' ↔ s.InB x' y' := by unfold InB; rw [set_w, set_h]
  by_cases hb' : s.InB x' y'
  · rw [chanAt_of_inB (eB.mpr hb'), chanAt_of_inB hb', set_bytes, set_w]
    by_cases hb : s.InB x y
    · rw [Buf.ite_pos hb]
      have ⟨_, _, _, _⟩ := hb
      have ⟨_, _, _, _⟩ := hb'
      rw [Buf.rd_wr4 _ _ _ _ (by rw [hs]; exact off_add_le (n := 1) (by omega) (by omega))]
      have hw := off_window (w := s.w) (x0 := x.toNat) (x1 := x.toNat + 1) (y := y.toNat)
        (xN := x'.toNat) (yN := y'.toNat) (k := k) (by omega) (by omega) hk
      simp only [Nat.add_sub_cancel_left, Nat.mul_one] at hw
      by_cases e : x' = x ∧ y' = y
      · rw [Buf.ite_pos (hw.mpr (by omega)), Buf.ite_pos ⟨e.1, e.2, hb⟩]
        obtain ⟨rfl, rfl⟩ := e
        congr 1; omega
      · have hn : ¬ (x' = x ∧ y' = y ∧ s.InB x y) := fun hh => e ⟨hh.1, hh.2.1⟩
        rw [Buf.ite_neg hn, Buf.ite_neg]
        intro hh
        exact e (by have := hw.mp hh; omega)
    · have hn : ¬ (x' = x ∧ y' = y ∧ s.InB x y) := fun hh => hb hh.2.2
      rw [Buf.ite_neg hb, Buf.ite_neg hn]
  · have hn : ¬ (x' = x ∧ y' = y ∧ s.InB x y) := fun hh => hb' (hh.1 ▸ hh.2.1 ▸ hh.2.2)
    rw [chanAt_of_not_inB (fun hh => hb' (eB.mp hh)), chanAt_of_not_inB hb', Buf.ite_neg hn]

/-- **get after set.** Reading pixel `p'` after setting pixel `p` to `c` gives `c` if
`p' = p` and `p` is inside the surface, and the old colour otherwise. -/
theorem get_set (s : Surface) (x y : Int) (c : Rgba) (x' y' : Int) :
    (s.set x y c).get x' y' = if x' = x ∧ y' = y ∧ s.InB x y then c else s.get x' y' := by
  split
  · next hh => exact get_eq_of_chan fun k hk => by rw [chanAt_set _ _ _ _ _ _ hk, Buf.ite_pos hh]
  · next hh => exact get_congr fun k hk => by rw [chanAt_set _ _ _ _ _ _ hk, Buf.ite_neg hh]

/-- get after set at the same in-bounds pixel. -/
theorem get_set_self (s : Surface) {x y : Int} (c : Rgba) (h : s.InB x y) :
    (s.set x y c).get x y = c := by
  rw [get_set]; simp [h]

/-- get after set at a different pixel. -/
theorem get_set_ne (s : Surface) {x y x' y' : Int} (c : Rgba) (h : x' ≠ x ∨ y' ≠ y) :
    (s.set x y c).get x' y' = s.get x' y' := by
  rw [get_set, Buf.ite_neg]; omega

/-- `set` preserves the premultiplied invariant. -/
theorem set_premul {s : Surface} (hp : s.Premul) (x y : Int) (c : Rgba) :
    (s.set x y c).Premul := by
  intro x' y' k hk
  rw [chanAt_set _ _ _ _ _ _ (by omega), chanAt_set _ _ _ _ _ _ (by decide)]
  split
  · exact c.chan_le k
  · exact hp x' y' k hk

/-! ### Filling a rectangle -/

/-- The loop of `fillRect`: writes `c` to the pixels `[x0, x1) × [y0, y1)` of a buffer `w`
pixels wide, row by row (two nested tail-recursive folds). -/
def fillLoop (w x0 x1 y0 y1 : Nat) (c : Rgba) (b : ByteArray) : ByteArray :=
  Fold.range y0 y1 b fun b y => Fold.range x0 x1 b fun b x => Buf.wr4 b (off w x y) c

/-- The invariant of `fillLoop` after the rows before `y` and, in row `y`, the columns
before `x`. -/
def FillInv (w h x0 x1 y0 : Nat) (c : Rgba) (b₀ : ByteArray) (y x : Nat) (b : ByteArray) :
    Prop :=
  b.size = 4 * w * h ∧ ∀ xN yN k, xN < w → yN < h → k < 4 →
    Buf.rd b (off w xN yN + k) =
      if (x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y) ∨ (yN = y ∧ x0 ≤ xN ∧ xN < x) then
        c.chan k
      else Buf.rd b₀ (off w xN yN + k)

/-- One row of `fillLoop`. -/
theorem fillLoop_row {w h x0 x1 y0 y : Nat} {c : Rgba} {b₀ b : ByteArray} (hx : x0 ≤ x1)
    (hx1 : x1 ≤ w) (hy : y < h) (hinv : FillInv w h x0 x1 y0 c b₀ y x0 b) :
    FillInv w h x0 x1 y0 c b₀ y x1 (Fold.range x0 x1 b fun b x => Buf.wr4 b (off w x y) c) := by
  refine Fold.range_induction (β := ByteArray) (FillInv w h x0 x1 y0 c b₀ y) hx b _ hinv ?_
  intro x b _ hxl ⟨hs, hb⟩
  refine ⟨by rw [Buf.size_wr4, hs], fun xN yN k hxN hyN hk => ?_⟩
  rw [Buf.rd_wr4 _ _ _ _ (by rw [hs]; exact off_add_le (n := 1) (by omega) hy),
    hb xN yN k hxN hyN hk]
  have hw := off_window (w := w) (x0 := x) (x1 := x + 1) (y := y) (xN := xN) (yN := yN)
    (k := k) (by omega) hxN hk
  simp only [Nat.add_sub_cancel_left, Nat.mul_one] at hw
  by_cases e : yN = y ∧ xN = x
  · rw [Buf.ite_pos (hw.mpr (by omega)), Buf.ite_pos (Or.inr ⟨e.1, by omega, by omega⟩)]
    obtain ⟨rfl, rfl⟩ := e
    congr 1; omega
  · rw [Buf.ite_neg (fun hh => e (by have := hw.mp hh; omega))]
    by_cases hc :
        (x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y) ∨ (yN = y ∧ x0 ≤ xN ∧ xN < x)
    · rw [Buf.ite_pos hc, Buf.ite_pos (by omega)]
    · rw [Buf.ite_neg hc, Buf.ite_neg (by omega)]

/-- The specification of `fillLoop`: size kept; pixels in the box hold `c`, all others are
unchanged. -/
theorem fillLoop_spec {w h x0 x1 y0 y1 : Nat} (c : Rgba) {b : ByteArray}
    (hs : b.size = 4 * w * h) (hx : x0 ≤ x1) (hx1 : x1 ≤ w) (hy : y0 ≤ y1) (hy1 : y1 ≤ h) :
    (fillLoop w x0 x1 y0 y1 c b).size = 4 * w * h ∧
      ∀ xN yN k, xN < w → yN < h → k < 4 →
        Buf.rd (fillLoop w x0 x1 y0 y1 c b) (off w xN yN + k) =
          if x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y1 then c.chan k
          else Buf.rd b (off w xN yN + k) := by
  have key := Fold.range_induction (β := ByteArray)
    (fun y b' => FillInv w h x0 x1 y0 c b y x0 b') hy b
    (fun b y => Fold.range x0 x1 b fun b x => Buf.wr4 b (off w x y) c)
    ⟨hs, fun xN yN k _ _ _ => by rw [Buf.ite_neg (by omega)]⟩
    (by
      intro y b' _ hyl hinv
      have := fillLoop_row (y := y) hx hx1 (by omega) hinv
      refine ⟨this.1, fun xN yN k hxN hyN hk => ?_⟩
      rw [this.2 xN yN k hxN hyN hk]
      by_cases hc :
          (x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y) ∨ (yN = y ∧ x0 ≤ xN ∧ xN < x1)
      · rw [Buf.ite_pos hc, Buf.ite_pos (by omega)]
      · rw [Buf.ite_neg hc, Buf.ite_neg (by omega)])
  unfold fillLoop
  refine ⟨key.1, fun xN yN k hxN hyN hk => ?_⟩
  rw [key.2 xN yN k hxN hyN hk]
  by_cases hc : x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y1
  · rw [Buf.ite_pos (Or.inl hc), Buf.ite_pos hc]
  · rw [Buf.ite_neg (by omega), Buf.ite_neg hc]

/-- The first pixel index of the span `[a, b)` clipped to `[0, n)`. -/
def clipLo (a : Int) (n : Nat) : Nat := min a.toNat n

/-- The end (exclusive) of the span `[a, b)` clipped to `[0, n)`; never below `clipLo`. -/
def clipHi (a b : Int) (n : Nat) : Nat := max (clipLo a n) (min b.toNat n)

/-- A pixel index inside `[0, n)` lies in the clipped span exactly when it lies in `[a, b)`. -/
theorem clip_mem {a b : Int} {n xN : Nat} (h : xN < n) :
    (clipLo a n ≤ xN ∧ xN < clipHi a b n) ↔ (a ≤ xN ∧ (xN : Int) < b) := by
  unfold clipHi clipLo; omega

/-- `s` with the pixels of `r ∩ bounds` set to `c` (no blending: the pixels are replaced).
In place when `s` is unshared. -/
def fillRect (s : Surface) (r : IRect) (c : Rgba) : Surface :=
  match s with
  | ⟨w, h, b, hs⟩ =>
    ⟨w, h,
      fillLoop w (clipLo r.x0 w) (clipHi r.x0 r.x1 w) (clipLo r.y0 h) (clipHi r.y0 r.y1 h) c b,
      (fillLoop_spec c hs (by unfold clipHi; omega) (by unfold clipHi clipLo; omega)
        (by unfold clipHi; omega) (by unfold clipHi clipLo; omega)).1⟩

/-- `fillRect` keeps the width. -/
@[simp] theorem fillRect_w (s : Surface) (r : IRect) (c : Rgba) : (s.fillRect r c).w = s.w := rfl

/-- `fillRect` keeps the height. -/
@[simp] theorem fillRect_h (s : Surface) (r : IRect) (c : Rgba) : (s.fillRect r c).h = s.h := rfl

/-- The raw bytes after `fillRect`: pixels of `r` inside the surface hold `c`, all others are
unchanged. -/
theorem chanAt_fillRect (s : Surface) (r : IRect) (c : Rgba) (x y : Int) {k : Nat}
    (hk : k < 4) :
    (s.fillRect r c).chanAt x y k =
      if r.contains ⟨x, y⟩ ∧ s.InB x y then c.chan k else s.chanAt x y k := by
  by_cases hb : s.InB x y
  · rw [chanAt_of_inB (s := s.fillRect r c) hb, chanAt_of_inB hb, fillRect_w]
    obtain ⟨w, h, b, hs⟩ := s
    have hb2 : 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h := hb
    have ⟨_, _, _, _⟩ := hb2
    have := (fillLoop_spec (w := w) (h := h) (x0 := clipLo r.x0 w) (x1 := clipHi r.x0 r.x1 w)
      (y0 := clipLo r.y0 h) (y1 := clipHi r.y0 r.y1 h) c hs (by unfold clipHi; omega)
      (by unfold clipHi clipLo; omega) (by unfold clipHi; omega)
      (by unfold clipHi clipLo; omega)).2 x.toNat y.toNat k (by omega) (by omega) hk
    show Buf.rd (fillLoop w _ _ _ _ c b) _ = _
    rw [this]
    have ex := clip_mem (a := r.x0) (b := r.x1) (n := w) (xN := x.toNat) (by omega)
    have ey := clip_mem (a := r.y0) (b := r.y1) (n := h) (xN := y.toNat) (by omega)
    by_cases hc : r.contains ⟨x, y⟩
    · simp only [GRect.contains] at hc
      rw [Buf.ite_pos (by omega), Buf.ite_pos ⟨by simp only [GRect.contains]; omega, hb⟩]
    · simp only [GRect.contains] at hc
      rw [Buf.ite_neg (by omega), Buf.ite_neg (fun hh => hc (by
        have := hh.1; simp only [GRect.contains] at this; omega))]
  · rw [chanAt_of_not_inB hb, chanAt_of_not_inB (s := s.fillRect r c) hb,
      Buf.ite_neg (fun hh => hb hh.2)]

/-- **get after fillRect.** -/
theorem get_fillRect (s : Surface) (r : IRect) (c : Rgba) (x y : Int) :
    (s.fillRect r c).get x y = if r.contains ⟨x, y⟩ ∧ s.InB x y then c else s.get x y := by
  split
  · next hh =>
    exact get_eq_of_chan fun k hk => by rw [chanAt_fillRect _ _ _ _ _ hk, Buf.ite_pos hh]
  · next hh => exact get_congr fun k hk => by rw [chanAt_fillRect _ _ _ _ _ hk, Buf.ite_neg hh]

/-- `fillRect` preserves the premultiplied invariant. -/
theorem fillRect_premul {s : Surface} (hp : s.Premul) (r : IRect) (c : Rgba) :
    (s.fillRect r c).Premul := by
  intro x y k hk
  rw [chanAt_fillRect _ _ _ _ _ (by omega), chanAt_fillRect _ _ _ _ _ (by decide)]
  split
  · exact c.chan_le k
  · exact hp x y k hk

/-! ### Copying rows -/

/-- The loop of `copyRows`: for each destination row `y ∈ [y0, y1)`, copies the run of
pixels `x0 … x1 - 1` from source row `sy0 + (y - y0)`, column `sx0`, with one `copySlice`
(a `memcpy`) per row. -/
def copyLoop (sb : ByteArray) (sw dw x0 x1 y0 y1 sx0 sy0 : Nat) (b : ByteArray) : ByteArray :=
  Fold.range y0 y1 b fun b y =>
    sb.copySlice (off sw sx0 (sy0 + (y - y0))) b (off dw x0 y) (4 * (x1 - x0))

/-- The specification of `copyLoop`. -/
theorem copyLoop_spec {sb b : ByteArray} {sw sh dw dh x0 x1 y0 y1 sx0 sy0 : Nat}
    (hb : b.size = 4 * dw * dh) (hsb : sb.size = 4 * sw * sh) (hx : x0 ≤ x1) (hx1 : x1 ≤ dw)
    (hy : y0 ≤ y1) (hy1 : y1 ≤ dh) (hsx : sx0 + (x1 - x0) ≤ sw)
    (hsy : sy0 + (y1 - y0) ≤ sh) :
    (copyLoop sb sw dw x0 x1 y0 y1 sx0 sy0 b).size = 4 * dw * dh ∧
      ∀ xN yN k, xN < dw → yN < dh → k < 4 →
        Buf.rd (copyLoop sb sw dw x0 x1 y0 y1 sx0 sy0 b) (off dw xN yN + k) =
          if x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y1 then
            Buf.rd sb (off sw (sx0 + (xN - x0)) (sy0 + (yN - y0)) + k)
          else Buf.rd b (off dw xN yN + k) := by
  have key := Fold.range_induction (β := ByteArray)
    (fun y b' => b'.size = 4 * dw * dh ∧ ∀ xN yN k, xN < dw → yN < dh → k < 4 →
        Buf.rd b' (off dw xN yN + k) =
          if x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y then
            Buf.rd sb (off sw (sx0 + (xN - x0)) (sy0 + (yN - y0)) + k)
          else Buf.rd b (off dw xN yN + k)) hy b
    (fun b y => sb.copySlice (off sw sx0 (sy0 + (y - y0))) b (off dw x0 y) (4 * (x1 - x0)))
    ⟨hb, fun xN yN k _ _ _ => by rw [Buf.ite_neg (by omega)]⟩
    (by
      intro y b' _ hyl ⟨hs', hold⟩
      have hS : off sw sx0 (sy0 + (y - y0)) + 4 * (x1 - x0) ≤ sb.size := by
        rw [hsb]; exact off_add_le hsx (by omega)
      have hD : off dw x0 y + 4 * (x1 - x0) ≤ b'.size := by
        rw [hs']; exact off_add_le (by omega) (by omega)
      refine ⟨by rw [Buf.size_copySlice _ _ _ _ _ hD, hs'], fun xN yN k hxN hyN hk => ?_⟩
      rw [Buf.rd_copySlice _ _ _ _ _ hS hD, hold xN yN k hxN hyN hk]
      have hw := off_window (w := dw) (x0 := x0) (x1 := x1) (y := y) (xN := xN) (yN := yN)
        (k := k) hx1 hxN hk
      by_cases e : yN = y ∧ x0 ≤ xN ∧ xN < x1
      · rw [Buf.ite_pos (hw.mpr e), Buf.ite_pos (by omega)]
        obtain ⟨rfl, _, _⟩ := e
        congr 1; unfold off; omega
      · rw [Buf.ite_neg (fun hh => e (hw.mp hh))]
        by_cases hc : x0 ≤ xN ∧ xN < x1 ∧ y0 ≤ yN ∧ yN < y
        · rw [Buf.ite_pos hc, Buf.ite_pos (by omega)]
        · rw [Buf.ite_neg hc, Buf.ite_neg (by omega)])
  unfold copyLoop
  exact key

/-- The destination box of `copyRows` in a destination of size `dw × dh`, before the
emptiness test: columns `[copyX0, copyX1)` and rows `[copyY0, copyY1)`. -/
def copyX0 (r : IRect) (dw : Nat) (d : IPoint) : Nat :=
  clipLo (max r.x0 0 + d.x) dw
/-- See `copyX0`. -/
def copyX1 (src : Surface) (r : IRect) (dw : Nat) (d : IPoint) : Nat :=
  clipHi (max r.x0 0 + d.x) (min r.x1 src.w + d.x) dw
/-- See `copyX0`. -/
def copyY0 (r : IRect) (dh : Nat) (d : IPoint) : Nat :=
  clipLo (max r.y0 0 + d.y) dh
/-- See `copyX0`. -/
def copyY1 (src : Surface) (r : IRect) (dh : Nat) (d : IPoint) : Nat :=
  clipHi (max r.y0 0 + d.y) (min r.y1 src.h + d.y) dh

/-- The facts `copyRows` needs about a non-empty box. -/
theorem copyBox_ok (src : Surface) (r : IRect) (dw dh : Nat) (d : IPoint)
    (hne : copyX0 r dw d < copyX1 src r dw d ∧ copyY0 r dh d < copyY1 src r dh d) :
    copyX1 src r dw d ≤ dw ∧ copyY1 src r dh d ≤ dh ∧
      (copyX0 r dw d - d.x).toNat + (copyX1 src r dw d - copyX0 r dw d) ≤ src.w ∧
      (copyY0 r dh d - d.y).toNat + (copyY1 src r dh d - copyY0 r dh d) ≤ src.h := by
  unfold copyX0 copyX1 copyY0 copyY1 clipHi clipLo at *
  omega

/-- `dst` with the pixels of `r ∩ src.bounds`, moved by `d`, copied from `src` (clipped to
`dst`): `dst[p] := src[p - d]` wherever `p ∈ dst.bounds`, `p - d ∈ r` and
`p - d ∈ src.bounds`. Pixels are replaced, not blended. One `copySlice` per row; in place when
`dst` is unshared. To scroll inside one surface pass it as both `src` and `dst`. -/
def copyRows (src : Surface) (r : IRect) (dst : Surface) (d : IPoint) : Surface :=
  match dst with
  | ⟨w, h, b, hs⟩ =>
    let x0 := copyX0 r w d
    let x1 := copyX1 src r w d
    let y0 := copyY0 r h d
    let y1 := copyY1 src r h d
    if hne : x0 < x1 ∧ y0 < y1 then
      have ok := copyBox_ok src r w h d hne
      ⟨w, h, copyLoop src.bytes src.w w x0 x1 y0 y1 (x0 - d.x).toNat (y0 - d.y).toNat b,
        (copyLoop_spec hs src.size_eq (by omega) ok.1 (by omega) ok.2.1 ok.2.2.1 ok.2.2.2).1⟩
    else ⟨w, h, b, hs⟩

/-- `copyRows` keeps the width. -/
@[simp] theorem copyRows_w (src : Surface) (r : IRect) (dst : Surface) (d : IPoint) :
    (copyRows src r dst d).w = dst.w := by
  obtain ⟨w, h, b, hs⟩ := dst
  unfold copyRows; dsimp only; split <;> rfl

/-- `copyRows` keeps the height. -/
@[simp] theorem copyRows_h (src : Surface) (r : IRect) (dst : Surface) (d : IPoint) :
    (copyRows src r dst d).h = dst.h := by
  obtain ⟨w, h, b, hs⟩ := dst
  unfold copyRows; dsimp only; split <;> rfl

/-- The buffer after `copyRows`. -/
theorem copyRows_bytes (src : Surface) (r : IRect) (dst : Surface) (d : IPoint) :
    (copyRows src r dst d).bytes =
      if copyX0 r dst.w d < copyX1 src r dst.w d ∧ copyY0 r dst.h d < copyY1 src r dst.h d then
        copyLoop src.bytes src.w dst.w (copyX0 r dst.w d) (copyX1 src r dst.w d)
          (copyY0 r dst.h d) (copyY1 src r dst.h d) (copyX0 r dst.w d - d.x).toNat
          (copyY0 r dst.h d - d.y).toNat dst.bytes
      else dst.bytes := by
  obtain ⟨w, h, b, hs⟩ := dst
  unfold copyRows; dsimp only
  split <;> rfl

/-- A destination column lies in the box exactly when its source column lies in `r` and in
`src`. -/
theorem copyX_mem (src : Surface) (r : IRect) {dw xN : Nat} (d : IPoint) (h : xN < dw) :
    (copyX0 r dw d ≤ xN ∧ xN < copyX1 src r dw d) ↔
      (r.x0 ≤ xN - d.x ∧ xN - d.x < r.x1 ∧ 0 ≤ xN - d.x ∧ xN - d.x < src.w) := by
  unfold copyX0 copyX1
  rw [clip_mem h]; omega

/-- A destination row lies in the box exactly when its source row lies in `r` and in `src`. -/
theorem copyY_mem (src : Surface) (r : IRect) {dh yN : Nat} (d : IPoint) (h : yN < dh) :
    (copyY0 r dh d ≤ yN ∧ yN < copyY1 src r dh d) ↔
      (r.y0 ≤ yN - d.y ∧ yN - d.y < r.y1 ∧ 0 ≤ yN - d.y ∧ yN - d.y < src.h) := by
  unfold copyY0 copyY1
  rw [clip_mem h]; omega

/-- The raw bytes after `copyRows`: pixel `p` of `dst` holds the bytes of `src` at `p - d`
when `p` is in `dst`, `p - d` in `r` and in `src`; every other pixel is unchanged. -/
theorem chanAt_copyRows (src : Surface) (r : IRect) (dst : Surface) (d : IPoint) (x y : Int)
    {k : Nat} (hk : k < 4) :
    (copyRows src r dst d).chanAt x y k =
      if dst.InB x y ∧ r.contains ⟨x - d.x, y - d.y⟩ ∧ src.InB (x - d.x) (y - d.y) then
        src.chanAt (x - d.x) (y - d.y) k
      else dst.chanAt x y k := by
  have eB : (copyRows src r dst d).InB x y ↔ dst.InB x y := by
    unfold InB; rw [copyRows_w, copyRows_h]
  by_cases hb : dst.InB x y
  · have ⟨_, _, _, _⟩ := hb
    rw [chanAt_of_inB (eB.mpr hb), chanAt_of_inB hb, copyRows_bytes, copyRows_w]
    have mx := copyX_mem src r d (dw := dst.w) (xN := x.toNat) (by omega)
    have my := copyY_mem src r d (dh := dst.h) (yN := y.toNat) (by omega)
    have cx : ((x.toNat : Nat) : Int) = x := Int.toNat_of_nonneg (by omega)
    have cy : ((y.toNat : Nat) : Int) = y := Int.toNat_of_nonneg (by omega)
    rw [cx] at mx; rw [cy] at my
    have iff : (r.contains ⟨x - d.x, y - d.y⟩ ∧ src.InB (x - d.x) (y - d.y)) ↔
        ((copyX0 r dst.w d ≤ x.toNat ∧ x.toNat < copyX1 src r dst.w d) ∧
          (copyY0 r dst.h d ≤ y.toNat ∧ y.toNat < copyY1 src r dst.h d)) := by
      rw [mx, my]; simp only [GRect.contains, InB]; omega
    by_cases hne : copyX0 r dst.w d < copyX1 src r dst.w d ∧
        copyY0 r dst.h d < copyY1 src r dst.h d
    · rw [Buf.ite_pos hne]
      have ok := copyBox_ok src r dst.w dst.h d hne
      rw [(copyLoop_spec dst.size_eq src.size_eq (by omega) ok.1 (by omega) ok.2.1 ok.2.2.1
        ok.2.2.2).2 x.toNat y.toNat k (by omega) (by omega) hk]
      by_cases hc : r.contains ⟨x - d.x, y - d.y⟩ ∧ src.InB (x - d.x) (y - d.y)
      · have hbox := iff.mp hc
        rw [Buf.ite_pos (by omega), Buf.ite_pos ⟨hb, hc⟩, chanAt_of_inB hc.2]
        have hx0 : 0 ≤ (copyX0 r dst.w d : Int) - d.x := by
          have := (copyX_mem src r d (dw := dst.w) (xN := copyX0 r dst.w d)
            (by omega)).mp ⟨Nat.le_refl _, by omega⟩
          omega
        have hy0 : 0 ≤ (copyY0 r dst.h d : Int) - d.y := by
          have := (copyY_mem src r d (dh := dst.h) (yN := copyY0 r dst.h d)
            (by omega)).mp ⟨Nat.le_refl _, by omega⟩
          omega
        have ex : ((copyX0 r dst.w d : Int) - d.x).toNat + (x.toNat - copyX0 r dst.w d) =
            (x - d.x).toNat := by omega
        have ey : ((copyY0 r dst.h d : Int) - d.y).toNat + (y.toNat - copyY0 r dst.h d) =
            (y - d.y).toNat := by omega
        rw [ex, ey]
      · rw [Buf.ite_neg (fun hh => hc (iff.mpr ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩)),
          Buf.ite_neg (fun hh => hc hh.2)]
    · rw [Buf.ite_neg hne, Buf.ite_neg]
      intro ⟨_, hc⟩
      have := iff.mp hc
      exact hne ⟨by omega, by omega⟩
  · rw [chanAt_of_not_inB (fun hh => hb (eB.mp hh)), chanAt_of_not_inB hb,
      Buf.ite_neg (fun hh => hb hh.1)]

/-- **get after copyRows.** -/
theorem get_copyRows (src : Surface) (r : IRect) (dst : Surface) (d : IPoint) (x y : Int) :
    (copyRows src r dst d).get x y =
      if dst.InB x y ∧ r.contains ⟨x - d.x, y - d.y⟩ ∧ src.InB (x - d.x) (y - d.y) then
        src.get (x - d.x) (y - d.y)
      else dst.get x y := by
  split
  · next hh => exact get_congr fun k hk => by rw [chanAt_copyRows _ _ _ _ _ _ hk, Buf.ite_pos hh]
  · next hh => exact get_congr fun k hk => by rw [chanAt_copyRows _ _ _ _ _ _ hk, Buf.ite_neg hh]

/-- `copyRows` between premultiplied surfaces gives a premultiplied surface. -/
theorem copyRows_premul {src dst : Surface} (hs : src.Premul) (hd : dst.Premul) (r : IRect)
    (d : IPoint) : (copyRows src r dst d).Premul := by
  intro x y k hk
  rw [chanAt_copyRows _ _ _ _ _ _ (by omega), chanAt_copyRows _ _ _ _ _ _ (by decide)]
  split
  · exact hs _ _ k hk
  · exact hd x y k hk

/-! ### Rows -/

/-- Row `y` of the surface: its `4·w` bytes `R, G, B, A, R, …` (a copy). The PNG encoder and
the presentation code read rows through this or `chanAt`. -/
def row (s : Surface) (y : Nat) : ByteArray := s.bytes.extract (off s.w 0 y) (off s.w 0 (y + 1))

/-- A row has `4·w` bytes, and byte `4·x + k` of row `y` is raw byte `k` of pixel `(x, y)`. -/
theorem row_spec (s : Surface) {y : Nat} (hy : y < s.h) :
    (s.row y).size = 4 * s.w ∧
      ∀ x k, x < s.w → k < 4 → Buf.rd (s.row y) (4 * x + k) = s.chanAt x y k := by
  have hsz := s.size_eq
  have hle := off_add_le (w := s.w) (h := s.h) (x := 0) (y := y) (n := s.w) (by omega) hy
  have e1 : off s.w 0 (y + 1) = off s.w 0 y + 4 * s.w := by
    unfold off; rw [Nat.add_mul, Nat.one_mul]; omega
  have hs : (s.row y).size = 4 * s.w := by
    unfold row; rw [ByteArray.size_extract]; omega
  refine ⟨hs, fun x k hx hk => ?_⟩
  have hin : s.InB x y := ⟨by omega, by omega, by omega, by omega⟩
  rw [chanAt_of_inB hin]
  unfold Buf.rd
  have h1 : 4 * x + k < (s.row y).size := by omega
  have h2 : off s.w (x : Int).toNat (y : Int).toNat + k < s.bytes.size := by
    simp only [Int.toNat_natCast]; unfold off at *; omega
  simp only [h1, h2, dite_true]
  unfold row
  rw [ByteArray.getElem_extract]
  congr 1
  simp only [Int.toNat_natCast]; unfold off; omega

end Surface

end LeanGtk

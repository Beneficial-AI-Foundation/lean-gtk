import LeanGtk.Audio.Pcm

/-!
# Fixed-width samples for the fast sound kernels (Plan.md §3.6, §8.4, P-1)

The parts the kernels of `Audio/Fast/` are made of. A value is carried as an `Int64`, which
compiled code keeps in a register, where the references use an `Int`.

**How ranges are handled.** `Int64.ofInt` is a ring homomorphism (it takes sums and products to
wrapped sums and products), so the kernels are proved to carry `Int64.ofInt v` for the exact
value `v` of the reference with no bound at all. A range is needed only where a value is
compared, divided or stored: there the lemmas ask for `Fits v` (`v` is a signed 64-bit number)
or for a tighter bound, and each kernel proves it from its guard.

* `read f b k` is `SampleFormat.decodeAt f b k` (`read_eq`).
* `push f b y` is `SampleFormat.push f b v`: saturate, then store (`push_eq`).
* `scale v` is `⌊v / 65536⌋` (`scale_eq`), `half v` is `⌊v / 2⌋` (`half_eq`), and `quot v d` is
  `⌊v / d⌋` for a weighted sum of samples whose weights add up to at most `d` (`quot_eq`).
* `build n k b step` runs `step` over the indices `k, …, k + n − 1` in a tail call. It is
  specialised at each use, so no closure is called for a sample.

`ofFn_bytes` and `ofFn_bytes_frames` say what the reference `Pcm.ofFn` pushes, in the form of
such a loop. Every kernel is proved against one of them.
-/

namespace LeanGtk.Audio.Fast

/-! ## Values -/

/-- A value is a signed 64-bit number. -/
def Fits (v : Int) : Prop := -9223372036854775808 ≤ v ∧ v < 9223372036854775808

/-- A value that fits is carried exactly. -/
theorem toInt_ofInt {v : Int} (h : Fits v) : (Int64.ofInt v).toInt = v :=
  Int64.toInt_ofInt_of_le h.1 h.2

/-- A value that fits and is not negative has itself as its bits. -/
theorem toNat_ofInt {v : Int} (h0 : 0 ≤ v) (h : Fits v) :
    (Int64.ofInt v).toUInt64.toNat = v.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := h.2
  rw [Int64.ofInt_eq_ofNat, Int64.toUInt64_ofNat', UInt64.toNat_ofNat']
  omega

/-- The signed reading of an unsigned word is its number, reduced to 64 bits. -/
theorem toInt64_eq (u : UInt64) : u.toInt64 = Int64.ofInt (u.toNat : Int) := by
  rw [Int64.ofInt_eq_ofNat, ← UInt64.toInt64_ofNat', UInt64.ofNat_toNat]

/-- `⌊v / 65536⌋`, as an arithmetic shift. -/
@[inline] def scale (v : Int64) : Int64 := v >>> (16 : Int64)

/-- `⌊v / 2⌋`, as an arithmetic shift. -/
@[inline] def half (v : Int64) : Int64 := v >>> (1 : Int64)

/-- `scale` is the floor division by 65536. -/
theorem scale_eq {v : Int} (h : Fits v) : scale (Int64.ofInt v) = Int64.ofInt (v / 65536) := by
  apply Int64.toInt.inj
  have h' : Fits (v / 65536) := by unfold Fits at *; omega
  rw [toInt_ofInt h']
  show (BitVec.sshiftRight' (Int64.ofInt v).toBitVec ((16 : Int64).toBitVec.smod 64)).toInt = _
  rw [BitVec.toInt_sshiftRight', show ((16 : Int64).toBitVec.smod 64).toNat = 16 by decide]
  show (Int64.ofInt v).toInt >>> 16 = _
  rw [toInt_ofInt h, Int.shiftRight_eq_div_pow]
  rfl

/-- `half` is the floor division by 2. -/
theorem half_eq {v : Int} (h : Fits v) : half (Int64.ofInt v) = Int64.ofInt (v / 2) := by
  apply Int64.toInt.inj
  have h' : Fits (v / 2) := by unfold Fits at *; omega
  rw [toInt_ofInt h']
  show (BitVec.sshiftRight' (Int64.ofInt v).toBitVec ((1 : Int64).toBitVec.smod 64)).toInt = _
  rw [BitVec.toInt_sshiftRight', show ((1 : Int64).toBitVec.smod 64).toNat = 1 by decide]
  show (Int64.ofInt v).toInt >>> 1 = _
  rw [toInt_ofInt h, Int.shiftRight_eq_div_pow]
  rfl

/-- `⌊v / d⌋` for `−32768·d ≤ v` (`quot_eq`): moved up to be non-negative, divided unsigned,
and moved back. -/
@[inline] def quot (v d : Int64) : Int64 :=
  ((v + d * 32768).toUInt64 / d.toUInt64).toInt64 - 32768

/-- `quot` is the floor division, for a divisor up to `2^31` and a dividend between `−32768`
and `32768` times the divisor. -/
theorem quot_eq {v : Int} {d : Nat} (h0 : 0 < d) (hd : d ≤ 2147483648)
    (hl : -(32768 * (d : Int)) ≤ v) (hu : v ≤ 32768 * (d : Int)) :
    quot (Int64.ofInt v) (Int64.ofInt d) = Int64.ofInt (v / (d : Int)) := by
  have e : Int64.ofInt v + Int64.ofInt d * 32768 = Int64.ofInt (v + d * 32768) := by
    rw [Int64.ofInt_add, Int64.ofInt_mul]; rfl
  have hd0 : (d : Int) ≠ 0 := by omega
  have hn : 0 ≤ v + (d : Int) * 32768 := by omega
  have q : (((Int64.ofInt (v + d * 32768)).toUInt64 /
      (Int64.ofInt (d : Int)).toUInt64).toNat : Int) = v / (d : Int) + 32768 := by
    rw [UInt64.toNat_div, toNat_ofInt hn (by unfold Fits; omega),
      toNat_ofInt (by omega) (by unfold Fits; omega), Int.natCast_ediv, Int.toNat_of_nonneg hn,
      Int.toNat_of_nonneg (by omega), Int.add_mul_ediv_left _ _ hd0]
  unfold quot
  rw [e, toInt64_eq, q, Int64.ofInt_add]
  show Int64.ofInt _ + Int64.ofInt 32768 - Int64.ofInt 32768 = _
  rw [← Int64.ofInt_add, ← Int64.ofInt_sub]
  congr 1; omega

/-- Saturate to `[−32768, 32767]`. -/
@[inline] def clamp (v : Int64) : Int64 :=
  if v < -32768 then -32768 else if 32767 < v then 32767 else v

/-- `clamp` is `Sample.clamp`. -/
theorem clamp_eq {v : Int} (h : Fits v) :
    clamp (Int64.ofInt v) = Int64.ofInt (Sample.clamp v) := by
  have e1 : (-32768 : Int64).toInt = -32768 := by decide
  have e2 : (32767 : Int64).toInt = 32767 := by decide
  unfold clamp Sample.clamp
  simp only [Int64.lt_iff_toInt_lt, toInt_ofInt h, e1, e2]
  by_cases h1 : v < -32768
  · have e : max (-32768) (min 32767 v) = -32768 := by omega
    rw [e]; simp only [h1, ↓reduceIte]; rfl
  · by_cases h2 : 32767 < v
    · have e : max (-32768) (min 32767 v) = 32767 := by omega
      rw [e]; simp only [h1, h2, ↓reduceIte]; rfl
    · have e : max (-32768) (min 32767 v) = v := by omega
      rw [e]; simp only [h1, h2, ↓reduceIte]

/-! ## Reading -/

/-- The sample of an unsigned 8-bit byte. -/
@[inline] def decode8 (b : UInt8) : Int64 := (b.toUInt64 * 256).toInt64 - 32768

/-- The sample of two bytes, low byte first. -/
@[inline] def decode16 (lo hi : UInt8) : Int64 :=
  let u := lo.toUInt64 + hi.toUInt64 * 256
  if u < 32768 then u.toInt64 else u.toInt64 - 65536

/-- `decode8` is `Sample.decodeU8`. -/
theorem decode8_eq (b : UInt8) : decode8 b = Int64.ofInt (Sample.decodeU8 b) := by
  have hb := b.toNat_lt
  have e : (b.toUInt64 * 256).toNat = b.toNat * 256 := by
    rw [UInt64.toNat_mul, UInt8.toNat_toUInt64, show (256 : UInt64).toNat = 256 from rfl]; omega
  unfold decode8 Sample.decodeU8
  rw [toInt64_eq, e]
  show _ - Int64.ofInt 32768 = _
  rw [← Int64.ofInt_sub]
  congr 1; omega

/-- `decode16` is `Sample.decodeS16`. -/
theorem decode16_eq (lo hi : UInt8) : decode16 lo hi = Int64.ofInt (Sample.decodeS16 lo hi) := by
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  have e : (lo.toUInt64 + hi.toUInt64 * 256).toNat = lo.toNat + hi.toNat * 256 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
      show (256 : UInt64).toNat = 256 from rfl]
    omega
  unfold decode16 Sample.decodeS16
  simp only [UInt64.lt_iff_toNat_lt, toInt64_eq, e, show (32768 : UInt64).toNat = 32768 from rfl]
  split
  · rfl
  · show _ - Int64.ofInt 65536 = _
    rw [← Int64.ofInt_sub]

/-- Sample `k` of a byte buffer, or 0 past the last whole sample. -/
@[inline] def read (f : SampleFormat) (b : ByteArray) (k : Nat) : Int64 :=
  match f with
  | .u8 => if h : k < b.size then decode8 b[k] else 0
  | .s16le =>
    let i := k + k
    if h : i + 1 < b.size then decode16 (b[i]'(Nat.lt_of_succ_lt h)) (b[i + 1]'h) else 0

/-- `read` is `SampleFormat.decodeAt`. -/
theorem read_eq (f : SampleFormat) (b : ByteArray) (k : Nat) :
    read f b k = Int64.ofInt (f.decodeAt b k) := by
  cases f
  · simp only [read, SampleFormat.decodeAt]
    split
    · exact decode8_eq _
    · rfl
  · simp only [read, SampleFormat.decodeAt, Nat.two_mul]
    split
    · exact decode16_eq _ _
    · rfl

/-- Whatever `decodeAt` reads is a sample. -/
theorem decodeAt_inRange (f : SampleFormat) (b : ByteArray) (k : Nat) :
    Sample.InRange (f.decodeAt b k) := by
  cases f <;> simp only [SampleFormat.decodeAt] <;> split
  · exact Sample.decodeU8_inRange _
  · exact Sample.inRange_zero
  · exact Sample.decodeS16_inRange _ _
  · exact Sample.inRange_zero

/-! ## Storing -/

/-- Append a value in unsigned 8-bit, saturated. -/
@[inline] def push8 (b : ByteArray) (y : Int64) : ByteArray :=
  b.push ((clamp y + 32768).toUInt64 >>> 8).toUInt8

/-- Append a value in signed 16-bit, saturated, low byte first. -/
@[inline] def push16 (b : ByteArray) (y : Int64) : ByteArray :=
  let u := (clamp y + 65536).toUInt64
  (b.push u.toUInt8).push (u >>> 8).toUInt8

/-- Append a value in the format `f`, saturated. -/
@[inline] def push (f : SampleFormat) (b : ByteArray) (y : Int64) : ByteArray :=
  match f with
  | .u8 => push8 b y
  | .s16le => push16 b y

/-- `push` is `SampleFormat.push`. -/
theorem push_eq (f : SampleFormat) (b : ByteArray) {y : Int} (h : Fits y) :
    push f b (Int64.ofInt y) = f.push b y := by
  have hc := Sample.clamp_inRange y
  unfold Sample.InRange at hc
  cases f
  · simp only [push, push8, SampleFormat.push, Sample.encodeU8, clamp_eq h]
    congr 1
    show ((Int64.ofInt _ + Int64.ofInt 32768).toUInt64 >>> 8).toUInt8 = _
    rw [← Int64.ofInt_add]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, toNat_ofInt (by omega)
      (by unfold Fits; omega), UInt8.toNat_ofNat', show (8 : UInt64).toNat % 64 = 8 from rfl,
      Nat.shiftRight_eq_div_pow]
    omega
  · simp only [push, push16, SampleFormat.push, Sample.encodeS16Lo, Sample.encodeS16Hi,
      clamp_eq h]
    have e : (Int64.ofInt (Sample.clamp y) + 65536).toUInt64.toNat =
        (Sample.clamp y + 65536).toNat := by
      show (Int64.ofInt _ + Int64.ofInt 65536).toUInt64.toNat = _
      rw [← Int64.ofInt_add, toNat_ofInt (by omega) (by unfold Fits; omega)]
    have lo : (Int64.ofInt (Sample.clamp y) + 65536).toUInt64.toUInt8 =
        UInt8.ofNat (Sample.clamp y % 256).toNat := by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, e, UInt8.toNat_ofNat']
      omega
    have hi : ((Int64.ofInt (Sample.clamp y) + 65536).toUInt64 >>> 8).toUInt8 =
        UInt8.ofNat (Sample.clamp y / 256 % 256).toNat := by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, UInt8.toNat_ofNat',
        show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow]
      omega
    rw [lo, hi]

/-- Saturating before storing changes nothing: storing saturates. -/
theorem push_clamp (f : SampleFormat) (b : ByteArray) (y : Int) :
    f.push b (Sample.clamp y) = f.push b y := by
  cases f <;>
    simp [SampleFormat.push, Sample.encodeU8, Sample.encodeS16Lo, Sample.encodeS16Hi]

/-- A sample fits. -/
theorem fits_of_inRange {x : Int} (h : Sample.InRange x) : Fits x := by
  unfold Fits; unfold Sample.InRange at h; omega

/-! ## Loops -/

/-- Run `step` over the indices `k, …, k + n − 1`, in order; a tail call, specialised at each
use. -/
@[specialize] def build (n k : Nat) (b : ByteArray) (step : ByteArray → Nat → ByteArray) :
    ByteArray :=
  match n with
  | 0 => b
  | n + 1 => build n (k + 1) (step b k) step

/-- `build` is a fold over the indices. -/
theorem build_eq (n k : Nat) (b : ByteArray) (step : ByteArray → Nat → ByteArray) :
    build n k b step = (List.range' k n).foldl step b := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih => rw [build, ih, List.range'_succ, List.foldl_cons]

/-- Folds whose steps agree on the elements of the list agree. -/
theorem foldl_congr {α β : Type} {l : List α} {f g : β → α → β} (b : β)
    (h : ∀ b, ∀ a ∈ l, f b a = g b a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons, h b a (by simp)]
    exact ih _ fun b a' ha => h b a' (by simp [ha])

/-- Loops whose steps agree on their indices agree. -/
theorem build_congr {n k : Nat} (b : ByteArray) {f g : ByteArray → Nat → ByteArray}
    (h : ∀ b i, k ≤ i → i < k + n → f b i = g b i) : build n k b f = build n k b g := by
  rw [build_eq, build_eq]
  exact foldl_congr b fun b i hi => by
    have := List.mem_range'_1.mp hi
    exact h b i this.1 this.2

/-- A loop may be cut at any index. -/
theorem build_add (m n k : Nat) (b : ByteArray) (step : ByteArray → Nat → ByteArray) :
    build (m + n) k b step = build n (k + m) (build m k b step) step := by
  induction m generalizing k b with
  | zero => simp [build]
  | succ m ih =>
    rw [Nat.succ_add, build, ih, build]
    congr 1; omega

/-- The bytes of a tabulated buffer: sample after sample. -/
theorem ofFn_bytes (s : Spec) (n cap : Nat) (g : Nat → Nat → Int) :
    (Pcm.ofFn s n g).bytes =
      build (n * s.channels.count) 0 (ByteArray.emptyWithCapacity cap) fun b k =>
        s.format.push b (g (k / s.channels.count) (k % s.channels.count)) := by
  rw [build_eq, ← List.range_eq_range']
  show SampleFormat.encodeSamples _ _ = _
  unfold SampleFormat.encodeSamples
  rw [List.foldl_map]
  rfl

/-- Store one frame: the first value and, for stereo, the second. -/
def pushFrame (s : Spec) (b : ByteArray) (x y : Int) : ByteArray :=
  match s.channels with
  | .mono => s.format.push b x
  | .stereo => s.format.push (s.format.push b x) y

/-- The bytes of a tabulated buffer: frame after frame. -/
theorem ofFn_bytes_frames (s : Spec) (n cap : Nat) (g : Nat → Nat → Int) :
    (Pcm.ofFn s n g).bytes =
      build n 0 (ByteArray.emptyWithCapacity cap) fun b f => pushFrame s b (g f 0) (g f 1) := by
  rw [ofFn_bytes s n cap]
  unfold pushFrame
  cases s.channels
  · simp only [Channels.count, Nat.mul_one, Nat.div_one, Nat.mod_one]
  · simp only [Channels.count]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_mul, build_add, ih, build_add]
      simp only [build, Nat.zero_add]
      have e1 : n * 2 / 2 = n := by omega
      have e2 : n * 2 % 2 = 0 := by omega
      have e3 : (n * 2 + 1) / 2 = n := by omega
      have e4 : (n * 2 + 1) % 2 = 1 := by omega
      rw [e1, e2, e3, e4]

/-- Reading the sample at an index in stream order. -/
theorem sample_div_mod (p : Pcm) (k : Nat) :
    p.sample (k / p.spec.channels.count) (k % p.spec.channels.count) = p.sampleAt k := by
  unfold Pcm.sample
  simp only [Nat.mod_lt _ p.spec.channels.count_pos, ↓reduceIte, Nat.div_add_mod']

/-- The only sample of a mono frame. -/
theorem sample_mono {p : Pcm} (h : p.spec.channels = .mono) (f : Nat) :
    p.sample f 0 = p.spec.format.decodeAt p.bytes f := by
  simp [Pcm.sample, Pcm.sampleAt, h, Channels.count]

/-- The left sample of a stereo frame. -/
theorem sample_left {p : Pcm} (h : p.spec.channels = .stereo) (f : Nat) :
    p.sample f 0 = p.spec.format.decodeAt p.bytes (f + f) := by
  simp [Pcm.sample, Pcm.sampleAt, h, Channels.count, Nat.mul_two]

/-- The right sample of a stereo frame. -/
theorem sample_right {p : Pcm} (h : p.spec.channels = .stereo) (f : Nat) :
    p.sample f 1 = p.spec.format.decodeAt p.bytes (f + f + 1) := by
  simp [Pcm.sample, Pcm.sampleAt, h, Channels.count, Nat.mul_two]

end LeanGtk.Audio.Fast

import LeanGtk.Audio.Resample
import LeanGtk.Audio.Fast.Sample

/-!
# Fast resampling (Plan.md §4.15 M-3, §8.4, P-1)

`Pcm.resampleChunkFast` gives the bytes and the state of `Pcm.resampleChunk` for every ratio,
state and chunk. A module that imports this one gets it in compiled code (`@[csimp]`,
`resampleChunk_eq_resampleChunkFast`), and `Pcm.resample` with it
(`resample_eq_resampleFast`).

* **One pass.** The reference runs channel after channel over lists of `Int`. The kernel reads
  a frame, updates both channels and stores the outputs that became due (`down`, `up`), so no
  list is made and nothing is allocated for a sample.
* **Up.** Within one input frame the weighted sum changes by the same amount from one output to
  the next, so an output costs an addition and a division (`upOut`).
* **Range.** The kernel runs when both parts of the ratio are at most `2^31`, the phase is
  below one output frame, and the held values are what a stream can hold: the partial sum is at
  most `32768 · phase` in size going down, a sample going up. A stream that starts at the start
  always meets this (`ready_stream`). Then every weighted sum is at most `2^46` in size. Any
  other input goes to the reference.
-/

namespace LeanGtk.Audio

open Resample

namespace Fast

/-! ## The loops -/

/-- The value of the first channel of frame `j`: `st` says that frames are stereo. -/
@[inline] def readLeft (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) : Int64 :=
  read f src (if st then j + j else j)

/-- The value of the second channel of frame `j`, or 0 for mono. -/
@[inline] def readRight (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) : Int64 :=
  if st then read f src (j + j + 1) else 0

/-- Divide the weighted sums of one output frame by `d` and store them; mono stores the first
only. -/
@[inline] def emit (st : Bool) (f : SampleFormat) (d : Int64) (out : ByteArray) (a b : Int64) :
    ByteArray :=
  if st then push f (push f out (quot a d)) (quot b d) else push f out (quot a d)

/-- What a loop leaves: the phase, the held values and the output. -/
structure Held where
  /-- The units read of the output frame in progress. -/
  phase : Nat
  /-- The held value of the first channel. -/
  left : Int64
  /-- The held value of the second channel; 0 for mono. -/
  right : Int64
  /-- The bytes stored. -/
  out : ByteArray

/-- Going down: `n` frames from frame `j` on. The held values are weighted sums. `nw` and `dw`
are `num` and `den` as words. -/
def down (st : Bool) (f : SampleFormat) (src : ByteArray) (num den : Nat) (nw dw : Int64) :
    (n j phase : Nat) → (l r : Int64) → ByteArray → Held
  | 0, _, phase, l, r, out => ⟨phase, l, r, out⟩
  | n + 1, j, phase, l, r, out =>
    let x := readLeft st f src j
    let y := readRight st f src j
    let p := phase + num
    if p < den then down st f src num den nw dw n (j + 1) p (l + nw * x) (r + nw * y) out
    else
      let w := Int64.ofNat (den - phase)
      let rest := Int64.ofNat (p - den)
      down st f src num den nw dw n (j + 1) (p - den) (rest * x) (rest * y)
        (emit st f dw out (l + w * x) (r + w * y))

/-- The `k` outputs that fall in one input frame, going up: the weighted sums start at `a` and
`b` and grow by `da` and `db`. -/
def upOut (st : Bool) (f : SampleFormat) (nw da db : Int64) :
    (k : Nat) → (a b : Int64) → ByteArray → ByteArray
  | 0, _, _, out => out
  | k + 1, a, b, out => upOut st f nw da db k (a + da) (b + db) (emit st f nw out a b)

/-- Going up: `n` frames from frame `j` on. The held values are the previous samples. -/
def up (st : Bool) (f : SampleFormat) (src : ByteArray) (num den : Nat) (nw dw : Int64) :
    (n j phase : Nat) → (l r : Int64) → ByteArray → Held
  | 0, _, phase, l, r, out => ⟨phase, l, r, out⟩
  | n + 1, j, phase, l, r, out =>
    let x := readLeft st f src j
    let y := readRight st f src j
    let p := phase + num
    let t := Int64.ofNat (den - phase)
    let dx := x - l
    let dy := y - r
    let out := upOut st f nw (dw * dx) (dw * dy) (p / den) (nw * l + t * dx) (nw * r + t * dy) out
    up st f src num den nw dw n (j + 1) (p % den) x y out

/-! ## What the loops store -/

/-- Store one output frame. -/
def store (st : Bool) (f : SampleFormat) (out : ByteArray) (x y : Int) : ByteArray :=
  if st then f.push (f.push out x) y else f.push out x

/-- Store the output frames of two lists of the same length. -/
def storeAll (st : Bool) (f : SampleFormat) : ByteArray → List Int → List Int → ByteArray
  | out, x :: xs, y :: ys => storeAll st f (store st f out x y) xs ys
  | out, _, _ => out

/-- Storing appended lists stores one after the other. -/
theorem storeAll_append (st : Bool) (f : SampleFormat) (out : ByteArray) {xs ys : List Int}
    (h : xs.length = ys.length) (xs' ys' : List Int) :
    storeAll st f out (xs ++ xs') (ys ++ ys') =
      storeAll st f (storeAll st f out xs ys) xs' ys' := by
  induction xs generalizing ys out with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => exact ih _ (by simpa using h)

/-- Moving the indices of a loop by one. -/
theorem build_shift (n k : Nat) (b : ByteArray) (step : ByteArray → Nat → ByteArray) :
    build n (k + 1) b step = build n k b fun b i => step b (i + 1) := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih => rw [build, ih, build]

/-- Storing two lists is a loop over the output frames. -/
theorem storeAll_eq_build (st : Bool) (f : SampleFormat) (out : ByteArray) {xs ys : List Int}
    (h : xs.length = ys.length) :
    storeAll st f out xs ys =
      build xs.length 0 out fun b i => store st f b (xs.getD i 0) (ys.getD i 0) := by
  induction xs generalizing ys out with
  | nil => simp [storeAll, build]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [storeAll, ih _ (by simpa using h), List.length_cons, build, build_shift]
      simp only [List.getD_cons_zero, List.getD_cons_succ]

/-- The value of the first channel of frame `j`. -/
def leftAt (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) : Int :=
  f.decodeAt src (if st then j + j else j)

/-- The value of the second channel of frame `j`, or 0 for mono. -/
def rightAt (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) : Int :=
  if st then f.decodeAt src (j + j + 1) else 0

/-- `readLeft` carries `leftAt`. -/
theorem readLeft_eq (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) :
    readLeft st f src j = Int64.ofInt (leftAt st f src j) := read_eq _ _ _

/-- `readRight` carries `rightAt`. -/
theorem readRight_eq (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) :
    readRight st f src j = Int64.ofInt (rightAt st f src j) := by
  cases st
  · rfl
  · exact read_eq _ _ _

/-- The first channel is a sample. -/
theorem leftAt_inRange (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) :
    Sample.InRange (leftAt st f src j) := decodeAt_inRange _ _ _

/-- The second channel is a sample. -/
theorem rightAt_inRange (st : Bool) (f : SampleFormat) (src : ByteArray) (j : Nat) :
    Sample.InRange (rightAt st f src j) := by
  cases st
  · exact Sample.inRange_zero
  · exact decodeAt_inRange _ _ _

/-- A value is between `−32768·m` and `32768·m`. -/
def Within (m : Nat) (v : Int) : Prop := 0 ≤ v + 32768 * (m : Int) ∧ v ≤ 32768 * (m : Int)

instance (m : Nat) (v : Int) : Decidable (Within m v) := by unfold Within; infer_instance

/-- A sample times a weight is within the weight. -/
theorem within_mul {x : Int} (h : Sample.InRange x) (w : Nat) : Within w ((w : Int) * x) := by
  unfold Sample.InRange at h
  have h1 := Int.mul_le_mul_of_nonneg_left h.1 (Int.natCast_nonneg w)
  have h2 := Int.mul_le_mul_of_nonneg_left h.2 (Int.natCast_nonneg w)
  unfold Within; omega

/-- Bounds add up. -/
theorem Within.add {m n : Nat} {v w : Int} (h : Within m v) (h' : Within n w) :
    Within (m + n) (v + w) := by
  unfold Within at *; omega

/-- `emit` stores the floors of the two quotients. -/
theorem emit_eq (st : Bool) (f : SampleFormat) {d : Nat} (h0 : 0 < d) (hd : d ≤ 2147483648)
    (out : ByteArray) {a b : Int} (ha : Within d a) (hb : Within d b) :
    emit st f (Int64.ofInt d) out (Int64.ofInt a) (Int64.ofInt b) =
      store st f out (a / (d : Int)) (b / (d : Int)) := by
  have key : ∀ (o : ByteArray) (v : Int), Within d v →
      push f o (quot (Int64.ofInt v) (Int64.ofInt d)) = f.push o (v / (d : Int)) := by
    intro o v hv
    unfold Within at hv
    have hp : (0 : Int) < d := by omega
    have h1 : -32768 ≤ v / (d : Int) := (Int.le_ediv_iff_mul_le hp).mpr (by omega)
    have h2 : v / (d : Int) ≤ 32768 := Int.ediv_le_of_le_mul hp (by omega)
    rw [quot_eq h0 hd (by omega) (by omega), push_eq _ _ (by unfold Fits; omega)]
  unfold emit store
  rw [key _ a ha, key _ b hb]

/-! ## The loops are the reference -/

/-- The held value is in the range of the kernel. -/
def HoldOk (r : Ratio) (phase : Nat) (v : Int) : Prop :=
  if r.num ≤ r.den then Within phase v else Sample.InRange v

instance (r : Ratio) (phase : Nat) (v : Int) : Decidable (HoldOk r phase v) := by
  unfold HoldOk; infer_instance

/-- A held value in the range of the kernel fits. -/
theorem HoldOk.fits {r : Ratio} {phase : Nat} {v : Int} (h : HoldOk r phase v)
    (hp : phase < r.den) (hd : r.den ≤ 2147483648) : Fits v := by
  unfold HoldOk Within Sample.InRange at h
  unfold Fits
  split at h <;> omega

/-- What a loop must leave, given the runs of the reference on the two channels: the same
state, in the range of the kernel, and the same outputs. -/
def Matches (r : Ratio) (st : Bool) (f : SampleFormat) (out : ByteArray) (a b : Chan × List Int)
    (h : Held) : Prop :=
  ∃ (phase : Nat) (l q : Int), a.1 = ⟨phase, some l⟩ ∧ b.1 = ⟨phase, some q⟩ ∧
    a.2.length = b.2.length ∧ (phase < r.den ∧ HoldOk r phase l ∧ HoldOk r phase q) ∧
    h = ⟨phase, Int64.ofInt l, Int64.ofInt q, storeAll st f out a.2 b.2⟩

/-- One more frame in front of a run. -/
theorem Matches.cons {st : Bool} {f : SampleFormat} {out : ByteArray} {r : Ratio}
    {s t : Chan} {x y : Int} {xs ys : List Int} {h : Held}
    (hl : (feed r s x).2.length = (feed r t y).2.length)
    (hm : Matches r st f (storeAll st f out (feed r s x).2 (feed r t y).2)
      (run r (feed r s x).1 xs) (run r (feed r t y).1 ys) h) :
    Matches r st f out (run r s (x :: xs)) (run r t (y :: ys)) h := by
  obtain ⟨ph, l, q, h1, h2, h3, h4, h6⟩ := hm
  refine ⟨ph, l, q, ?_, ?_, ?_, h4, ?_⟩
  · rw [run_cons]; exact h1
  · rw [run_cons]; exact h2
  · simp only [run_cons, List.length_append, hl, h3]
  · rw [h6, run_cons, run_cons, storeAll_append _ _ _ hl]

/-- Going down, the kernel leaves what the reference leaves. -/
theorem down_matches (st : Bool) (f : SampleFormat) (src : ByteArray) (r : Ratio)
    (hd : r.num ≤ r.den) (hb : r.den ≤ 2147483648) (n : Nat) (j phase : Nat) (a b : Int)
    (out : ByteArray) (hp : phase < r.den) (ha : Within phase a) (hb' : Within phase b) :
    Matches r st f out (run r ⟨phase, some a⟩ ((List.range' j n).map (leftAt st f src)))
      (run r ⟨phase, some b⟩ ((List.range' j n).map (rightAt st f src)))
      (down st f src r.num r.den (Int64.ofInt r.num) (Int64.ofInt r.den) n j phase
        (Int64.ofInt a) (Int64.ofInt b) out) := by
  induction n generalizing j phase a b out with
  | zero =>
    exact ⟨phase, a, b, rfl, rfl, rfl, ⟨hp, by simp only [HoldOk, hd, ↓reduceIte]; exact ha,
      by simp only [HoldOk, hd, ↓reduceIte]; exact hb'⟩, rfl⟩
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons]
    have hx := leftAt_inRange st f src j
    have hy := rightAt_inRange st f src j
    simp only [down, readLeft_eq, readRight_eq]
    generalize leftAt st f src j = x at *
    generalize rightAt st f src j = y at *
    by_cases hs : phase + r.num < r.den
    · refine Matches.cons (by simp only [feed, hd, hs, ↓reduceIte]) ?_
      simp only [feed, hd, hs, ↓reduceIte, Option.getD_some, ← Int64.ofInt_mul,
        ← Int64.ofInt_add]
      exact ih _ _ _ _ _ hs (ha.add (within_mul hx _)) (hb'.add (within_mul hy _))
    · refine Matches.cons (by simp only [feed, hd, hs, ↓reduceIte]; rfl) ?_
      have e : phase + (r.den - phase) = r.den := by omega
      have h1 := ha.add (within_mul hx (r.den - phase))
      have h2 := hb'.add (within_mul hy (r.den - phase))
      rw [e] at h1 h2
      simp only [feed, hd, hs, ↓reduceIte, Option.getD_some, ← Int64.ofInt_eq_ofNat,
        ← Int64.ofInt_mul, ← Int64.ofInt_add, emit_eq st f r.den_pos hb out h1 h2]
      exact ih _ _ _ _ _ (by omega) (within_mul hx _) (within_mul hy _)

/-- The interpolated value `t` units into an input frame that lasts `num`. -/
def between (num t : Nat) (a x : Int) : Int :=
  (((num - t : Nat) : Int) * a + (t : Int) * x) / (num : Int)

/-- The outputs of one input frame, going up. -/
theorem upOut_eq (st : Bool) (f : SampleFormat) {num den : Nat} (h0 : 0 < num)
    (hn : num ≤ 2147483648) {a b x y : Int} (ha : Sample.InRange a) (hb : Sample.InRange b)
    (hx : Sample.InRange x) (hy : Sample.InRange y) (k t : Nat) (out : ByteArray)
    (ht : ∀ i, i < k → t + i * den ≤ num) :
    upOut st f (Int64.ofInt num) (Int64.ofInt (den * (x - a))) (Int64.ofInt (den * (y - b))) k
        (Int64.ofInt (num * a + t * (x - a))) (Int64.ofInt (num * b + t * (y - b))) out =
      storeAll st f out ((List.range k).map fun i => between num (t + i * den) a x)
        ((List.range k).map fun i => between num (t + i * den) b y) := by
  induction k generalizing t out with
  | zero => rfl
  | succ k ih =>
    have h1 := ht 0 (by omega)
    rw [Nat.zero_mul, Nat.add_zero] at h1
    have e : num - t + t = num := by omega
    have key : ∀ u v : Int, (num : Int) * u + t * (v - u) =
        ((num - t : Nat) : Int) * u + (t : Int) * v := fun u v => by
      rw [Int.natCast_sub h1, Int.sub_mul, Int.mul_sub]; omega
    have w1 := (within_mul ha (num - t)).add (within_mul hx t)
    have w2 := (within_mul hb (num - t)).add (within_mul hy t)
    rw [e] at w1 w2
    have next : ∀ u v : Int, (num : Int) * u + t * (v - u) + den * (v - u) =
        num * u + ((t + den : Nat) : Int) * (v - u) := fun u v => by
      rw [Int.natCast_add, Int.add_mul]; omega
    have shift : ∀ i, t + (i + 1) * den = t + den + i * den := fun i => by
      rw [Nat.succ_mul]; omega
    rw [List.range_succ_eq_map, upOut, ← Int64.ofInt_add, ← Int64.ofInt_add, next, next, key a x,
      key b y, emit_eq st f h0 hn out w1 w2,
      ih (t + den) _ fun i hi => by rw [← shift]; exact ht (i + 1) (by omega)]
    simp only [List.map_cons, List.map_map, storeAll, Function.comp_def, Nat.zero_mul,
      Nat.add_zero, Nat.succ_eq_add_one, shift, between]

/-- Going up, the kernel leaves what the reference leaves. -/
theorem up_matches (st : Bool) (f : SampleFormat) (src : ByteArray) (r : Ratio)
    (hu : ¬ r.num ≤ r.den) (hn : r.num ≤ 2147483648) (n : Nat) (j phase : Nat) (a b : Int)
    (out : ByteArray) (hp : phase < r.den) (ha : Sample.InRange a) (hb : Sample.InRange b) :
    Matches r st f out (run r ⟨phase, some a⟩ ((List.range' j n).map (leftAt st f src)))
      (run r ⟨phase, some b⟩ ((List.range' j n).map (rightAt st f src)))
      (up st f src r.num r.den (Int64.ofInt r.num) (Int64.ofInt r.den) n j phase
        (Int64.ofInt a) (Int64.ofInt b) out) := by
  induction n generalizing j phase a b out with
  | zero =>
    exact ⟨phase, a, b, rfl, rfl, rfl, ⟨hp, by simp only [HoldOk, hu, ↓reduceIte]; exact ha,
      by simp only [HoldOk, hu, ↓reduceIte]; exact hb⟩, rfl⟩
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons]
    have hx := leftAt_inRange st f src j
    have hy := rightAt_inRange st f src j
    simp only [up, readLeft_eq, readRight_eq]
    generalize leftAt st f src j = x at *
    generalize rightAt st f src j = y at *
    have et : ∀ i, (i + 1) * r.den - phase = r.den - phase + i * r.den := fun i => by
      rw [Nat.succ_mul]; omega
    have ht : ∀ i, i < (phase + r.num) / r.den → r.den - phase + i * r.den ≤ r.num :=
      fun i hi => by
        have := (Nat.le_div_iff_mul_le r.den_pos).mp (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this; omega
    refine Matches.cons (by simp only [feed, hu, ↓reduceIte, List.length_map]) ?_
    have ho := upOut_eq st f r.num_pos hn ha hb hx hy _ _ out ht
    simp only [← Int64.ofInt_eq_ofNat, ← Int64.ofInt_sub, ← Int64.ofInt_mul, ← Int64.ofInt_add,
      ho]
    simp only [feed, hu, ↓reduceIte, Option.getD_some, et]
    exact ih _ _ _ _ _ (Nat.mod_lt _ r.den_pos) hx hy

/-! ## A chunk -/

/-- What stands for a held value before the first frame: no sum going down, the first sample
itself going up. -/
def seed (r : Ratio) (first : Int) (hold : Option Int) : Int :=
  hold.getD (if r.num ≤ r.den then 0 else first)

/-- Before a first frame, a missing held value is the seed. -/
theorem run_seed (r : Ratio) (phase : Nat) (hold : Option Int) (x : Int) (xs : List Int) :
    run r ⟨phase, hold⟩ (x :: xs) = run r ⟨phase, some (seed r x hold)⟩ (x :: xs) := by
  have h : feed r ⟨phase, hold⟩ x = feed r ⟨phase, some (seed r x hold)⟩ x := by
    unfold feed seed
    by_cases hd : r.num ≤ r.den <;> simp only [hd, ↓reduceIte, Option.getD_some]
  rw [run_cons, run_cons, h]

/-- Frames are stereo. -/
@[inline] def isStereo (p : Pcm) : Bool :=
  match p.spec.channels with
  | .mono => false
  | .stereo => true

/-- The held value of the first channel at the start of a chunk. -/
def startLeft (r : Ratio) (s : State) (p : Pcm) : Int :=
  seed r (leftAt (isStereo p) p.spec.format p.bytes 0) s.left

/-- The held value of the second channel at the start of a chunk; 0 for mono. -/
def startRight (r : Ratio) (s : State) (p : Pcm) : Int :=
  if isStereo p then seed r (rightAt true p.spec.format p.bytes 0) s.right else 0

/-- The kernel applies: the ratio, the phase and the held values are in range. -/
def Ready (r : Ratio) (s : State) (p : Pcm) : Prop :=
  r.num ≤ 2147483648 ∧ r.den ≤ 2147483648 ∧ s.phase < r.den ∧
    HoldOk r s.phase (startLeft r s p) ∧ HoldOk r s.phase (startRight r s p)

instance (r : Ratio) (s : State) (p : Pcm) : Decidable (Ready r s p) := by
  unfold Ready; infer_instance

/-- Run the loop of the ratio over a chunk. -/
def chunk (r : Ratio) (s : State) (p : Pcm) : Held :=
  let st := isStereo p
  let l := Int64.ofInt (startLeft r s p)
  let q := Int64.ofInt (startRight r s p)
  let nw := Int64.ofInt r.num
  let dw := Int64.ofInt r.den
  let out := ByteArray.emptyWithCapacity (r.outputs s.phase p.frames * p.spec.frameBytes)
  if r.num ≤ r.den then
    down st p.spec.format p.bytes r.num r.den nw dw p.frames 0 s.phase l q out
  else up st p.spec.format p.bytes r.num r.den nw dw p.frames 0 s.phase l q out

/-- A channel is the list of the values the loops read. -/
theorem channel_zero (p : Pcm) :
    p.channel 0 = (List.range' 0 p.frames).map (leftAt (isStereo p) p.spec.format p.bytes) := by
  unfold Pcm.channel
  simp only [p.spec.channels.count_pos, ↓reduceIte, List.range_eq_range']
  apply List.map_congr_left
  intro j _
  unfold leftAt isStereo
  cases hc : p.spec.channels
  · exact sample_mono hc j
  · exact sample_left hc j

/-- The second channel of a stereo chunk is the list of the values the loops read. -/
theorem channel_one {p : Pcm} (hc : p.spec.channels = .stereo) :
    p.channel 1 = (List.range' 0 p.frames).map (rightAt true p.spec.format p.bytes) := by
  unfold Pcm.channel
  simp only [hc, Channels.count, Nat.lt_add_one, ↓reduceIte, List.range_eq_range']
  apply List.map_congr_left
  intro j _
  exact sample_right hc j

/-- The loop matches the reference on the lists of values, from the seeds. -/
theorem chunk_matches {r : Ratio} {s : State} {p : Pcm} (h : Ready r s p) :
    ∃ cap, Matches r (isStereo p) p.spec.format (ByteArray.emptyWithCapacity cap)
      (run r ⟨s.phase, some (startLeft r s p)⟩
        ((List.range' 0 p.frames).map (leftAt (isStereo p) p.spec.format p.bytes)))
      (run r ⟨s.phase, some (startRight r s p)⟩
        ((List.range' 0 p.frames).map (rightAt (isStereo p) p.spec.format p.bytes)))
      (chunk r s p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨r.outputs s.phase p.frames * p.spec.frameBytes, ?_⟩
  unfold HoldOk at h4 h5
  unfold chunk
  by_cases hd : r.num ≤ r.den
  · simp only [hd, ↓reduceIte] at h4 h5 ⊢
    exact down_matches _ _ _ r hd h2 _ _ _ _ _ _ h3 h4 h5
  · simp only [hd, ↓reduceIte] at h4 h5 ⊢
    exact up_matches _ _ _ r hd h1 _ _ _ _ _ _ h3 h4 h5

/-- The state the kernel leaves. -/
def heldState (s : State) (p : Pcm) (h : Held) : State :=
  ⟨h.phase, some h.left.toInt, if isStereo p then some h.right.toInt else s.right⟩

/-- On a chunk with at least one frame, the kernel leaves the state and the bytes of the
reference. -/
theorem chunk_eq {r : Ratio} (rate : Nat) {s : State} {p : Pcm} (hf : p.frames ≠ 0)
    (h : Ready r s p) :
    heldState s p (chunk r s p) = (p.resampleChunk r rate s).1 ∧
      (chunk r s p).out = (p.resampleChunk r rate s).2.bytes := by
  obtain ⟨cap, ph, l, q, e1, e2, e3, ⟨hp, k1, k2⟩, e4⟩ := chunk_matches h
  have f1 := k1.fits hp h.2.1
  have f2 := k2.fits hp h.2.1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
  have r0 : run r (s.chan 0) (p.channel 0) = run r ⟨s.phase, some (startLeft r s p)⟩
      ((List.range' 0 p.frames).map (leftAt (isStereo p) p.spec.format p.bytes)) := by
    rw [channel_zero, hn, List.range'_succ, List.map_cons]
    exact run_seed _ _ _ _ _
  rw [← r0] at e1 e3 e4
  unfold Pcm.resampleChunk heldState
  simp only [ofFn_bytes_frames _ _ cap, e4, e1, toInt_ofInt f1, toInt_ofInt f2,
    storeAll_eq_build _ _ _ e3, List.size_toArray]
  unfold pushFrame store
  cases hc : p.spec.channels
  · have hs : isStereo p = false := by simp [isStereo, hc]
    have hr : p.channel 1 = [] := by simp [Pcm.channel, hc, Channels.count]
    rw [hs, hr]
    refine ⟨by simp [State.chan], ?_⟩
    simp
  · have hs : isStereo p = true := by simp [isStereo, hc]
    have r1 : run r (s.chan 1) (p.channel 1) = run r ⟨s.phase, some (startRight r s p)⟩
        ((List.range' 0 p.frames).map (rightAt (isStereo p) p.spec.format p.bytes)) := by
      unfold startRight
      rw [channel_one hc, hs, hn, List.range'_succ, List.map_cons]
      exact run_seed _ _ _ _ _
    rw [← r1] at e2 ⊢
    rw [hs, e2]
    refine ⟨by simp, ?_⟩
    simp

/-! ## A stream stays in the range of the kernel -/

/-- The state is one the kernel accepts, for mono or stereo: the phase is below one output
frame and the held values that are there are in range. -/
def StateOk (r : Ratio) (st : Bool) (s : State) : Prop :=
  s.phase < r.den ∧ (∀ v, s.left = some v → HoldOk r s.phase v) ∧
    (st = true → ∀ v, s.right = some v → HoldOk r s.phase v)

/-- The state before the first frame is accepted. -/
theorem stateOk_start (r : Ratio) (st : Bool) : StateOk r st {} :=
  ⟨r.den_pos, fun v h => (by cases h), fun _ v h => (by cases h)⟩

/-- The seed of an accepted held value is in range. -/
theorem holdOk_seed {r : Ratio} {phase : Nat} {x : Int} (hx : Sample.InRange x)
    {hold : Option Int} (h : ∀ v, hold = some v → HoldOk r phase v) :
    HoldOk r phase (seed r x hold) := by
  cases hold with
  | some v => exact h v rfl
  | none =>
    unfold seed HoldOk
    by_cases hd : r.num ≤ r.den
    · simp only [hd, ↓reduceIte, Option.getD_none, Within]; omega
    · simp only [hd, ↓reduceIte, Option.getD_none]; exact hx

/-- The kernel runs on every chunk that meets an accepted state. -/
theorem StateOk.ready {r : Ratio} {s : State} {p : Pcm} (h : StateOk r (isStereo p) s)
    (hn : r.num ≤ 2147483648) (hd : r.den ≤ 2147483648) : Ready r s p := by
  refine ⟨hn, hd, h.1, holdOk_seed (leftAt_inRange _ _ _ _) h.2.1, ?_⟩
  unfold startRight
  split
  · next hs => exact holdOk_seed (rightAt_inRange _ _ _ _) (h.2.2 hs)
  · unfold HoldOk Within Sample.InRange
    split <;> omega

/-- A chunk leaves an accepted state behind. -/
theorem StateOk.next {r : Ratio} (rate : Nat) {s : State} {p : Pcm}
    (h : StateOk r (isStereo p) s) (hn : r.num ≤ 2147483648) (hd : r.den ≤ 2147483648) :
    StateOk r (isStereo p) (p.resampleChunk r rate s).1 := by
  by_cases hf : p.frames = 0
  · have e : (p.resampleChunk r rate s).1 = s := by
      have hc : ∀ c, p.channel c = [] := fun c => by unfold Pcm.channel; simp [hf]
      unfold Pcm.resampleChunk
      simp only [hc, run_nil]
      rfl
    rw [e]; exact h
  · have hr := h.ready hn hd
    obtain ⟨_, ph, l, q, _, _, _, ⟨hp, k1, k2⟩, e4⟩ := chunk_matches hr
    rw [← (chunk_eq rate hf hr).1, e4]
    unfold heldState
    refine ⟨hp, fun v hv => ?_, fun hs v hv => ?_⟩
    · have := Option.some.inj hv
      rw [toInt_ofInt (k1.fits hp hd)] at this
      exact this ▸ k1
    · simp only [hs, ↓reduceIte] at hv
      have := Option.some.inj hv
      rw [toInt_ofInt (k2.fits hp hd)] at this
      exact this ▸ k2

/-- From the start of a stream, the kernel runs on every chunk: no state that chunks of one
format leave behind sends it to the reference. -/
theorem ready_stream (r : Ratio) (rate : Nat) (hn : r.num ≤ 2147483648)
    (hd : r.den ≤ 2147483648) (s : Spec) (ps : List Pcm) (hs : ∀ p ∈ ps, p.spec = s) (p : Pcm)
    (hp : p.spec = s) :
    Ready r (ps.foldl (fun state q => (q.resampleChunk r rate state).1) {}) p := by
  have key : ∀ (state : State), StateOk r (isStereo p) state →
      StateOk r (isStereo p)
        (ps.foldl (fun state q => (q.resampleChunk r rate state).1) state) := by
    induction ps with
    | nil => exact fun _ h => h
    | cons q ps ih =>
      intro state h
      have e : isStereo q = isStereo p := by
        unfold isStereo; rw [hs q (by simp), hp]
      refine ih (fun w hw => hs w (by simp [hw])) _ ?_
      rw [← e] at h ⊢
      exact h.next rate hn hd
  exact (key {} (stateOk_start _ _)).ready hn hd

end Fast

namespace Pcm

open Fast

/-- `Pcm.resampleChunk`, fast: one pass over the frames in 64-bit arithmetic. An empty chunk
changes nothing; a ratio or a state out of the range of the kernel (`Fast.Ready`) goes to the
reference. -/
def resampleChunkFast (r : Ratio) (rate : Nat) (s : State) (p : Pcm) : State × Pcm :=
  if hf : p.frames = 0 then (s, empty { p.spec with rate })
  else if h : Ready r s p then
    let c := chunk r s p
    (heldState s p c, ⟨{ p.spec with rate }, c.out, by
      rw [(chunk_eq rate hf h).2]; exact (p.resampleChunk r rate s).2.whole⟩)
  else p.resampleChunk r rate s

/-- P-1: the fast resampler is the reference, in the bytes and in the state, for every ratio,
state and chunk; compiled code runs the fast one. -/
@[csimp] theorem resampleChunk_eq_resampleChunkFast : @resampleChunk = @resampleChunkFast := by
  funext r rate s p
  unfold resampleChunkFast
  split
  · next hf =>
    have h : ∀ c, p.channel c = [] := fun c => by unfold channel; simp [hf]
    unfold resampleChunk
    simp only [h, run_nil]
    refine Prod.ext rfl (ext_samples rfl ?_)
    simp [samples_ofFn]
  · next hf =>
    split
    · next h =>
      have e := chunk_eq rate hf h
      exact Prod.ext e.1.symm (Pcm.ext rfl e.2.symm)
    · rfl

/-- `Pcm.resample` through the fast kernel. -/
def resampleFast (lim : Limits) (kind : LimitKind) (rate : Nat) (p : Pcm) : Result Pcm := do
  let s ← Spec.check lim { p.spec with rate }
  let r ← Ratio.ofRates rate p.spec.rate
  lim.check kind (s.bytesOfFrames (p.resampledFrames rate))
  .ok (p.resampleChunkFast r rate {}).2

/-- P-1: the fast whole-buffer resampler is the reference. -/
@[csimp] theorem resample_eq_resampleFast : @resample = @resampleFast := by
  funext lim kind rate p
  unfold resample resampleFast
  rw [resampleChunk_eq_resampleChunkFast]

end Pcm

end LeanGtk.Audio

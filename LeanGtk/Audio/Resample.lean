import LeanGtk.Audio.Pcm
import LeanGtk.Audio.Time

/-!
# Streaming resampler for a rational ratio (Plan.md §4.15 M-3, §5.10)

Changes the rate of a stream by an exact ratio `num/den` = output rate / input rate, in
integers only. This file is the simple reference; fast in-place kernels come later beside it.

**Time in units.** One input frame lasts `num` units and one output frame lasts `den` units.
Input frame `i` covers the units `[i·num, (i+1)·num)`, output frame `k` the units
`[k·den, (k+1)·den)`. An output frame is due as soon as its last unit has been read, so `n`
input frames give `⌊(phase + n·num) / den⌋` output frames, where `phase < den` counts the
units already read of the output frame in progress (`Ratio.outputs`, `Ratio.phaseAfter`).

**Down, `num ≤ den`: box average.** An output is the average of the units it covers; an input
frame on the boundary of two outputs is split between them. The weights of one output add up
to `den`. The state holds the weighted sum of the output in progress.

**Up, `num > den`: linear interpolation.** Input frame `i` is the value at the end of its
units, time `(i+1)·num`, and output `k` is read at the end of its own, time `(k+1)·den`: `t`
units into an input frame it is `((num − t)·previous + t·current) / num`. The weights add up
to `num`. Before the first frame the signal is taken to be the first frame itself, so a
constant input gives a constant output from the first frame on. The state holds the previous
input sample.

**Rounding.** One rule, applied once per output: the exact quotient is rounded towards −∞, as
in `mixDown`. The result stays between the smallest and the largest input that was read.

* `Resample.run r s xs` feeds the samples of one channel to the state `s` and returns the new
  state and the outputs. It is a fold. `run_append`: cutting a stream into chunks changes
  neither the outputs nor the final state.
* `Resample.weight r k i` is the weight of input `i` in output `k` in closed form, and
  `Resample.reference` the output list as weighted averages; `run_start` proves that the
  streaming code computes it.
* `Pcm.resampleChunk` runs a chunk of frames, one shared phase and one held value per
  channel, and `Pcm.resample` a whole buffer. Units after the last whole output frame give no
  output.

**Bounding the output.** A large ratio makes a large output. `Pcm.resample` computes the exact
size first and refuses one above the limit the caller names, before any work. The streaming
functions have no limit of their own: their caller asks `Ratio.outputs` for the exact count,
or `Ratio.inputsFor` for the number of input frames that gives the outputs it wants.
-/

namespace LeanGtk.Audio

/-! ## Ratios -/

/-- An exact resampling ratio, output rate over input rate; both parts are positive. It need
not be in lowest terms (`Ratio.ofRates` reduces it). -/
structure Ratio where
  /-- The output rate's part: the units one input frame lasts. -/
  num : Nat
  /-- The input rate's part: the units one output frame lasts. -/
  den : Nat
  /-- The output part is positive. -/
  num_pos : 0 < num
  /-- The input part is positive. -/
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace Ratio

/-- The checked constructor: `num/den` when both are positive, otherwise
`Error.invalidArgument`. -/
def check (num den : Nat) : Result Ratio :=
  if h : 0 < num ∧ 0 < den then .ok ⟨num, den, h.1, h.2⟩
  else .error (.invalidArgument s!"resampling ratio {num}/{den}: both parts must be positive")

/-- `check` succeeds exactly when both parts are positive, and keeps them. -/
theorem check_eq_ok_iff (num den : Nat) (r : Ratio) :
    check num den = .ok r ↔ 0 < num ∧ 0 < den ∧ r.num = num ∧ r.den = den := by
  unfold check
  by_cases h : 0 < num ∧ 0 < den
  · simp only [h, and_self, ↓reduceDIte, Except.ok.injEq, true_and]
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    intro h'; exact h ⟨h'.1, h'.2.1⟩

/-- The ratio that takes a stream from `inRate` to `outRate` frames per second, in lowest
terms. A rate of zero is `Error.invalidArgument`. -/
def ofRates (outRate inRate : Nat) : Result Ratio :=
  check (outRate / Nat.gcd outRate inRate) (inRate / Nat.gcd outRate inRate)

/-- Two positive rates always give a ratio. It is in lowest terms and equals
`outRate / inRate`. -/
theorem ofRates_of_pos {outRate inRate : Nat} (ho : 0 < outRate) (hi : 0 < inRate) :
    ∃ r, ofRates outRate inRate = .ok r ∧ Nat.gcd r.num r.den = 1 ∧
      outRate = Nat.gcd outRate inRate * r.num ∧ inRate = Nat.gcd outRate inRate * r.den := by
  have hg : 0 < Nat.gcd outRate inRate := Nat.gcd_pos_of_pos_left _ ho
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left outRate inRate)
  have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right outRate inRate)
  have p1 : 0 < outRate / Nat.gcd outRate inRate :=
    Nat.div_pos (Nat.le_of_dvd ho (Nat.gcd_dvd_left _ _)) hg
  have p2 : 0 < inRate / Nat.gcd outRate inRate :=
    Nat.div_pos (Nat.le_of_dvd hi (Nat.gcd_dvd_right _ _)) hg
  exact ⟨⟨_, _, p1, p2⟩, (check_eq_ok_iff _ _ _).mpr ⟨p1, p2, rfl, rfl⟩,
    by rw [Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _), Nat.div_self hg],
    h1.symm, h2.symm⟩

/-- A rate of zero gives no ratio. -/
theorem ofRates_of_zero {outRate inRate : Nat} (h : outRate = 0 ∨ inRate = 0) :
    ∃ what, ofRates outRate inRate = .error (.invalidArgument what) := by
  unfold ofRates check
  have h' : ¬ (0 < outRate / Nat.gcd outRate inRate ∧ 0 < inRate / Nat.gcd outRate inRate) := by
    rcases h with rfl | rfl <;> simp
  simp only [h', ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- The output frames that `n` input frames give when `phase` units are already read. -/
def outputs (r : Ratio) (phase n : Nat) : Nat := (phase + n * r.num) / r.den

/-- The units read of the output frame in progress after `n` more input frames. -/
def phaseAfter (r : Ratio) (phase n : Nat) : Nat := (phase + n * r.num) % r.den

/-- The fewest input frames that give at least `m` more output frames from `phase`
(`inputsFor_le_iff`): `⌈(m·den − phase) / num⌉`. -/
def inputsFor (r : Ratio) (phase m : Nat) : Nat := (m * r.den - phase + (r.num - 1)) / r.num

/-- The phase stays below one output frame. -/
theorem phaseAfter_lt (r : Ratio) (phase n : Nat) : r.phaseAfter phase n < r.den :=
  Nat.mod_lt _ r.den_pos

/-- The outputs of `a + b` frames are those of `a` frames and then of `b` frames. -/
theorem outputs_add (r : Ratio) (phase a b : Nat) :
    r.outputs phase (a + b) = r.outputs phase a + r.outputs (r.phaseAfter phase a) b := by
  unfold outputs phaseAfter
  rw [Nat.add_mul]
  exact carry_div_add _ _ _ _

/-- The phase after `a + b` frames is the phase after `a` frames and then `b` frames. -/
theorem phaseAfter_add (r : Ratio) (phase a b : Nat) :
    r.phaseAfter phase (a + b) = r.phaseAfter (r.phaseAfter phase a) b := by
  unfold phaseAfter
  rw [Nat.add_mul]
  exact carry_mod_add _ _ _ _

/-- No input, no output. -/
theorem outputs_zero (r : Ratio) {phase : Nat} (h : phase < r.den) : r.outputs phase 0 = 0 := by
  unfold outputs
  rw [Nat.zero_mul, Nat.add_zero]
  exact Nat.div_eq_of_lt h

/-- No input leaves the phase as it is. -/
theorem phaseAfter_zero (r : Ratio) {phase : Nat} (h : phase < r.den) :
    r.phaseAfter phase 0 = phase := by
  unfold phaseAfter
  rw [Nat.zero_mul, Nat.add_zero]
  exact Nat.mod_eq_of_lt h

/-- `n` input frames give at least `m` output frames exactly when `n` is at least
`inputsFor`. -/
theorem inputsFor_le_iff (r : Ratio) (phase m n : Nat) :
    r.inputsFor phase m ≤ n ↔ m ≤ r.outputs phase n := by
  unfold inputsFor outputs
  have h1 := r.num_pos
  rw [Nat.le_div_iff_mul_le r.den_pos, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h1,
    Nat.succ_mul]
  omega

end Ratio

namespace Resample

/-! ## One channel -/

/-- The state of one channel between chunks. -/
structure Chan where
  /-- The units already read of the output frame in progress; less than `Ratio.den`. -/
  phase : Nat := 0
  /-- Nothing before the first frame. Then, going down, the weighted sum of the output in
  progress; going up, the previous input sample. -/
  hold : Option Int := none
  deriving DecidableEq, Repr

/-- The state before the first frame. -/
def start : Chan := {}

/-- Feed one input sample: the new state and the outputs that became due. Going down there is
at most one; going up there is at least one. -/
def feed (r : Ratio) (s : Chan) (x : Int) : Chan × List Int :=
  if r.num ≤ r.den then
    let sum := s.hold.getD 0
    if s.phase + r.num < r.den then
      (⟨s.phase + r.num, some (sum + (r.num : Int) * x)⟩, [])
    else
      let rest := s.phase + r.num - r.den
      (⟨rest, some ((rest : Int) * x)⟩,
        [(sum + ((r.den - s.phase : Nat) : Int) * x) / (r.den : Int)])
  else
    let prev := s.hold.getD x
    (⟨(s.phase + r.num) % r.den, some x⟩,
      (List.range ((s.phase + r.num) / r.den)).map fun j =>
        let t := (j + 1) * r.den - s.phase
        (((r.num - t : Nat) : Int) * prev + (t : Int) * x) / (r.num : Int))

/-- One turn of the loop of `run`: feed a sample and append what became due. -/
def runStep (r : Ratio) (a : Chan × Array Int) (x : Int) : Chan × Array Int :=
  let o := feed r a.1 x
  (o.1, a.2 ++ o.2)

/-- Feed the samples of one channel in order: the final state and all outputs. A
tail-recursive fold, linear in input plus output. -/
def run (r : Ratio) (s : Chan) (xs : List Int) : Chan × List Int :=
  let a := xs.foldl (runStep r) (s, #[])
  (a.1, a.2.toList)

/-- The loop appends to the outputs it has. -/
theorem foldl_runStep (r : Ratio) (xs : List Int) (s : Chan) (acc : Array Int) :
    (xs.foldl (runStep r) (s, acc)).1 = (run r s xs).1 ∧
      (xs.foldl (runStep r) (s, acc)).2.toList = acc.toList ++ (run r s xs).2 := by
  unfold run
  induction xs generalizing s acc with
  | nil => simp
  | cons x xs ih =>
    have h1 := ih (feed r s x).1 (acc ++ (feed r s x).2)
    have h2 := ih (feed r s x).1 ((#[] : Array Int) ++ (feed r s x).2)
    simp only [List.foldl_cons, runStep]
    refine ⟨h1.1.trans h2.1.symm, ?_⟩
    rw [h1.2, h2.2]
    simp

/-- No input: nothing happens. -/
@[simp] theorem run_nil (r : Ratio) (s : Chan) : run r s [] = (s, []) := rfl

/-- The first sample, then the others. -/
theorem run_cons (r : Ratio) (s : Chan) (x : Int) (xs : List Int) :
    run r s (x :: xs) =
      ((run r (feed r s x).1 xs).1, (feed r s x).2 ++ (run r (feed r s x).1 xs).2) := by
  have h := foldl_runStep r xs (feed r s x).1 ((#[] : Array Int) ++ (feed r s x).2)
  refine Prod.ext h.1 (h.2.trans ?_)
  simp

/-- M-3: a stream fed in two chunks gives the outputs and the final state of the whole. -/
theorem run_append (r : Ratio) (s : Chan) (xs ys : List Int) :
    run r s (xs ++ ys) =
      ((run r (run r s xs).1 ys).1, (run r s xs).2 ++ (run r (run r s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [run_cons, ih]

/-! ### Counts -/

/-- One frame gives the outputs and the phase the ratio says. -/
theorem feed_count (r : Ratio) {s : Chan} (h : s.phase < r.den) (x : Int) :
    (feed r s x).1.phase = r.phaseAfter s.phase 1 ∧
      (feed r s x).2.length = r.outputs s.phase 1 := by
  unfold feed Ratio.phaseAfter Ratio.outputs
  rw [Nat.one_mul]
  by_cases hd : r.num ≤ r.den
  · by_cases hs : s.phase + r.num < r.den
    · simp [hd, hs, Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs]
    · have e : s.phase + r.num = (s.phase + r.num - r.den) + r.den := by omega
      have hr : s.phase + r.num - r.den < r.den := by omega
      simp only [hd, hs, ↓reduceIte, List.length_singleton]
      constructor
      · rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [e, Nat.add_div_right _ r.den_pos, Nat.div_eq_of_lt hr]
  · simp [hd]

/-- M-3, the count: `n` input samples give `⌊(phase + n·num) / den⌋` outputs, and the rest of
the division is the new phase. -/
theorem run_count (r : Ratio) {s : Chan} (h : s.phase < r.den) (xs : List Int) :
    (run r s xs).1.phase = r.phaseAfter s.phase xs.length ∧
      (run r s xs).2.length = r.outputs s.phase xs.length := by
  induction xs generalizing s with
  | nil => simp [r.phaseAfter_zero h, r.outputs_zero h]
  | cons x xs ih =>
    have hf := feed_count r h x
    have hi := ih (s := (feed r s x).1) (by rw [hf.1]; exact r.phaseAfter_lt _ _)
    rw [run_cons, List.length_cons, Nat.add_comm xs.length 1, r.phaseAfter_add, r.outputs_add]
    simp only [List.length_append, hi.1, hi.2, hf.1, hf.2, and_self]

/-- The phase stays below one output frame. -/
theorem run_phase_lt (r : Ratio) {s : Chan} (h : s.phase < r.den) (xs : List Int) :
    (run r s xs).1.phase < r.den := by
  rw [(run_count r h xs).1]; exact r.phaseAfter_lt _ _

/-- The start is a valid phase for every ratio. -/
theorem start_phase_lt (r : Ratio) : start.phase < r.den := r.den_pos

/-! ## The closed form -/

/-- The sum of `f i` over `i < n`. -/
def sumTo (n : Nat) (f : Nat → Int) : Int := Nat.fold n (fun i _ s => s + f i) 0

/-- The empty sum. -/
@[simp] theorem sumTo_zero (f : Nat → Int) : sumTo 0 f = 0 := rfl

/-- The last term of a sum. -/
theorem sumTo_succ (n : Nat) (f : Nat → Int) : sumTo (n + 1) f = sumTo n f + f n := by
  simp [sumTo]

/-- A sum depends on its terms only. -/
theorem sumTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih fun i hi => h i (by omega), h n (by omega)]

/-- A sum of zeros. -/
theorem sumTo_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) : sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih fun i hi => h i (by omega), h n (by omega)]; rfl

/-- The common denominator of the weights of one output: `den` going down, `num` going up. -/
def total (r : Ratio) : Nat := if r.num ≤ r.den then r.den else r.num

/-- The denominator is positive. -/
theorem total_pos (r : Ratio) : 0 < total r := by
  have := r.num_pos
  have := r.den_pos
  unfold total; split <;> omega

/-- The weight of input `i` in output `k`, over the denominator `total r` (subtraction stops
at zero). Going down: the units that input `i`, `[i·num, (i+1)·num)`, and output `k`,
`[k·den, (k+1)·den)`, have in common. Going up: `num` less the distance between the output's
time `(k+1)·den` and the input's time `(i+1)·num`; an output no later than the first input
frame is that frame. -/
def weight (r : Ratio) (k i : Nat) : Nat :=
  if r.num ≤ r.den then
    min ((k + 1) * r.den) ((i + 1) * r.num) - max (k * r.den) (i * r.num)
  else if i = 0 ∧ (k + 1) * r.den ≤ r.num then r.num
  else r.num - (((k + 1) * r.den - (i + 1) * r.num) + ((i + 1) * r.num - (k + 1) * r.den))

/-- Output `k` of the first `n` values of `g`: the weighted average, rounded towards −∞. -/
def average (r : Ratio) (g : Nat → Int) (n k : Nat) : Int :=
  sumTo n (fun i => (weight r k i : Int) * g i) / (total r : Int)

/-- The outputs of a whole stream from the start, each as the weighted average of the input.
A specification: quadratic, not for payloads. -/
def reference (r : Ratio) (xs : List Int) : List Int :=
  (List.range (r.outputs 0 xs.length)).map (average r (fun i => xs.getD i 0) xs.length)

/-! ### Weights of the next input

Below, `K·den + φ = n·num` with `φ < den`: after `n` inputs, `K` outputs are done and `φ`
units of output `K` are read. -/

/-- An input has no part in an output that was complete before it. -/
theorem weight_done (r : Ratio) {k n : Nat} (h : (k + 1) * r.den ≤ n * r.num) :
    weight r k n = 0 := by
  have h1 := r.num_pos
  have h2 := r.den_pos
  have e1 : (n + 1) * r.num = n * r.num + r.num := Nat.succ_mul _ _
  have e2 : (k + 1) * r.den = k * r.den + r.den := Nat.succ_mul _ _
  have hn : n ≠ 0 := by rintro rfl; omega
  unfold weight
  split
  · omega
  · simp only [hn, false_and, ↓reduceIte]; omega

/-- Going down, an input that ends before an output starts has no part in it. -/
theorem weight_before (r : Ratio) (hd : r.num ≤ r.den) {k i : Nat}
    (h : (i + 1) * r.num ≤ k * r.den) : weight r k i = 0 := by
  unfold weight; simp only [hd, ↓reduceIte]; omega

/-- Going down, an input that ends inside the output in progress gives all its units. -/
theorem weight_inside (r : Ratio) (hd : r.num ≤ r.den) {k n : Nat} (h1 : k * r.den ≤ n * r.num)
    (h2 : n * r.num + r.num ≤ (k + 1) * r.den) : weight r k n = r.num := by
  have e1 : (n + 1) * r.num = n * r.num + r.num := Nat.succ_mul _ _
  unfold weight; simp only [hd, ↓reduceIte]; omega

/-- Going up, the weight of the input frame that an output falls in: how far into it the
output is, or everything for the first frame. -/
theorem weight_current (r : Ratio) (hu : ¬ r.num ≤ r.den) {k n : Nat}
    (h1 : n * r.num < (k + 1) * r.den) (h2 : (k + 1) * r.den ≤ n * r.num + r.num) :
    weight r k n = if n = 0 then r.num else (k + 1) * r.den - n * r.num := by
  have e1 : (n + 1) * r.num = n * r.num + r.num := Nat.succ_mul _ _
  unfold weight
  by_cases hn : n = 0
  · subst hn
    have : (k + 1) * r.den ≤ r.num := by omega
    simp [hu, this]
  · simp only [hu, hn, false_and, ↓reduceIte]; omega

/-- Going up, the weight of the frame before the one an output falls in. -/
theorem weight_previous (r : Ratio) (hu : ¬ r.num ≤ r.den) {k m : Nat}
    (h1 : (m + 1) * r.num < (k + 1) * r.den)
    (h2 : (k + 1) * r.den ≤ (m + 1) * r.num + r.num) :
    weight r k m = r.num - ((k + 1) * r.den - (m + 1) * r.num) := by
  have e1 : (m + 1) * r.num = m * r.num + r.num := Nat.succ_mul _ _
  have hc : ¬ (m = 0 ∧ (k + 1) * r.den ≤ r.num) := by rintro ⟨rfl, h⟩; omega
  unfold weight; simp only [hu, hc, ↓reduceIte]; omega

/-- Going up, frames before those two have no part in the output. -/
theorem weight_older (r : Ratio) (hu : ¬ r.num ≤ r.den) {k m i : Nat} (hi : i < m)
    (h1 : (m + 1) * r.num < (k + 1) * r.den) : weight r k i = 0 := by
  have e1 : (m + 1) * r.num = m * r.num + r.num := Nat.succ_mul _ _
  have e2 : (i + 1) * r.num ≤ m * r.num := Nat.mul_le_mul_right _ hi
  have hc : ¬ (i = 0 ∧ (k + 1) * r.den ≤ r.num) := by rintro ⟨_, h⟩; omega
  unfold weight; simp only [hu, hc, ↓reduceIte]; omega

/-- Going up, the weighted sum of an output that falls in frame `n` interpolates between the
previous frame (the first frame itself at the start) and frame `n`. -/
theorem sumTo_up (r : Ratio) (hu : ¬ r.num ≤ r.den) (g : Nat → Int) {k n : Nat}
    (h1 : n * r.num < (k + 1) * r.den) (h2 : (k + 1) * r.den ≤ n * r.num + r.num) :
    sumTo (n + 1) (fun i => (weight r k i : Int) * g i) =
      ((r.num - ((k + 1) * r.den - n * r.num) : Nat) : Int) * g (n - 1) +
        (((k + 1) * r.den - n * r.num : Nat) : Int) * g n := by
  rw [sumTo_succ, weight_current r hu h1 h2]
  cases n with
  | zero =>
    simp only [↓reduceIte, sumTo_zero, Nat.zero_sub, Nat.zero_mul, Nat.sub_zero]
    have e : ((r.num - (k + 1) * r.den : Nat) : Int) + (((k + 1) * r.den : Nat) : Int) =
        (r.num : Int) := by omega
    rw [← Int.add_mul, e, Int.zero_add]
  | succ m =>
    rw [sumTo_succ, sumTo_eq_zero, weight_previous r hu h1 h2]
    · simp
    · intro i hi
      rw [weight_older r hu hi h1]; simp

/-! ### The streaming code computes the closed form -/

/-- What the state holds after the first `n` values of `g`. -/
def holdAt (r : Ratio) (g : Nat → Int) (n : Nat) : Option Int :=
  if n = 0 then none
  else if r.num ≤ r.den then
    some (sumTo n fun i => (weight r (r.outputs 0 n) i : Int) * g i)
  else some (g (n - 1))

/-- Going down, the state holds the weighted sum of the output in progress. -/
theorem holdAt_down (r : Ratio) (hd : r.num ≤ r.den) (g : Nat → Int) (n : Nat) :
    holdAt r g (n + 1) = some (sumTo (n + 1) fun i =>
      (weight r (r.outputs 0 (n + 1)) i : Int) * g i) := by
  simp [holdAt, hd]

/-- Going up, the state holds the last input. -/
theorem holdAt_up (r : Ratio) (hu : ¬ r.num ≤ r.den) (g : Nat → Int) (n : Nat) :
    holdAt r g (n + 1) = some (g n) := by
  simp [holdAt, hu]

/-- An output that is complete does not change with more input. -/
theorem average_succ (r : Ratio) (g : Nat → Int) {n k : Nat} (h : k < r.outputs 0 n) :
    average r g (n + 1) k = average r g n k := by
  have h' : (k + 1) * r.den ≤ n * r.num := by
    have := (Nat.le_div_iff_mul_le r.den_pos).mp (show k + 1 ≤ (0 + n * r.num) / r.den from h)
    omega
  unfold average
  rw [sumTo_succ, weight_done r h']
  simp

/-- An output that is complete after `n` frames is the same after any `m ≥ n` frames. -/
theorem average_of_le (r : Ratio) (g : Nat → Int) {n m k : Nat} (h : k < r.outputs 0 n)
    (hm : n ≤ m) : average r g m k = average r g n k := by
  induction m with
  | zero => rw [Nat.le_zero.mp hm]
  | succ m ih =>
    by_cases e : n = m + 1
    · rw [e]
    · have hnm : n ≤ m := by omega
      have hk : k < r.outputs 0 m := Nat.lt_of_lt_of_le h
        (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hnm) _))
      rw [average_succ r g hk, ih hnm]

/-- Going up, output `k` interpolates in the input frame `i` it falls in. -/
theorem average_up (r : Ratio) (hu : ¬ r.num ≤ r.den) (g : Nat → Int) {n k i : Nat}
    (hi : i < n) (h1 : i * r.num < (k + 1) * r.den) (h2 : (k + 1) * r.den ≤ (i + 1) * r.num) :
    average r g n k =
      (((r.num - ((k + 1) * r.den - i * r.num) : Nat) : Int) * g (i - 1) +
        (((k + 1) * r.den - i * r.num : Nat) : Int) * g i) / (r.num : Int) := by
  have hk : k < r.outputs 0 (i + 1) := (Nat.le_div_iff_mul_le r.den_pos).mpr
    (show (k + 1) * r.den ≤ 0 + (i + 1) * r.num by omega)
  rw [average_of_le r g hk hi]
  unfold average total
  rw [sumTo_up r hu g h1 (by rw [← Nat.succ_mul]; exact h2)]
  simp only [hu, ↓reduceIte]

/-- The first `n` values of `g`, fed from the start, leave the state and give the outputs of
the closed form. -/
theorem run_range (r : Ratio) (g : Nat → Int) (n : Nat) :
    run r start ((List.range n).map g) =
      (⟨r.phaseAfter 0 n, holdAt r g n⟩, (List.range (r.outputs 0 n)).map (average r g n)) := by
  induction n with
  | zero =>
    simp [r.outputs_zero r.den_pos, r.phaseAfter_zero r.den_pos, holdAt, start]
  | succ n ih =>
    have hq := r.den_pos
    have hp := r.num_pos
    have hφ := r.phaseAfter_lt 0 n
    have hK : r.outputs 0 n * r.den + r.phaseAfter 0 n = n * r.num := by
      have := Nat.div_add_mod' (0 + n * r.num) r.den
      unfold Ratio.outputs Ratio.phaseAfter; omega
    have ho := r.outputs_add 0 n 1
    have hph := r.phaseAfter_add 0 n 1
    have old : (List.range (r.outputs 0 n)).map (average r g (n + 1)) =
        (List.range (r.outputs 0 n)).map (average r g n) :=
      List.map_congr_left fun k hk => average_succ r g (List.mem_range.mp hk)
    have hc := feed_count r (s := ⟨r.phaseAfter 0 n, holdAt r g n⟩) hφ (g n)
    rw [List.range_succ, List.map_append, run_append, ih]
    simp only [List.map_cons, List.map_nil, run_cons, run_nil, List.append_nil]
    generalize hKd : r.outputs 0 n = K at *
    generalize hφd : r.phaseAfter 0 n = φ at *
    have eK : (K + 1) * r.den = K * r.den + r.den := Nat.succ_mul _ _
    have eK2 : (K + 1 + 1) * r.den = (K + 1) * r.den + r.den := Nat.succ_mul _ _
    by_cases hd : r.num ≤ r.den
    · have hsum : (holdAt r g n).getD 0 =
          sumTo n fun i => (weight r K i : Int) * g i := by
        unfold holdAt
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn, hd, hKd]
      by_cases hs : φ + r.num < r.den
      · have o1 : r.outputs φ 1 = 0 := by
          unfold Ratio.outputs; rw [Nat.one_mul]; exact Nat.div_eq_of_lt hs
        have p1 : r.phaseAfter φ 1 = φ + r.num := by
          unfold Ratio.phaseAfter; rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hs
        have w : weight r K n = r.num := weight_inside r hd (by omega) (by omega)
        have ho : r.outputs 0 (n + 1) = K := by rw [ho, o1]; rfl
        rw [holdAt_down r hd, ho, hph, p1, old]
        simp only [feed, hd, hs, ↓reduceIte, hsum, sumTo_succ, w, List.append_nil]
      · have hc2 := hc.2
        have hc1 := hc.1
        simp only [feed, hd, hs, ↓reduceIte, List.length_singleton] at hc1 hc2
        have w1 : weight r K n = r.den - φ := by
          have e1 : (n + 1) * r.num = n * r.num + r.num := Nat.succ_mul _ _
          unfold weight; simp only [hd, ↓reduceIte]; omega
        have w2 : weight r (K + 1) n = φ + r.num - r.den := by
          have e1 : (n + 1) * r.num = n * r.num + r.num := Nat.succ_mul _ _
          unfold weight; simp only [hd, ↓reduceIte]; omega
        have z : sumTo n (fun i => (weight r (K + 1) i : Int) * g i) = 0 :=
          sumTo_eq_zero fun i hi => by
            have : (i + 1) * r.num ≤ n * r.num := Nat.mul_le_mul_right _ hi
            rw [weight_before r hd (by omega)]; simp
        rw [← hc2] at ho
        rw [holdAt_down r hd, ho, hph, ← hc1, List.range_succ, List.map_append, old]
        simp only [feed, hd, hs, ↓reduceIte, hsum, sumTo_succ, w1, w2, z, average, total,
          List.map_cons, List.map_nil, Int.zero_add]
    · rw [holdAt_up r hd, ho, hph, List.range_add, List.map_append, old, ← hc.1, ← hc.2]
      have hprev : (holdAt r g n).getD (g n) = g (n - 1) := by
        unfold holdAt
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn, hd]
      simp only [feed, hd, ↓reduceIte, hprev, List.length_map, List.length_range, List.map_map]
      congr 2
      apply List.map_congr_left
      intro j hj
      have hj' : (j + 1) * r.den ≤ φ + r.num :=
        (Nat.le_div_iff_mul_le hq).mp (List.mem_range.mp hj)
      have ej : (K + j + 1) * r.den = K * r.den + (j + 1) * r.den := by
        rw [Nat.add_assoc, Nat.add_mul]
      have ej1 : (j + 1) * r.den = j * r.den + r.den := Nat.succ_mul _ _
      have et : (K + j + 1) * r.den - n * r.num = (j + 1) * r.den - φ := by omega
      simp only [Function.comp_apply, average, total, hd, ↓reduceIte]
      rw [sumTo_up r hd g (by omega) (by omega), et]

/-- M-3: from the start, the streaming code gives exactly the weighted averages of the closed
form. -/
theorem run_start (r : Ratio) (xs : List Int) : (run r start xs).2 = reference r xs := by
  have h := run_range r (fun i => xs.getD i 0) xs.length
  rw [map_range_getD] at h
  rw [h]; rfl

/-! ### The weights sum to one -/

/-- The weights of the output in progress and of every output already complete, going down. -/
theorem sum_weights_down (r : Ratio) (hd : r.num ≤ r.den) (n : Nat) :
    (∀ k, k < r.outputs 0 n → sumTo n (fun i => (weight r k i : Int)) = r.den) ∧
      sumTo n (fun i => (weight r (r.outputs 0 n) i : Int)) = r.phaseAfter 0 n := by
  induction n with
  | zero => simp [r.outputs_zero r.den_pos, r.phaseAfter_zero r.den_pos]
  | succ n ih =>
    have hφ := r.phaseAfter_lt 0 n
    have hK : r.outputs 0 n * r.den + r.phaseAfter 0 n = n * r.num := by
      have := Nat.div_add_mod' (0 + n * r.num) r.den
      unfold Ratio.outputs Ratio.phaseAfter; omega
    have hK' : r.outputs 0 (n + 1) * r.den + r.phaseAfter 0 (n + 1) = (n + 1) * r.num := by
      have := Nat.div_add_mod' (0 + (n + 1) * r.num) r.den
      unfold Ratio.outputs Ratio.phaseAfter; omega
    have hφ' := r.phaseAfter_lt 0 (n + 1)
    have hc := feed_count r (s := ⟨r.phaseAfter 0 n, none⟩) hφ 0
    have ho := r.outputs_add 0 n 1
    have e1 : (n + 1) * r.num = n * r.num + r.num := Nat.succ_mul _ _
    have done : ∀ k, k < r.outputs 0 n →
        sumTo (n + 1) (fun i => (weight r k i : Int)) = r.den := by
      intro k hk
      have : (k + 1) * r.den ≤ r.outputs 0 n * r.den :=
        Nat.mul_le_mul_right _ (show k + 1 ≤ _ from hk)
      rw [sumTo_succ, ih.1 k hk, weight_done r (by omega)]; simp
    have hlen := hc.2
    generalize r.phaseAfter 0 (n + 1) = φ' at *
    generalize r.outputs 0 (n + 1) = K' at *
    generalize r.outputs 0 n = K at *
    generalize r.phaseAfter 0 n = φ at *
    have eK : (K + 1) * r.den = K * r.den + r.den := Nat.succ_mul _ _
    by_cases hs : φ + r.num < r.den
    · simp only [feed, hd, hs, ↓reduceIte, List.length_nil] at hlen
      have e : K' = K := by omega
      subst e
      refine ⟨done, ?_⟩
      rw [sumTo_succ, ih.2, weight_inside r hd (by omega) (by omega)]
      omega
    · simp only [feed, hd, hs, ↓reduceIte, List.length_singleton] at hlen
      have e : K' = K + 1 := by omega
      subst e
      have w1 : weight r K n = r.den - φ := by
        unfold weight; simp only [hd, ↓reduceIte]; omega
      have w2 : weight r (K + 1) n = φ' := by
        have : (K + 1 + 1) * r.den = (K + 1) * r.den + r.den := Nat.succ_mul _ _
        unfold weight; simp only [hd, ↓reduceIte]; omega
      constructor
      · intro k hk
        by_cases hk' : k < K
        · exact done k hk'
        · have : k = K := by omega
          subst this
          rw [sumTo_succ, ih.2, w1]; omega
      · rw [sumTo_succ, w2, sumTo_eq_zero]
        · simp
        · intro i hi
          have : (i + 1) * r.num ≤ n * r.num := Nat.mul_le_mul_right _ hi
          rw [weight_before r hd (by omega)]; rfl

/-- The weights of every complete output, going up. -/
theorem sum_weights_up (r : Ratio) (hu : ¬ r.num ≤ r.den) (n k : Nat)
    (hk : k < r.outputs 0 n) : sumTo n (fun i => (weight r k i : Int)) = r.num := by
  induction n with
  | zero => rw [r.outputs_zero r.den_pos] at hk; omega
  | succ n ih =>
    have e1 : (n + 1) * r.num = n * r.num + r.num := Nat.succ_mul _ _
    have hk' : (k + 1) * r.den ≤ (n + 1) * r.num := by
      have := (Nat.le_div_iff_mul_le r.den_pos).mp
        (show k + 1 ≤ (0 + (n + 1) * r.num) / r.den from hk)
      omega
    by_cases h : (k + 1) * r.den ≤ n * r.num
    · rw [sumTo_succ, weight_done r h, ih]
      · simp
      · exact (Nat.le_div_iff_mul_le r.den_pos).mpr
          (show (k + 1) * r.den ≤ 0 + n * r.num by omega)
    · have := sumTo_up r hu (fun _ => 1) (k := k) (n := n) (by omega) (by omega)
      simp only [Int.mul_one] at this
      rw [this]; omega

/-- M-3: the weights of an output sum to exactly the denominator, that is, to one. -/
theorem sum_weights (r : Ratio) {n k : Nat} (hk : k < r.outputs 0 n) :
    sumTo n (fun i => (weight r k i : Int)) = total r := by
  unfold total
  split
  · next h => exact (sum_weights_down r h n).1 k hk
  · next h => exact sum_weights_up r h n k hk

/-! ### Bounds -/

/-- A weighted sum lies between the bounds of the values that have a weight, times the sum of
the weights. -/
theorem sumTo_bounds {n : Nat} {w : Nat → Nat} {g : Nat → Int} {lo hi : Int}
    (h : ∀ i, i < n → 0 < w i → lo ≤ g i ∧ g i ≤ hi) :
    lo * sumTo n (fun i => (w i : Int)) ≤ sumTo n (fun i => (w i : Int) * g i) ∧
      sumTo n (fun i => (w i : Int) * g i) ≤ hi * sumTo n (fun i => (w i : Int)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi' := ih fun i hi => h i (by omega)
    simp only [sumTo_succ, Int.mul_add]
    have hn : lo * (w n : Int) ≤ (w n : Int) * g n ∧ (w n : Int) * g n ≤ hi * (w n : Int) := by
      by_cases hw : 0 < w n
      · have hb := h n (by omega) hw
        have hz : (0 : Int) ≤ (w n : Int) := by omega
        rw [Int.mul_comm (w n : Int)]
        exact ⟨Int.mul_le_mul_of_nonneg_right hb.1 hz, Int.mul_le_mul_of_nonneg_right hb.2 hz⟩
      · have : w n = 0 := by omega
        simp [this]
    omega

/-- M-3: an output lies between any bounds of the inputs it reads (those with a positive
weight), after rounding. -/
theorem average_bounds (r : Ratio) {g : Nat → Int} {n k : Nat} (hk : k < r.outputs 0 n)
    {lo hi : Int} (h : ∀ i, i < n → 0 < weight r k i → lo ≤ g i ∧ g i ≤ hi) :
    lo ≤ average r g n k ∧ average r g n k ≤ hi := by
  have hb := sumTo_bounds h
  rw [sum_weights r hk] at hb
  have ht : (0 : Int) < (total r : Int) := by have := total_pos r; omega
  unfold average
  refine ⟨(Int.le_ediv_iff_mul_le ht).mpr hb.1, ?_⟩
  have := Int.ediv_le_ediv ht hb.2
  rwa [Int.mul_ediv_cancel _ (Int.ne_of_gt ht)] at this

/-- Every output lies between any bounds of the whole input. -/
theorem run_bounds (r : Ratio) {xs : List Int} {lo hi : Int}
    (h : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : ∀ y ∈ (run r start xs).2, lo ≤ y ∧ y ≤ hi := by
  intro y hy
  rw [run_start] at hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  refine average_bounds r (List.mem_range.mp hk) fun i hi' _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  exact h _ (List.getElem_mem hi')

/-- M-3: a constant input gives the same constant, from the first output on. -/
theorem run_const (r : Ratio) (n : Nat) (c : Int) :
    (run r start (List.replicate n c)).2 = List.replicate (r.outputs 0 n) c := by
  rw [List.eq_replicate_iff]
  constructor
  · have := (run_count r (start_phase_lt r) (List.replicate n c)).2
    rwa [List.length_replicate] at this
  · intro y hy
    have := run_bounds r (lo := c) (hi := c) (fun x hx => by
      rw [List.eq_of_mem_replicate hx]; omega) y hy
    omega

/-- M-3: ratio 1 is the identity. -/
theorem run_one (r : Ratio) (h1 : r.num = r.den) (xs : List Int) :
    (run r start xs).2 = xs := by
  have hq := r.den_pos
  suffices ∀ s : Chan, s.phase = 0 → s.hold.getD 0 = 0 → (run r s xs).2 = xs from
    this start rfl rfl
  induction xs with
  | nil => intro s _ _; rfl
  | cons x xs ih =>
    intro s hp hh
    have hne : (r.den : Int) ≠ 0 := by omega
    have hf : feed r s x = (⟨0, some 0⟩, [x]) := by
      simp [feed, h1, hp, hh, Int.mul_ediv_cancel_left _ hne]
    rw [run_cons, hf]
    simp only [List.singleton_append, List.cons.injEq, true_and]
    exact ih _ rfl rfl

/-! ## Frames -/

/-- The state of a mono or stereo stream between chunks: one phase for all channels, one held
value per channel. -/
structure State where
  /-- The units already read of the output frame in progress; less than `Ratio.den`. -/
  phase : Nat := 0
  /-- What `Chan.hold` is for channel 0 (mono, or left). -/
  left : Option Int := none
  /-- What `Chan.hold` is for channel 1 (right); unused by mono. -/
  right : Option Int := none
  deriving DecidableEq, Repr, Inhabited

/-- The state of channel `c` alone. -/
def State.chan (s : State) (c : Nat) : Chan := ⟨s.phase, if c = 0 then s.left else s.right⟩

/-- Before the first frame every channel is at the start. -/
@[simp] theorem State.chan_default (c : Nat) : ({} : State).chan c = start := by
  simp [State.chan, start]

end Resample

namespace Pcm

open Resample

/-- The samples of channel `c`, one per frame; none for a channel that is not there. -/
def channel (p : Pcm) (c : Nat) : List Int :=
  if c < p.spec.channels.count then (List.range p.frames).map (p.sample · c) else []

/-- A channel has one sample per frame. -/
theorem length_channel (p : Pcm) {c : Nat} (hc : c < p.spec.channels.count) :
    (p.channel c).length = p.frames := by simp [channel, hc]

/-- The channels of two appended buffers are the channels appended. -/
theorem channel_append (p q : Pcm) (h : q.spec = p.spec) (c : Nat) :
    (p.append q h).channel c = p.channel c ++ q.channel c := by
  unfold channel
  rw [spec_append, h]
  by_cases hc : c < p.spec.channels.count
  · simp only [hc, ↓reduceIte, frames_append, List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro f hf
      simp [sample_append, List.mem_range.mp hf]
    · apply List.map_congr_left
      intro f _
      have hf : ¬ p.frames + f < p.frames := by omega
      simp [sample_append, hf]
  · simp [hc]

/-- Resample one chunk of a stream: run every channel from its state and store the outputs at
`rate` with the layout and the format of the chunk (for `u8` an output loses its low byte).
`rate` only labels the result; the ratio decides the work. The caller bounds the output with
`Ratio.outputs`. Linear in input plus output frames. -/
def resampleChunk (r : Ratio) (rate : Nat) (s : State) (p : Pcm) : State × Pcm :=
  let a := run r (s.chan 0) (p.channel 0)
  let b := run r (s.chan 1) (p.channel 1)
  let xs := a.2.toArray
  let ys := b.2.toArray
  (⟨a.1.phase, a.1.hold, b.1.hold⟩,
    ofFn { p.spec with rate } xs.size fun f c => if c = 0 then xs.getD f 0 else ys.getD f 0)

/-- A chunk keeps the layout and the format and gets the new rate. -/
@[simp] theorem spec_resampleChunk (r : Ratio) (rate : Nat) (s : State) (p : Pcm) :
    (p.resampleChunk r rate s).2.spec = { p.spec with rate } := rfl

/-- The frames of a chunk and the phase after it are those of the ratio. -/
theorem frames_resampleChunk (r : Ratio) (rate : Nat) {s : State} (h : s.phase < r.den)
    (p : Pcm) :
    (p.resampleChunk r rate s).2.frames = r.outputs s.phase p.frames ∧
      (p.resampleChunk r rate s).1.phase = r.phaseAfter s.phase p.frames := by
  have hc := run_count r (s := s.chan 0) h (p.channel 0)
  rw [p.length_channel p.spec.channels.count_pos] at hc
  unfold resampleChunk
  simp only [frames_ofFn, List.size_toArray]
  exact ⟨hc.2, hc.1⟩

/-- Every channel ends in the state its own run ends in. -/
theorem chan_resampleChunk (r : Ratio) (rate : Nat) {s : State} (h : s.phase < r.den)
    (p : Pcm) {c : Nat} (hc : c < p.spec.channels.count) :
    (p.resampleChunk r rate s).1.chan c = (run r (s.chan c) (p.channel c)).1 := by
  have h2 := p.spec.channels.count_le_two
  have h0 := (run_count r (s := s.chan 0) h (p.channel 0)).1
  rw [p.length_channel p.spec.channels.count_pos] at h0
  match c, hc with
  | 0, _ => rfl
  | 1, hc =>
    have h1 := (run_count r (s := s.chan 1) h (p.channel 1)).1
    rw [p.length_channel hc] at h1
    show Chan.mk (run r (s.chan 0) (p.channel 0)).1.phase _ = _
    rw [h0]
    show Chan.mk (r.phaseAfter (s.chan 1).phase p.frames) _ = _
    rw [← h1]
    rfl
  | c + 2, hc => omega

/-- Frame `f` of channel `c` of a chunk is output `f` of the run of that channel, stored in
the format. -/
theorem sample_resampleChunk (r : Ratio) (rate : Nat) {s : State} (h : s.phase < r.den)
    (p : Pcm) {f c : Nat} (hc : c < p.spec.channels.count) (hf : f < r.outputs s.phase p.frames) :
    (p.resampleChunk r rate s).2.sample f c =
      p.spec.format.quantize ((run r (s.chan c) (p.channel c)).2.getD f 0) := by
  have h2 := p.spec.channels.count_le_two
  have hl := (run_count r (s := s.chan 0) h (p.channel 0)).2
  rw [p.length_channel p.spec.channels.count_pos] at hl
  refine (sample_ofFn (s := { p.spec with rate }) _
    (by rw [List.size_toArray, hl]; exact hf) hc).trans ?_
  match c, hc with
  | 0, _ => simp
  | 1, _ => simp
  | c + 2, hc => omega

/-- M-3 on buffers: resampling two chunks one after the other gives the state and the bytes
of resampling them appended. -/
theorem resampleChunk_append (r : Ratio) (rate : Nat) {s : State} (h : s.phase < r.den)
    (p q : Pcm) (hs : q.spec = p.spec) :
    let a := p.resampleChunk r rate s
    let b := q.resampleChunk r rate a.1
    ∃ hs' : b.2.spec = a.2.spec,
      (p.append q hs).resampleChunk r rate s = (b.1, a.2.append b.2 hs') := by
  intro a b
  have hs' : b.2.spec = a.2.spec := by
    show ({ q.spec with rate } : Spec) = { p.spec with rate }
    rw [hs]
  refine ⟨hs', ?_⟩
  have fa := frames_resampleChunk r rate h p
  have ha : a.1.phase < r.den := by
    show (p.resampleChunk r rate s).1.phase < _
    rw [fa.2]; exact r.phaseAfter_lt _ _
  have fb := frames_resampleChunk r rate ha q
  have fw := frames_resampleChunk r rate h (p.append q hs)
  rw [frames_append, r.outputs_add, r.phaseAfter_add] at fw
  have h0 : 0 < p.spec.channels.count := p.spec.channels.count_pos
  have e0 := chan_resampleChunk r rate h p h0
  apply Prod.ext
  · -- The held values: channel 1 of a mono buffer is empty, so its state stays.
    have hold1 : (run r (a.1.chan 1) (q.channel 1)).1.hold =
        (run r (run r (s.chan 1) (p.channel 1)).1 (q.channel 1)).1.hold := by
      by_cases hc : 1 < p.spec.channels.count
      · rw [show a.1.chan 1 = _ from chan_resampleChunk r rate h p hc]
      · have hq : q.channel 1 = [] := by unfold channel; rw [hs]; simp [hc]
        rw [hq]; rfl
    have e0' : a.1.chan 0 = (run r (s.chan 0) (p.channel 0)).1 := e0
    show State.mk (run r (s.chan 0) ((p.append q hs).channel 0)).1.phase
        (run r (s.chan 0) ((p.append q hs).channel 0)).1.hold
        (run r (s.chan 1) ((p.append q hs).channel 1)).1.hold =
      State.mk (run r (a.1.chan 0) (q.channel 0)).1.phase
        (run r (a.1.chan 0) (q.channel 0)).1.hold (run r (a.1.chan 1) (q.channel 1)).1.hold
    rw [channel_append, channel_append, run_append, run_append, hold1, e0']
  · refine ext_sample ?_ ?_ ?_
    · rfl
    · rw [frames_append]
      show _ = (p.resampleChunk r rate s).2.frames + (q.resampleChunk r rate a.1).2.frames
      rw [fw.1, fa.1, fb.1]
      show _ = _ + r.outputs (p.resampleChunk r rate s).1.phase _
      rw [fa.2]
    · intro f c hf hc
      have hc : c < p.spec.channels.count := hc
      rw [fw.1] at hf
      have hl := (run_count r (s := s.chan c) h (p.channel c)).2
      rw [p.length_channel hc] at hl
      have hl' : (run r (s.chan c) (p.channel c)).2.length = r.outputs s.phase p.frames := hl
      rw [sample_resampleChunk r rate h (p.append q hs) hc
        (by rw [frames_append, r.outputs_add]; exact hf)]
      rw [channel_append, run_append, sample_append]
      show _ = if f < (p.resampleChunk r rate s).2.frames then
          (p.resampleChunk r rate s).2.sample f c
        else (q.resampleChunk r rate a.1).2.sample (f - (p.resampleChunk r rate s).2.frames) c
      rw [fa.1]
      by_cases hlt : f < r.outputs s.phase p.frames
      · rw [sample_resampleChunk r rate h p hc hlt]
        simp only [hlt, ↓reduceIte, spec_append, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [hl']; exact hlt)]
      · rw [sample_resampleChunk r rate ha q (by rw [hs]; exact hc)
          (by
            show _ < r.outputs (p.resampleChunk r rate s).1.phase _
            rw [fa.2]; omega)]
        simp only [hlt, ↓reduceIte, spec_append, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hl']; omega), hl', hs,
          show a.1.chan c = _ from chan_resampleChunk r rate h p hc]

/-! ### Whole buffers -/

/-- The frames of `p` resampled to `rate`: `⌊frames · rate / own rate⌋`. -/
def resampledFrames (rate : Nat) (p : Pcm) : Nat := p.frames * rate / p.spec.rate

/-- Resample a whole buffer to `rate` frames per second, keeping its layout and format.
Refused, before any work: a rate outside the scope of `lim` (as in `Spec.check`), a buffer
whose own rate is zero (`Error.invalidArgument`), and a result whose bytes are above the limit
`kind` that the caller names (`Error.limitExceeded`; `LimitKind.audioClip` for a clip).
Nothing is truncated to fit. -/
def resample (lim : Limits) (kind : LimitKind) (rate : Nat) (p : Pcm) : Result Pcm := do
  let s ← Spec.check lim { p.spec with rate }
  let r ← Ratio.ofRates rate p.spec.rate
  lim.check kind (s.bytesOfFrames (p.resampledFrames rate))
  .ok (p.resampleChunk r rate {}).2

/-- A reduced ratio gives the count of the two rates. -/
theorem outputs_ofRates {rate own : Nat} {r : Ratio} (hr : 0 < rate) (ho : 0 < own)
    (h : Ratio.ofRates rate own = .ok r) (n : Nat) : r.outputs 0 n = n * rate / own := by
  obtain ⟨r', h', _, e1, e2⟩ := Ratio.ofRates_of_pos hr ho
  rw [h] at h'
  have h' := Except.ok.inj h'
  subst h'
  have hg : 0 < Nat.gcd rate own := Nat.gcd_pos_of_pos_left _ hr
  generalize Nat.gcd rate own = g at *
  subst e1 e2
  unfold Ratio.outputs
  rw [Nat.zero_add, Nat.mul_left_comm, Nat.mul_div_mul_left _ _ hg]

/-- `resample` in closed form, for a target in scope and a buffer with a positive rate. -/
theorem resample_eq {lim : Limits} {kind : LimitKind} {rate : Nat} {p : Pcm}
    (hv : ({ p.spec with rate } : Spec).Valid lim) (ho : 0 < p.spec.rate) :
    ∃ r, Ratio.ofRates rate p.spec.rate = .ok r ∧
      p.resample lim kind rate =
        if (p.spec.bytesOfFrames (p.resampledFrames rate)) ≤ lim.get kind then
          .ok (p.resampleChunk r rate {}).2
        else .error (.limitExceeded kind (p.spec.bytesOfFrames (p.resampledFrames rate))
          (lim.get kind)) := by
  obtain ⟨r, hr, _⟩ := Ratio.ofRates_of_pos (show 0 < rate from hv.rate_pos) ho
  refine ⟨r, hr, ?_⟩
  unfold resample
  rw [Spec.check_of_valid hv, hr]
  show (do lim.check kind (p.spec.bytesOfFrames (p.resampledFrames rate)); _) = _
  unfold Limits.check
  split <;> rfl

/-- `resample` succeeds exactly when the target is in scope, the buffer has a positive rate
and the result is within the limit. -/
theorem resample_ok_iff (lim : Limits) (kind : LimitKind) (rate : Nat) (p q : Pcm) :
    p.resample lim kind rate = .ok q ↔
      ({ p.spec with rate } : Spec).Valid lim ∧ 0 < p.spec.rate ∧
        p.spec.bytesOfFrames (p.resampledFrames rate) ≤ lim.get kind ∧
        ∃ r, Ratio.ofRates rate p.spec.rate = .ok r ∧ q = (p.resampleChunk r rate {}).2 := by
  by_cases hv : ({ p.spec with rate } : Spec).Valid lim
  · by_cases ho : 0 < p.spec.rate
    · obtain ⟨r, hr, e⟩ := resample_eq (kind := kind) hv ho
      rw [e]
      by_cases hl : p.spec.bytesOfFrames (p.resampledFrames rate) ≤ lim.get kind
      · simp only [hl, ↓reduceIte, hv, ho, true_and, hr]
        constructor
        · intro h; exact ⟨r, rfl, (Except.ok.inj h).symm⟩
        · rintro ⟨r', h', rfl⟩; rw [Except.ok.inj h']
      · simp [hl]
    · obtain ⟨what, hw⟩ := Ratio.ofRates_of_zero (outRate := rate) (inRate := p.spec.rate)
        (.inr (by omega))
      simp only [ho, false_and, and_false, iff_false]
      unfold resample
      rw [Spec.check_of_valid hv, hw]
      intro h; cases h
  · obtain ⟨e, he⟩ := (Spec.check_eq_error_iff lim _).mpr hv
    simp only [hv, false_and, iff_false]
    unfold resample
    rw [he]
    intro h; cases h

/-- The samples of a resampled buffer: frame `f` of channel `c` is output `f` of the closed
form on that channel, stored in the format. -/
theorem sample_resampleChunk_start (r : Ratio) (rate : Nat) (p : Pcm) {f c : Nat}
    (hc : c < p.spec.channels.count) (hf : f < r.outputs 0 p.frames) :
    (p.resampleChunk r rate {}).2.sample f c =
      p.spec.format.quantize (average r (p.sample · c) p.frames f) := by
  rw [sample_resampleChunk r rate r.den_pos p hc hf, State.chan_default]
  unfold channel
  simp only [hc, ↓reduceIte, run_range]
  congr 1
  rw [List.getD_eq_getElem?_getD]
  simp [hf]

/-- Storing an output loses nothing in `s16le` and the low byte in `u8`; it never saturates. -/
theorem sample_resampleChunk_exact (r : Ratio) (rate : Nat) (p : Pcm) {f c : Nat}
    (hc : c < p.spec.channels.count) (hf : f < r.outputs 0 p.frames) :
    (p.resampleChunk r rate {}).2.sample f c =
      match p.spec.format with
      | .s16le => (run r start (p.channel c)).2.getD f 0
      | .u8 => (run r start (p.channel c)).2.getD f 0 / 256 * 256 := by
  rw [sample_resampleChunk r rate r.den_pos p hc hf, State.chan_default]
  have hr : Sample.InRange ((run r start (p.channel c)).2.getD f 0) := by
    have hl := (run_count r (start_phase_lt r) (p.channel c)).2
    rw [p.length_channel hc] at hl
    have hf' : f < (run r start (p.channel c)).2.length := by rw [hl]; exact hf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf']
    refine run_bounds r (lo := -32768) (hi := 32767) (fun x hx => ?_) _ (List.getElem_mem hf')
    unfold channel at hx
    simp only [hc, ↓reduceIte] at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact p.sample_inRange i c
  cases p.spec.format <;> simp only [SampleFormat.quantize, Sample.clamp_of_inRange hr]

/-- M-3 on buffers: a resampled sample lies between any bounds of the samples of its channel,
in both formats. -/
theorem resampleChunk_bounds (r : Ratio) (rate : Nat) (p : Pcm) {f c : Nat}
    (hc : c < p.spec.channels.count) (hf : f < r.outputs 0 p.frames) {lo hi : Int}
    (h : ∀ i, i < p.frames → lo ≤ p.sample i c ∧ p.sample i c ≤ hi) :
    lo ≤ (p.resampleChunk r rate {}).2.sample f c ∧
      (p.resampleChunk r rate {}).2.sample f c ≤ hi := by
  rw [sample_resampleChunk_start r rate p hc hf]
  have hr := average_bounds r (g := (p.sample · c)) hf (lo := -32768) (hi := 32767)
    fun i _ _ => p.sample_inRange i c
  have hb := average_bounds r (g := (p.sample · c)) hf fun i hi' _ => h i hi'
  have hcl := Sample.clamp_of_inRange hr
  cases hfm : p.spec.format with
  | s16le => simp only [SampleFormat.quantize, hcl]; exact hb
  | u8 =>
    -- The inputs are multiples of 256, so the lower bound rounded up to one still holds.
    have hm := average_bounds r (g := (p.sample · c)) hf (lo := -(-lo / 256) * 256) (hi := hi)
      fun i hi' _ => by
        have h1 := h i hi'
        have h2 := (p.carries_sample i c).2 hfm
        show _ ≤ p.sample i c ∧ p.sample i c ≤ hi
        omega
    simp only [SampleFormat.quantize, hcl]
    omega

/-- M-3 on buffers: ratio 1 gives the same bytes. -/
theorem resampleChunk_one (r : Ratio) (h1 : r.num = r.den) (p : Pcm) :
    (p.resampleChunk r p.spec.rate {}).2 = p := by
  have e : r.outputs 0 p.frames = p.frames := by
    unfold Ratio.outputs; rw [h1, Nat.zero_add, Nat.mul_div_cancel _ r.den_pos]
  have hfr := (frames_resampleChunk r p.spec.rate (s := {}) r.den_pos p).1
  refine ext_sample ?_ (hfr.trans e) ?_
  · rfl
  intro f c hf hc
  have hc : c < p.spec.channels.count := hc
  rw [hfr] at hf
  rw [sample_resampleChunk r _ r.den_pos p hc hf, State.chan_default, run_one r h1]
  have hf : f < p.frames := by rw [← e]; exact hf
  unfold channel
  rw [List.getD_eq_getElem?_getD]
  simp only [hc, ↓reduceIte, List.getElem?_map, List.getElem?_range hf, Option.map_some,
    Option.getD_some]
  exact SampleFormat.quantize_of_carries (p.carries_sample f c)

/-- Resampling a buffer to its own rate changes nothing, byte for byte. -/
theorem resample_self {lim : Limits} {kind : LimitKind} {p : Pcm} (hv : p.spec.Valid lim)
    (hl : p.bytes.size ≤ lim.get kind) : p.resample lim kind p.spec.rate = .ok p := by
  have ho := hv.rate_pos
  obtain ⟨r, hr, e⟩ := resample_eq (kind := kind) (p := p) (rate := p.spec.rate) hv ho
  obtain ⟨r', hr', _, e1, e2⟩ := Ratio.ofRates_of_pos ho ho
  rw [hr] at hr'
  have hr' := Except.ok.inj hr'
  subst hr'
  have h1 : r.num = r.den :=
    Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left _ ho) (e1.symm.trans e2)
  have hn : p.resampledFrames p.spec.rate = p.frames := Nat.mul_div_cancel _ ho
  rw [e, hn, ← p.size_eq]
  simp only [hl, ↓reduceIte, resampleChunk_one r h1 p]

end Pcm

end LeanGtk.Audio

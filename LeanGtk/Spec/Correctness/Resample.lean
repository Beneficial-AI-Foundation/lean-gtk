import LeanGtk.Audio.Resample

/-!
# The streaming resampler (Plan.md §4.15, M-3)

Statements for M-3: resampling is exact in count and bounded in value, chunks equal the
whole, ratio 1 is the identity and a constant stays constant.

Conventions used below. A ratio `r` is `r.num / r.den`, output rate over input rate, both
positive. One input frame lasts `num` units and one output frame `den` units; the *phase* is
the number of units already read of the output frame in progress. `Audio.Resample.run r s xs`
feeds the samples `xs` of one channel to the state `s` and returns the new state and the list
of outputs; `Audio.Resample.start` is the state before the first frame, with phase 0.
`Audio.Resample.sumTo n f` is f 0 + … + f (n − 1). `/` rounds towards −∞, and subtraction of
natural numbers stops at zero. On buffers, `p.channel c` lists the samples of channel c, one
per frame.
-/

namespace LeanGtk.Spec

open LeanGtk

/-! ## Count and chunks -/

/-- PRIMARY SPEC
Resampling is exact in count: n input samples at ratio num/den give
⌊(phase + n × num) / den⌋ outputs, and the remainder of that division is the new phase, so no
rounding error builds up over a stream. The start has phase 0, and the phase always stays
below den (M-3). -/
def resample_count_exact : Prop :=
  (∀ (r : Audio.Ratio) (s : Audio.Resample.Chan) (xs : List Int), s.phase < r.den →
      (Audio.Resample.run r s xs).2.length = (s.phase + xs.length * r.num) / r.den ∧
      (Audio.Resample.run r s xs).1.phase = (s.phase + xs.length * r.num) % r.den ∧
      (Audio.Resample.run r s xs).1.phase < r.den) ∧
    Audio.Resample.start.phase = 0

/-- PRIMARY SPEC
Resampling a stream in chunks equals resampling it whole: feeding xs and then ys, from any
state, gives the outputs of xs followed by ys, and the same final state (M-3). -/
def resample_chunks_equal_whole : Prop :=
  ∀ (r : Audio.Ratio) (s : Audio.Resample.Chan) (xs ys : List Int),
    let a := Audio.Resample.run r s xs
    let b := Audio.Resample.run r a.1 ys
    Audio.Resample.run r s (xs ++ ys) = (b.1, a.2 ++ b.2)

/-- PRIMARY SPEC
Chunks equal the whole on mono and stereo buffers of either format too: resampling p and then
q gives the same bytes and the same final state as resampling p followed by q. Each chunk has
⌊(phase + frames × num) / den⌋ frames, keeps the layout and the format and gets the new rate
(M-3). -/
def resample_buffer_chunks_equal_whole : Prop :=
  ∀ (r : Audio.Ratio) (rate : Nat) (s : Audio.Resample.State) (p q : Audio.Pcm)
    (h : q.spec = p.spec), s.phase < r.den →
      let a := p.resampleChunk r rate s
      let b := q.resampleChunk r rate a.1
      a.2.frames = (s.phase + p.frames * r.num) / r.den ∧
      a.1.phase = (s.phase + p.frames * r.num) % r.den ∧
      a.2.spec = { rate := rate, channels := p.spec.channels, format := p.spec.format } ∧
      ∃ h' : b.2.spec = a.2.spec,
        (p.append q h).resampleChunk r rate s = (b.1, a.2.append b.2 h')

/-! ## Values -/

/-- PRIMARY SPEC
Each output is a weighted average of the input. Output k of a stream xs is
⌊Σ wᵢ·xᵢ / T⌋, where the weights wᵢ are natural numbers, so not negative, and sum to exactly
the positive denominator T, that is, to one; T is the larger of num and den (M-3). -/
def resample_output_is_weighted_average : Prop :=
  ∀ (r : Audio.Ratio) (xs : List Int) (k : Nat), k < xs.length * r.num / r.den →
    0 < max r.num r.den ∧
      Audio.Resample.sumTo xs.length (fun i => (Audio.Resample.weight r k i : Int)) =
        (max r.num r.den : Nat) ∧
      (Audio.Resample.run r Audio.Resample.start xs).2[k]? =
        some (Audio.Resample.sumTo xs.length
          (fun i => (Audio.Resample.weight r k i : Int) * xs.getD i 0) /
            ((max r.num r.den : Nat) : Int))

/-- PRIMARY SPEC
Going down (num ≤ den) the average is a box: the weight of input i in output k is the number
of units that the input's interval [i·num, (i+1)·num) and the output's interval
[k·den, (k+1)·den) have in common. An input on the boundary of two outputs is split between
them (M-3). -/
def resample_down_is_box_average : Prop :=
  ∀ (r : Audio.Ratio) (k i : Nat), r.num ≤ r.den →
    Audio.Resample.weight r k i =
      min ((k + 1) * r.den) ((i + 1) * r.num) - max (k * r.den) (i * r.num)

/-- PRIMARY SPEC
Going up (num > den) each output is a linear interpolation. Output k is read at time
(k+1)·den; when that is t units into input frame i, with 0 < t ≤ num, the output is
⌊((num − t)·previous + t·xᵢ) / num⌋, where previous is the input before xᵢ, and for the first
frame that frame itself (M-3). -/
def resample_up_is_linear_interpolation : Prop :=
  ∀ (r : Audio.Ratio) (xs : List Int) (k i t : Nat), r.den < r.num → i < xs.length →
    0 < t → t ≤ r.num → (k + 1) * r.den = i * r.num + t →
      (Audio.Resample.run r Audio.Resample.start xs).2[k]? =
        some ((((r.num : Int) - t) * xs.getD (i - 1) 0 + (t : Int) * xs.getD i 0) /
          (r.num : Int))

/-- PRIMARY SPEC
Resampling never overshoots: after rounding, each output lies between the smallest and the
largest input it reads, that is, between any bounds of the inputs with a positive weight. So
samples in −32768 … 32767 give outputs in that range, without saturation (M-3). -/
def resample_output_between_inputs : Prop :=
  (∀ (r : Audio.Ratio) (xs : List Int) (k : Nat) (y lo hi : Int),
      (Audio.Resample.run r Audio.Resample.start xs).2[k]? = some y →
      (∀ i, i < xs.length → 0 < Audio.Resample.weight r k i →
        lo ≤ xs.getD i 0 ∧ xs.getD i 0 ≤ hi) →
      lo ≤ y ∧ y ≤ hi) ∧
    ∀ (r : Audio.Ratio) (xs : List Int), (∀ x ∈ xs, -32768 ≤ x ∧ x ≤ 32767) →
      ∀ y ∈ (Audio.Resample.run r Audio.Resample.start xs).2, -32768 ≤ y ∧ y ≤ 32767

/-- PRIMARY SPEC
Ratio 1 is the identity: when num = den the outputs are the inputs, and a buffer resampled at
ratio 1, or to the rate it already has, is the same buffer, byte for byte (M-3). -/
def resample_ratio_one_is_identity : Prop :=
  (∀ (r : Audio.Ratio) (xs : List Int), r.num = r.den →
      (Audio.Resample.run r Audio.Resample.start xs).2 = xs) ∧
    (∀ (r : Audio.Ratio) (p : Audio.Pcm), r.num = r.den →
      (p.resampleChunk r p.spec.rate {}).2 = p) ∧
    ∀ (lim : Limits) (kind : LimitKind) (p : Audio.Pcm), p.spec.Valid lim →
      p.bytes.size ≤ lim.get kind → p.resample lim kind p.spec.rate = .ok p

/-- PRIMARY SPEC
A constant input gives the same constant from the first output on, whatever the ratio: n
copies of c give ⌊n × num / den⌋ copies of c (M-3). -/
def resample_constant_is_constant : Prop :=
  ∀ (r : Audio.Ratio) (n : Nat) (c : Int),
    (Audio.Resample.run r Audio.Resample.start (List.replicate n c)).2 =
      List.replicate (n * r.num / r.den) c

/-! ## Whole buffers -/

/-- PRIMARY SPEC
A buffer resampled to a new rate keeps its layout and format and has
⌊frames × new rate / old rate⌋ frames. Every channel is resampled on its own from the start,
at the ratio of the two rates in lowest terms: signed 16-bit stores the outputs exactly and
unsigned 8-bit rounds them down to a multiple of 256. In both formats each sample lies
between any bounds of its channel (M-3). -/
def resample_buffer : Prop :=
  ∀ (lim : Limits) (kind : LimitKind) (rate : Nat) (p q : Audio.Pcm),
    p.resample lim kind rate = .ok q →
      q.spec = { rate := rate, channels := p.spec.channels, format := p.spec.format } ∧
      q.frames = p.frames * rate / p.spec.rate ∧
      ∃ r : Audio.Ratio, r.num * p.spec.rate = rate * r.den ∧ Nat.gcd r.num r.den = 1 ∧
        ∀ f c : Nat, f < q.frames → c < p.spec.channels.count →
          (p.spec.format = .s16le → q.sample f c =
            (Audio.Resample.run r Audio.Resample.start (p.channel c)).2.getD f 0) ∧
          (p.spec.format = .u8 → q.sample f c =
            (Audio.Resample.run r Audio.Resample.start (p.channel c)).2.getD f 0 / 256 * 256) ∧
          ∀ lo hi : Int, (∀ i, i < p.frames → lo ≤ p.sample i c ∧ p.sample i c ≤ hi) →
            lo ≤ q.sample f c ∧ q.sample f c ≤ hi

/-- PRIMARY SPEC
The size of a resampled buffer is bounded before any work. Resampling succeeds exactly when
the new rate is in scope (8 000 Hz up to the rate limit), the buffer's own rate is not zero
and the ⌊frames × new rate / old rate⌋ frames of the result fit in the limit the caller names.
A result that does not fit is refused with a limit error that gives its exact size in bytes
and the bound; nothing is truncated (M-3). -/
def resample_buffer_bounded : Prop :=
  ∀ (lim : Limits) (kind : LimitKind) (rate : Nat) (p : Audio.Pcm),
    let size := p.frames * rate / p.spec.rate * p.spec.channels.count * p.spec.format.width
    ((∃ q, p.resample lim kind rate = .ok q) ↔
        (8000 ≤ rate ∧ rate ≤ lim.audioRate) ∧ 0 < p.spec.rate ∧ size ≤ lim.get kind) ∧
      (8000 ≤ rate → rate ≤ lim.audioRate → 0 < p.spec.rate → lim.get kind < size →
        p.resample lim kind rate = .error (.limitExceeded kind size (lim.get kind)))

/-! ## Ratios and planning -/

/-- SECONDARY SPEC
A ratio is accepted exactly when both parts are positive. Two positive rates give the ratio
output rate / input rate in lowest terms; a rate of zero is refused as an invalid argument
(M-3). -/
def resample_ratio_checked : Prop :=
  (∀ (num den : Nat) (r : Audio.Ratio),
      Audio.Ratio.check num den = .ok r ↔ 0 < num ∧ 0 < den ∧ r.num = num ∧ r.den = den) ∧
    (∀ out inp : Nat, 0 < out → 0 < inp →
      ∃ r, Audio.Ratio.ofRates out inp = .ok r ∧ r.num * inp = out * r.den ∧
        Nat.gcd r.num r.den = 1) ∧
    ∀ out inp : Nat, out = 0 ∨ inp = 0 →
      ∃ what, Audio.Ratio.ofRates out inp = .error (.invalidArgument what)

/-- SECONDARY SPEC
The number of input samples to ask for is exact: from a state with the given phase, n samples
give at least m outputs exactly when n is at least `inputsFor phase m` (M-3). -/
def resample_inputs_needed : Prop :=
  ∀ (r : Audio.Ratio) (s : Audio.Resample.Chan) (xs : List Int) (m : Nat), s.phase < r.den →
    (m ≤ (Audio.Resample.run r s xs).2.length ↔ r.inputsFor s.phase m ≤ xs.length)

end LeanGtk.Spec

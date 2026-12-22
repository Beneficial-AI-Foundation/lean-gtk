import LeanGtk.Audio.Mix
import LeanGtk.Audio.Fast.Gain

/-!
# Fast mixing (Plan.md §4.15 M-2, §8.4, P-1)

`Pcm.mixFramesFast` gives the bytes of `Pcm.mixFrames` for every list of voices. A module that
imports this one gets it in compiled code (`@[csimp]`, `mixFrames_eq_mixFramesFast`), and
`Pcm.mix` with it (`mix_eq_mixFast`).

* **One pass, no lists for each sample.** For each output sample the loop walks the voices,
  adds `sample · gain` in 64 bits, shifts once, saturates once and stores.
* **Ended voices cost nothing.** The work is cut into runs (`mixRuns`). At the start of a run
  the voices that have ended are dropped, and the run lasts until the next voice ends, so
  there is at most one run more than there are voices.
* **Range.** The kernel runs when the gains add up to at most `gainCap = 2^31` (32768 times
  unity in all); the total is then below `2^46` in size. Louder mixes, where one voice may
  cancel another far out of range, go to the reference.
-/

namespace LeanGtk.Audio

namespace Fast

/-- What the mixing loop needs of a voice. -/
structure Src where
  /-- The bytes of the voice. -/
  bytes : ByteArray
  /-- Its number of samples, all channels counted. -/
  len : Nat
  /-- Its gain in units of 1/65536. -/
  gain : Int64

/-- A voice as the loop reads it. -/
def srcOf (f : SampleFormat) (v : MixVoice) : Src :=
  { bytes := v.pcm.bytes, len := v.pcm.bytes.size / f.width, gain := Int64.ofNat v.gain }

/-- `acc` plus the sum of `sample · gain` over the voices at sample `k`, where `rd` reads a
sample. -/
@[specialize] def total (rd : ByteArray → Nat → Int64) : List Src → Nat → Int64 → Int64
  | [], _, acc => acc
  | v :: vs, k, acc => total rd vs k (acc + rd v.bytes k * v.gain)

/-- The samples until the next voice ends, at most `n`, for voices that have not ended at
`k`. -/
def runLength (vs : List Src) (k n : Nat) : Nat := vs.foldl (fun m v => min m (v.len - k)) n

/-- Mix the `n` samples from `k` on, in runs: drop the voices that have ended, mix until the
next one ends, and go on. `fuel` bounds the number of cuts; without it the rest is mixed in
one run. -/
@[specialize] def mixRuns (rd : ByteArray → Nat → Int64) (f : SampleFormat) :
    (fuel : Nat) → List Src → (n k : Nat) → ByteArray → ByteArray
  | 0, vs, n, k, b => build n k b fun b k => push f b (scale (total rd vs k 0))
  | fuel + 1, vs, n, k, b =>
    let live := vs.filter fun v => decide (k < v.len)
    let m := runLength live k n
    let b := build m k b fun b k => push f b (scale (total rd live k 0))
    if n ≤ m then b else mixRuns rd f fuel live (n - m) (k + m) b

/-- The bytes of `n` frames of the mix. -/
def mixBytes (s : Spec) (n : Nat) (vs : List MixVoice) : ByteArray :=
  let f := s.format
  let srcs := vs.map (srcOf f)
  let count := n * s.channels.count
  let out := ByteArray.emptyWithCapacity (count * f.width)
  match f with
  | .u8 => mixRuns (fun b k => read .u8 b k) .u8 vs.length srcs count 0 out
  | .s16le => mixRuns (fun b k => read .s16le b k) .s16le vs.length srcs count 0 out

/-! ## The loop is the reference -/

/-- A voice that has ended reads as 0. -/
theorem decodeAt_ended {f : SampleFormat} {b : ByteArray} {k : Nat} (h : b.size / f.width ≤ k) :
    f.decodeAt b k = 0 := by
  cases f <;> simp only [SampleFormat.width, SampleFormat.decodeAt] at *
  · have h' : ¬ k < b.size := by omega
    simp only [h', ↓reduceDIte]
  · have h' : ¬ 2 * k + 1 < b.size := by omega
    simp only [h', ↓reduceDIte]

/-- The recorded length is the length of the bytes. -/
def Sized (f : SampleFormat) (vs : List Src) : Prop := ∀ v ∈ vs, v.len = v.bytes.size / f.width

/-- Dropping the voices that ended by sample `k` changes no total from there on. -/
theorem total_filter {f : SampleFormat} {vs : List Src} (h : Sized f vs) {k j : Nat}
    (hj : k ≤ j) (acc : Int64) :
    total (read f) (vs.filter fun v => decide (k < v.len)) j acc = total (read f) vs j acc := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih =>
    have ih := ih fun w hw => h w (by simp [hw])
    by_cases hk : k < v.len
    · simp only [hk, decide_true, List.filter_cons_of_pos, total, ih]
    · have hv := h v (by simp)
      have z : read f v.bytes j * v.gain = 0 := by
        rw [read_eq, decodeAt_ended (by omega)]
        exact Int64.zero_mul
      simp only [hk, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, total, ih, z, Int64.add_zero]

/-- A run ends within the samples asked for. -/
theorem runLength_le (vs : List Src) (k n : Nat) : runLength vs k n ≤ n := by
  unfold runLength
  induction vs generalizing n with
  | nil => exact Nat.le_refl _
  | cons v vs ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

/-- Mixing in runs is mixing sample by sample with all the voices. -/
theorem mixRuns_eq (f : SampleFormat) (fuel : Nat) {vs : List Src} (h : Sized f vs)
    (n k : Nat) (b : ByteArray) :
    mixRuns (read f) f fuel vs n k b =
      build n k b fun b k => push f b (scale (total (read f) vs k 0)) := by
  induction fuel generalizing vs n k b with
  | zero => rfl
  | succ fuel ih =>
    have hl : Sized f (vs.filter fun v => decide (k < v.len)) := fun v hv =>
      h v (List.mem_filter.mp hv).1
    have hm := runLength_le (vs.filter fun v => decide (k < v.len)) k n
    simp only [mixRuns, ih hl]
    generalize runLength (vs.filter fun v => decide (k < v.len)) k n = m at *
    have step : ∀ (b : ByteArray) (i : Nat), k ≤ i →
        push f b (scale (total (read f) (vs.filter fun v => decide (k < v.len)) i 0)) =
          push f b (scale (total (read f) vs i 0)) := fun b i hi => by rw [total_filter h hi]
    split
    · next hn =>
      have e : m = n := by omega
      subst e
      exact build_congr _ fun b i hi _ => step b i hi
    · have e : n = m + (n - m) := by omega
      rw [e, build_add, ← e]
      rw [build_congr b fun b i hi _ => step b i hi]
      exact build_congr _ fun b i hi _ => step b i (by omega)

/-- The word the loop adds up is the exact total. -/
theorem total_eq (f : SampleFormat) (vs : List MixVoice) (k : Nat) (acc : Int) :
    total (read f) (vs.map (srcOf f)) k (Int64.ofInt acc) =
      Int64.ofInt (vs.foldl (fun a v => a + f.decodeAt v.pcm.bytes k * (v.gain : Int)) acc) := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, total, srcOf, List.foldl_cons]
    rw [read_eq, ← Int64.ofInt_eq_ofNat, ← Int64.ofInt_mul, ← Int64.ofInt_add]
    exact ih _

/-- The sum of the gains of the voices. -/
def gainSum (vs : List MixVoice) : Nat := vs.foldl (fun n v => n + v.gain) 0

/-- The exact total is at most 32768 times the sum of the gains in size. -/
theorem total_bounds (f : SampleFormat) (vs : List MixVoice) (k : Nat) (acc : Int) (z : Nat)
    (hl : -(32768 * (z : Int)) ≤ acc) (hu : acc ≤ 32768 * (z : Int)) :
    let t := vs.foldl (fun a v => a + f.decodeAt v.pcm.bytes k * (v.gain : Int)) acc
    let g := vs.foldl (fun n v => n + v.gain) z
    0 ≤ t + 32768 * (g : Int) ∧ t ≤ 32768 * (g : Int) := by
  induction vs generalizing acc z with
  | nil => exact ⟨by dsimp only [List.foldl_nil]; omega, hu⟩
  | cons v vs ih =>
    have hx := decodeAt_inRange f v.pcm.bytes k
    unfold Sample.InRange at hx
    have h1 := Int.mul_le_mul_of_nonneg_right hx.1 (Int.natCast_nonneg v.gain)
    have h2 := Int.mul_le_mul_of_nonneg_right hx.2 (Int.natCast_nonneg v.gain)
    exact ih _ _ (by dsimp only; omega) (by dsimp only; omega)

/-- `mixBytes` gives the bytes of the reference, when the gains add up to at most the cap. -/
theorem mixBytes_eq {s : Spec} (n : Nat) {vs : List MixVoice} (h : ∀ v ∈ vs, v.pcm.spec = s)
    (hg : gainSum vs ≤ gainCap) : mixBytes s n vs = (Pcm.mixFrames s n vs h).bytes := by
  have e : mixBytes s n vs = mixRuns (read s.format) s.format vs.length
      (vs.map (srcOf s.format)) (n * s.channels.count) 0
      (ByteArray.emptyWithCapacity (n * s.channels.count * s.format.width)) := by
    unfold mixBytes
    cases s.format <;> rfl
  have hz : Sized s.format (vs.map (srcOf s.format)) := fun v hv => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    rfl
  unfold Pcm.mixFrames
  rw [e, mixRuns_eq _ _ hz, ofFn_bytes]
  refine build_congr _ fun b k _ _ => ?_
  have ht : mixTotal vs (k / s.channels.count) (k % s.channels.count) =
      vs.foldl (fun a v => a + s.format.decodeAt v.pcm.bytes k * (v.gain : Int)) 0 := by
    unfold mixTotal
    exact foldl_congr _ fun a v hv => by
      have hs := h v hv
      have := sample_div_mod v.pcm k
      rw [hs] at this
      rw [this, Pcm.sampleAt, hs]
  have hb := total_bounds s.format vs k 0 0 (by omega) (by omega)
  unfold gainSum gainCap at hg
  unfold mixLevel
  rw [ht, push_clamp]
  have z : (0 : Int64) = Int64.ofInt 0 := rfl
  rw [z, total_eq]
  simp only at hb
  generalize vs.foldl (fun a v => a + s.format.decodeAt v.pcm.bytes k * (v.gain : Int)) 0 = t at *
  rw [scale_eq (by unfold Fits; omega), push_eq _ _ (by unfold Fits; omega)]

end Fast

namespace Pcm

open Fast

/-- `Pcm.mixFrames`, fast: one 64-bit product for each sample of each voice that has not
ended. When the gains add up to more than `Fast.gainCap` it is the reference. -/
def mixFramesFast (s : Spec) (n : Nat) (vs : List MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s) :
    Pcm :=
  if hg : gainSum vs ≤ gainCap then
    ⟨s, mixBytes s n vs, by rw [mixBytes_eq n h hg]; exact (mixFrames s n vs h).whole⟩
  else mixFrames s n vs h

/-- P-1: the fast mix is the reference, for every list of voices, gains included; compiled code
runs the fast one. -/
@[csimp] theorem mixFrames_eq_mixFramesFast : @mixFrames = @mixFramesFast := by
  funext s n vs h
  unfold mixFramesFast
  split
  · next hg => exact Pcm.ext rfl (mixBytes_eq n h hg).symm
  · rfl

/-- `Pcm.mix` through the fast kernel. -/
def mixFast (s : Spec) (vs : List MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s) : Pcm :=
  mixFramesFast s (longest vs) vs h

/-- P-1: the fast whole mix is the reference. -/
@[csimp] theorem mix_eq_mixFast : @mix = @mixFast := by
  funext s vs h
  unfold mix mixFast
  rw [mixFrames_eq_mixFramesFast]

end Pcm

end LeanGtk.Audio

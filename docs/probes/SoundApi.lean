/-! # Sound plan probe (docs/sound-plan.md)

A standalone check, on the pinned toolchain and with no imports beyond core, that

* the request and status types of the plan's API sketch elaborate, and the emulator example
  type-checks against a stand-in for `Cmd`;
* the proof style the plan relies on works without Mathlib for the four kinds of statement
  it makes: saturation (M-2), exact time with a carried remainder (M-1), exact resampling
  counts (M-3) and queue accounting (M-5).

Nothing here is the implementation. The real definitions live under `LeanGtk/Audio/` and
state their guarantees in `LeanGtk/Spec`. Check with `lean docs/probes/SoundApi.lean`.
-/

namespace SoundProbe

/-! ## API sketch -/

/-- Sample encodings of Tier 1. Samples are signed 16-bit inside the toolkit. -/
inductive SampleFormat where
  | u8 | s16le
  deriving DecidableEq, Repr

/-- Channel layouts of Tier 1. -/
inductive Channels where
  | mono | stereo
  deriving DecidableEq, Repr

/-- Frames per second, layout and encoding of one stream. -/
structure Spec where
  rate : Nat := 48000
  channels : Channels := .stereo
  format : SampleFormat := .s16le
  deriving DecidableEq, Repr

/-- What happens to new frames when the queue is at its cap. -/
inductive Overflow where
  | dropNewest | dropOldest | flush
  deriving DecidableEq, Repr

/-- Latency target and queue cap in nanoseconds, like every `Duration` in the toolkit. -/
structure StreamConfig where
  latency : Nat := 80000000
  maxQueue : Nat := 250000000
  overflow : Overflow := .flush
  deriving DecidableEq, Repr

/-- An application-chosen stream name. -/
abbrev StreamId := Nat

/-- The closed set of sound requests. There is no constructor that records. -/
inductive Request where
  | start (id : StreamId) (spec : Spec) (cfg : StreamConfig := {})
  | write (id : StreamId) (pcm : ByteArray)
  | pause (id : StreamId) (paused : Bool)
  | flush (id : StreamId)
  | gain (id : StreamId) (q16 : Nat)
  | query (id : StreamId)
  | stop (id : StreamId) (drain : Bool := true)

/-- Where a stream is in its life. -/
inductive StreamState where
  | closed | starting | playing | paused | failed (reason : String)
  deriving DecidableEq, Repr

/-- Frame counts since the stream started. `accepted = delivered + queued + dropped`. -/
structure Status where
  state : StreamState := .closed
  accepted : Nat := 0
  delivered : Nat := 0
  queued : Nat := 0
  dropped : Nat := 0
  underruns : Nat := 0
  deriving DecidableEq, Repr

/-- Stand-in for `LeanGtk.Cmd`, enough to type-check the example. -/
inductive Cmd (μ ε : Type) where
  | app (effect : ε)
  | quit

/-- An emulator's effect type embeds the sound requests next to its own. -/
inductive Fx where
  | audio (r : Request)
  | saveState

/-- Messages of the example. -/
inductive Msg where
  | frame (pcm : ByteArray)
  | sound (s : Status)
  | closed

/-- The model of the example keeps the last status it was told. -/
structure Model where
  sound : Status := {}

/-- The emulator example of Plan.md §5.8 with real sound requests. -/
def update : Msg → Model → Model × List (Cmd Msg Fx)
  | .frame pcm, m => (m, [.app (.audio (.write 0 pcm))])
  | .sound s, m => ({ m with sound := s }, [])
  | .closed, m => (m, [.app (.audio (.stop 0)), .quit])

/-- The stream is opened once, from `init`. -/
def initCmds : List (Cmd Msg Fx) :=
  [.app (.audio (.start 0 { rate := 44100, channels := .mono }))]

/-! ## M-2: gain and mixing never wrap -/

/-- Smallest and largest sample. -/
abbrev lo : Int := -32768
/-- Largest sample. -/
abbrev hi : Int := 32767

/-- Saturate an exact value to the sample range. -/
def clamp (x : Int) : Int := max lo (min hi x)

theorem clamp_range (x : Int) : lo ≤ clamp x ∧ clamp x ≤ hi := by
  unfold clamp lo hi; omega

theorem clamp_id {x : Int} (h : lo ≤ x ∧ x ≤ hi) : clamp x = x := by
  unfold clamp lo hi at *; omega

/-- The mix of any number of voices: the exact sum, saturated once. -/
def mix (voices : List Int) : Int := clamp voices.sum

theorem mix_range (v : List Int) : lo ≤ mix v ∧ mix v ≤ hi := clamp_range _

theorem mix_silence : mix [] = 0 := by decide

theorem mix_single {x : Int} (h : lo ≤ x ∧ x ≤ hi) : mix [x] = x := by
  simp [mix, clamp_id h]

/-- The order of the voices does not matter. -/
theorem mix_comm (a b : List Int) : mix (a ++ b) = mix (b ++ a) := by
  simp [mix, List.sum_append, Int.add_comm]

/-- Gain in 1/65536 units, rounded half up. `65536` is unity. -/
def gain (g : Nat) (x : Int) : Int := (x * g + 32768) / 65536

theorem gain_unity (x : Int) : gain 65536 x = x := by
  unfold gain; omega

theorem gain_zero (x : Int) : gain 0 x = 0 := by
  unfold gain; omega

/-- A gain of at most unity keeps a sample in range, so no saturation is needed after it. -/
theorem gain_range {g : Nat} {x : Int} (hg : g ≤ 65536) (hx : lo ≤ x ∧ x ≤ hi) :
    lo ≤ gain g x ∧ gain g x ≤ hi := by
  unfold gain lo hi at *
  have hg' : (0 : Int) ≤ g := Int.natCast_nonneg g
  have hg'' : (g : Int) ≤ 65536 := by omega
  have upper : x * g ≤ 32767 * 65536 := by
    by_cases h : 0 ≤ x
    · have h1 : x * g ≤ x * 65536 := Int.mul_le_mul_of_nonneg_left hg'' h
      omega
    · have h1 : x * g ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hg'
      omega
  have lower : -32768 * 65536 ≤ x * g := by
    by_cases h : 0 ≤ x
    · have h1 : 0 ≤ x * g := Int.mul_nonneg h hg'
      omega
    · have h1 : x * 65536 ≤ x * g := Int.mul_le_mul_of_nonpos_left (by omega) hg''
      omega
  generalize x * (g : Int) = y at *
  omega

/-! ## M-1: exact time with a carried remainder -/

/-- Frames due after `dt` nanoseconds at `rate`, with the remainder carried in `frac`. -/
def advance (rate frac dt : Nat) : Nat × Nat :=
  ((frac + dt * rate) / 1000000000, (frac + dt * rate) % 1000000000)

/-- Splitting an interval changes neither the number of frames nor the remainder: no drift. -/
theorem advance_split (rate frac a b : Nat) :
    advance rate frac (a + b) =
      ((advance rate frac a).1 + (advance rate (advance rate frac a).2 b).1,
       (advance rate (advance rate frac a).2 b).2) := by
  simp only [advance, Nat.add_mul]
  generalize a * rate = x
  generalize b * rate = y
  refine Prod.ext ?_ ?_ <;> simp only <;> omega

/-! ## M-3: exact resampling counts -/

/-- Output frames for `n` input frames at ratio `p / q`, with the phase carried. -/
def resampleCount (p q phase n : Nat) : Nat × Nat :=
  ((phase + n * p) / q, (phase + n * p) % q)

/-- Streaming equals batch: chunk boundaries do not change the number of output frames. -/
theorem resampleCount_split (p q phase a b : Nat) (hq : 0 < q) :
    resampleCount p q phase (a + b) =
      ((resampleCount p q phase a).1 + (resampleCount p q (resampleCount p q phase a).2 b).1,
       (resampleCount p q (resampleCount p q phase a).2 b).2) := by
  simp only [resampleCount, Nat.add_mul]
  generalize a * p = x
  generalize b * p = y
  have key : phase + (x + y) = (phase + x) % q + y + q * ((phase + x) / q) := by
    have := Nat.mod_add_div (phase + x) q
    omega
  refine Prod.ext ?_ ?_ <;> simp only
  · rw [key, Nat.add_mul_div_left _ _ hq]; omega
  · rw [key, Nat.add_mul_mod_self_left]

/-! ## M-5: the queue accounts for every frame -/

/-- Frame counters of a bounded queue. -/
structure Queue where
  cap : Nat
  accepted : Nat := 0
  delivered : Nat := 0
  queued : Nat := 0
  dropped : Nat := 0

/-- Every accepted frame is delivered, still queued or dropped, and the queue fits its cap. -/
def Queue.Inv (q : Queue) : Prop :=
  q.accepted = q.delivered + q.queued + q.dropped ∧ q.queued ≤ q.cap

/-- Accept `n` frames, dropping the newest that do not fit. -/
def Queue.write (q : Queue) (n : Nat) : Queue :=
  let take := min n (q.cap - q.queued)
  { q with accepted := q.accepted + n, queued := q.queued + take, dropped := q.dropped + (n - take) }

/-- The device takes up to `n` frames. The second component is how many it got. -/
def Queue.pull (q : Queue) (n : Nat) : Queue × Nat :=
  let k := min n q.queued
  ({ q with queued := q.queued - k, delivered := q.delivered + k }, k)

/-- Drop everything that is queued. -/
def Queue.flush (q : Queue) : Queue :=
  { q with queued := 0, dropped := q.dropped + q.queued }

theorem Queue.write_inv {q : Queue} (h : q.Inv) (n : Nat) : (q.write n).Inv := by
  simp only [Queue.Inv, Queue.write] at *; omega

theorem Queue.pull_inv {q : Queue} (h : q.Inv) (n : Nat) : (q.pull n).1.Inv := by
  simp only [Queue.Inv, Queue.pull] at *; omega

theorem Queue.flush_inv {q : Queue} (h : q.Inv) : q.flush.Inv := by
  simp only [Queue.Inv, Queue.flush] at *; omega

/-- The device never gets more than it asked for or more than was queued. -/
theorem Queue.pull_le (q : Queue) (n : Nat) : (q.pull n).2 ≤ n ∧ (q.pull n).2 ≤ q.queued := by
  simp only [Queue.pull]; omega

end SoundProbe

open SoundProbe in
#print axioms gain_range
open SoundProbe in
#print axioms advance_split
open SoundProbe in
#print axioms resampleCount_split
open SoundProbe in
#print axioms Queue.write_inv
open SoundProbe in
#print axioms mix_comm

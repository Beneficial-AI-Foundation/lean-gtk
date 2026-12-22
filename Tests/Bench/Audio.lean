import LeanGtk.Audio.Stream
import LeanGtk.Audio.Voices
import LeanGtk.Graphics.Checksum
import Tests.Audio.Fast

/-! # Sound benchmark (Plan.md §8.1–§8.3, S9; P-1)

Each case does the work for one second of sound in 60 ticks, one for each display frame:
800 frames of sound at 48 000 Hz stereo (`48s`), or 735 at 44 100 Hz mono (`44m`), both signed
16-bit. All input is integer PCM made here, before the clock starts.

| Case | Work of one tick |
|---|---|
| `queue` | `Stream.write`, then `Stream.take` at unity gain in the stream's own format: the queue only |
| `gain`, `fade` | one kernel at gain 0.7; a fade from 0 to unity that lasts the whole second |
| `convert` | `48s` to mono, `44m` to stereo |
| `resample` | `48s` to 44 100 Hz (down), `44m` to 48 000 Hz (up) |
| `mix8` | `Pcm.mixFrames` of eight buffers |
| `stream` | `Stream.write`, then `Stream.take` at gain 0.7 for a stereo device |
| `voices8` | `Voices.render` of eight looping voices for a 48 000 Hz stereo pool, from `48s` clips (no change of rate) or `44m` clips (scene S9: converted, resampled and mixed) |

**The two arms.** `fast` calls the usual names. `ref` runs the reference bodies: the kernels from
`Tests/Audio/Fast.lean`, and below the bodies of `renderFast` and of the voice path with those
kernels inside. An `example … := rfl` ties each copy to its original. The `queue` case has one
arm, because the queue has no second implementation.

**Measurement.** Only the step of a tick is timed. The output goes into a CRC-32 after the clock
has stopped, and the run fails when the arms of a case disagree or a case changes between rounds.
The arms alternate which goes first, the first case rotates with the round, and the first round
is not counted. No device is involved and the queue holds four ticks.
-/

namespace Tests.Bench.Audio

open LeanGtk LeanGtk.Audio Tests.Audio.Fast

/-! ## The paths with the reference kernels -/

/-- The body of `renderFast`, the way of a buffer to the device, with the reference kernels. -/
def refRender (d : DeviceFormat) (g : Nat) (p : Pcm) : Pcm :=
  let q :=
    if g = unityGain then p
    else refGain g (if p.spec.format = .s16le then p else refConvert p.spec.channels .s16le p)
  if q.spec.channels = d.channels ∧ q.spec.format = d.format then q
  else refConvert d.channels d.format q

example : @refRender = @renderFast := rfl

section Voice

variable {s : Audio.Spec}

/-- The body of `Voice.feed` with the reference kernels. -/
def refFeed (v : Voice s) (k : Nat) : Voice s :=
  let o := refResample v.step s.rate v.state (refConvert s.channels .s16le (v.clip.cycle v.pos k))
  { v with
    pos := if v.looping then (v.pos + k) % v.clip.frames else v.pos + k
    state := o.1
    ready := v.ready.append o.2 (v.spec_chunk k)
    ready_spec := v.ready_spec }

example : @refFeed = @Voice.feed := rfl

/-- The body of `Voice.advance` with the reference kernels. -/
def refAdvance (v : Voice s) (n : Nat) : Pcm × Voice s :=
  let m := v.serve n
  let w := refFeed v (v.need m)
  (w.ready.take m, w.cut m)

example : @refAdvance = @Voice.advance := rfl

/-- The sound of `Voices.renderFrames` with the reference kernels, and the voices after it. -/
def refVoices (vs : List (Voice s)) (n : Nat) : Pcm × List (Voice s) :=
  let ran := vs.map fun v => refAdvance v n
  (refConvert s.channels s.format
    (refMix (workSpec s) n (ran.map fun r => ⟨r.1, r.2.gain⟩) (by
      intro m hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact v.spec_advance n)),
    (ran.map fun r => r.2).filter fun v => !v.ended)

example {lim : Limits} (p : Voices lim s) (n : Nat) :
    (refVoices p.list n).1 = (p.renderFrames n).1 := rfl

end Voice

/-! ## Timing -/

/-- The display frames of one second. -/
private def ticks : Nat := 60

/-- One timed second. -/
private structure Sample where
  /-- Nanoseconds of the 60 ticks together. -/
  total : Nat := 0
  /-- Nanoseconds of the slowest tick. -/
  worst : Nat := 0
  /-- CRC-32 of the output. -/
  crc : UInt32 := 0xFFFFFFFF
  /-- Bytes of output. -/
  bytes : Nat := 0

/-- Evaluate now: the call cannot move across the reads of the clock. -/
@[noinline] private def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- Time 60 steps from the state `init`. -/
private def time {σ : Type} (init : σ) (step : Nat → σ → ByteArray × σ) : IO Sample := do
  let mut state := init
  let mut r : Sample := {}
  for t in [:ticks] do
    let current := state
    let start ← IO.monoNanosNow
    let (out, next) ← force fun _ => step t current
    let stop ← IO.monoNanosNow
    state := next
    r := { total := r.total + (stop - start), worst := max r.worst (stop - start)
           crc := Checksum.crcUpdate r.crc out, bytes := r.bytes + out.size }
  return r

/-- One line of the table. -/
private structure Case where
  /-- The work and the format. -/
  name : String
  /-- The frames of sound in the second. -/
  frames : Nat
  /-- The reference, where there is one. -/
  ref : Option (IO Sample)
  /-- The code the toolkit runs. -/
  fast : IO Sample

/-! ## Material -/

private def stereo48 : Audio.Spec := { rate := 48000, channels := .stereo, format := .s16le }
private def mono44 : Audio.Spec := { rate := 44100, channels := .mono, format := .s16le }

/-- A gain of 0.7. -/
private def gain : Nat := 45875

/-- Voice `k` of the material: a saw with a pitch of its own, at most 10 005 in size. -/
private def saw (k f c : Nat) : Int :=
  ((f * (211 + 37 * k + 5 * c) + 997 * k) % 20011 : Nat) - 10005

/-- One second of voice `k`, cut into ticks. -/
private def second (s : Audio.Spec) (k : Nat) : Array Pcm :=
  let n := s.rate / ticks
  (Array.range ticks).map fun t => Pcm.ofFn s n fun f c => saw k (t * n + f) c

/-- The buffer of tick `t`. -/
private def at' (input : Array Pcm) (t : Nat) : Pcm := input.getD t (Pcm.empty stereo48)

/-- A case whose ticks do not depend on each other. -/
private def kernel (name : String) (frames : Nat) (ref fast : Nat → Pcm) : Case :=
  { name, frames
    ref := some (time () fun t _ => ((ref t).bytes, ()))
    fast := time () fun t _ => ((fast t).bytes, ()) }

private def orThrow {α : Type} (what : String) : Result α → IO α
  | .ok a => pure a
  | .error _ => throw (.userError s!"S9: {what} refused")

/-- A started stream that already holds four ticks. -/
private def openStream (s : Audio.Spec) (d : DeviceFormat) (g : Nat) (input : Array Pcm) :
    IO (Stream .default) := do
  let mut st := (← orThrow "stream" (Stream.create .default s {} d)).deviceStarted.setGain g
  for t in [ticks - 4:ticks] do
    st ← orThrow "write" (st.write (at' input t).bytes)
  return st

/-- One tick of a stream: write a buffer, hand the device as many frames. A refused write gives
no output, which the checks see. -/
private def pump (input : Array Pcm) (n t : Nat) (st : Stream .default) :
    Pcm × Stream .default :=
  match st.write (at' input t).bytes with
  | .ok st => st.take (st.deviceSpec.bytesOfFrames n)
  | .error _ => (Pcm.empty st.deviceSpec, st)

private def eightVoices (s : Audio.Spec) : IO (Voices .default stereo48) := do
  let mut pool ← orThrow "pool" (Voices.create .default stereo48)
  for k in [:8] do
    -- Between 0.31 and 0.87 s, so every loop goes round within the second.
    let clip ← orThrow "clip" (Clip.tabulate .default s (s.rate * (31 + 8 * k) / 100) (saw k))
    pool := (← orThrow "voice" (pool.play clip { gain := 9000 + 1500 * k, looping := true })).2
  return pool

/-! ## Cases -/

private def singles (tag : String) (s : Audio.Spec) (outRate : Nat) (ch : Channels) :
    IO (List Case) := do
  let input := second s 0
  let n := s.rate / ticks
  let φ : Fade := { start := 0, target := unityGain, frames := s.rate }
  let r ← orThrow "ratio" (Ratio.ofRates outRate s.rate)
  let own ← openStream s s.deviceFormat unityGain input
  let live ← openStream s {} gain input
  return [
    { name := s!"queue {tag}", frames := s.rate, ref := none
      fast := time own fun t st => let (p, st) := pump input n t st; (p.bytes, st) },
    kernel s!"gain {tag}" s.rate (fun t => refGain gain (at' input t))
      (fun t => (at' input t).gain gain),
    kernel s!"fade {tag}" s.rate (fun t => refFade φ (t * n) (at' input t))
      (fun t => (at' input t).fade φ (t * n)),
    kernel s!"convert {tag}" s.rate (fun t => refConvert ch .s16le (at' input t))
      (fun t => (at' input t).convert ch .s16le),
    { name := s!"resample {tag}", frames := s.rate
      ref := some (time ({} : Resample.State) fun t h =>
        let (h, p) := refResample r outRate h (at' input t); (p.bytes, h))
      fast := time ({} : Resample.State) fun t h =>
        let (h, p) := (at' input t).resampleChunk r outRate h; (p.bytes, h) },
    { name := s!"stream {tag}", frames := s.rate
      ref := some (time own fun t st =>
        let (p, st) := pump input n t st; ((refRender {} gain p).bytes, st))
      fast := time live fun t st => let (p, st) := pump input n t st; (p.bytes, st) }]

private def voices (tag : String) (s : Audio.Spec) : IO Case := do
  let pool ← eightVoices s
  let n := stereo48.rate / ticks
  return { name := s!"voices8 {tag}", frames := stereo48.rate
           ref := some (time pool.list fun _ vs => let (p, vs) := refVoices vs n; (p.bytes, vs))
           fast := time pool fun _ pool =>
             match pool.render n with
             | .ok (p, pool) => (p.bytes, pool)
             | .error _ => (ByteArray.empty, pool) }

private def mixing : Case :=
  let inputs := (List.range 8).map fun k => (9000 + 1500 * k, second stereo48 k)
  let at8 (t : Nat) : List MixVoice := inputs.map fun (g, xs) => { pcm := at' xs t, gain := g }
  let n := stereo48.rate / ticks
  kernel "mix8 48s" stereo48.rate
    (fun t => let vs := at8 t
      if h : ∀ v ∈ vs, v.pcm.spec = stereo48 then refMix stereo48 n vs h
      else Pcm.empty stereo48)
    (fun t => let vs := at8 t
      if h : ∀ v ∈ vs, v.pcm.spec = stereo48 then Pcm.mixFrames stereo48 n vs h
      else Pcm.empty stereo48)

/-! ## Report -/

/-- `num / den` with `places` decimals, rounded down. -/
private def decimal (places num den : Nat) : String :=
  let scale := 10 ^ places
  let v := num * scale / den
  let digits := toString (v % scale)
  s!"{v / scale}.{"".pushn '0' (places - digits.length)}{digits}"

/-- The rank `k` of the interval `[k, n + 1 − k]` of docs/perf/protocol.md: the largest `k` with
`2 · Pr[Binomial(n, ½) < k] ≤ 0.05`, or 1 when there is none. -/
private def rank (n : Nat) : Nat := Id.run do
  let mut tail := 0
  let mut term := 1
  let mut k := 0
  for i in [:n] do
    if 40 * (tail + term) > 2 ^ n then break
    tail := tail + term
    term := term * (n - i) / (i + 1)
    k := i + 1
  return max k 1

/-- Median, and the ends of its 95 % interval. -/
private def summary (xs : Array Nat) : Nat × Nat × Nat :=
  let ys := xs.qsort (· < ·)
  let n := ys.size
  let k := rank n
  ((ys.getD ((n - 1) / 2) 0 + ys.getD (n / 2) 0) / 2, ys.getD (k - 1) 0, ys.getD (n - k) 0)

private def micros (xs : Array Nat) : String :=
  let (m, lo, hi) := summary xs
  s!"{decimal 1 m 1000} [{decimal 1 lo 1000}, {decimal 1 hi 1000}]"

/-- Time just the deployed S9 voice path for the interleaved controls and profiler.
Discard one warm-up second. Each row gives the sample index, nanoseconds, finalized CRC-32
and byte count. Check even the warm-up against the standalone reference for this fixture. -/
private def control (seconds : Nat) : IO (Array String) := do
  let mut rows := #[]
  let c ← voices "44m" mono44
  for i in [:seconds + 1] do
    let sample ← c.fast
    let crc := sample.crc ^^^ 0xFFFFFFFF
    unless crc == 433844864 && sample.bytes == stereo48.bytesOfFrames stereo48.rate do
      throw (.userError s!"S9: voices8 44m gave CRC-32 {crc} over {sample.bytes} bytes")
    if i > 0 then rows := rows.push s!"S9,{i},{sample.total},{crc},{sample.bytes}"
  return rows

/-- Run `rounds` counted rounds. Print a row `S9,round,case,arm,ns,slowest_tick_ns` for each
second timed, then a table. The time of one second of sound divided by a second is also the share
of a 16.7 ms display frame that a tick takes. -/
def run (rounds : Nat) (controlOnly : Bool := false) : IO Unit := do
  if controlOnly then
    for row in ← control rounds do IO.println row
    return
  let a ← singles "48s" stereo48 44100 .mono
  let b ← singles "44m" mono44 48000 .stereo
  let cases := (a ++ b ++ [mixing, ← voices "48s" stereo48, ← voices "44m" mono44]).toArray
  let mut results := cases.map fun _ => ((#[], #[], #[]) : Array Nat × Array Nat × Array Nat)
  let mut sums : Array (Option (UInt32 × Nat)) := cases.map fun _ => none
  for round in [:rounds + 1] do
    for j in [:cases.size] do
      let i := (round + j) % cases.size
      let some c := cases[i]? | continue
      let mut ref : Option Sample := none
      if round % 2 == 0 then
        if let some r := c.ref then ref := some (← r)
      let fast ← c.fast
      if round % 2 == 1 then
        if let some r := c.ref then ref := some (← r)
      let sum := (fast.crc, fast.bytes)
      if fast.bytes == 0 then throw (.userError s!"S9: {c.name} gave no sound")
      if let some r := ref then
        unless (r.crc, r.bytes) == sum do throw (.userError s!"S9: the arms of {c.name} disagree")
      if let some (some old) := sums[i]? then
        unless old == sum do throw (.userError s!"S9: {c.name} changed between rounds")
      sums := sums.setIfInBounds i (some sum)
      if round > 0 then
        if let some r := ref then IO.println s!"S9,{round},{c.name},ref,{r.total},{r.worst}"
        IO.println s!"S9,{round},{c.name},fast,{fast.total},{fast.worst}"
        results := results.modify i fun (x, y, z) =>
          ((ref.map fun r => x.push r.total).getD x, y.push fast.total, z.push fast.worst)
  IO.println s!"\n{rounds} rounds; microseconds for one second of sound: median [95 % interval]\n"
  IO.println ("| case | reference | fast | ref/fast | fast, ns per frame " ++
    "| share of a 16.7 ms frame | slowest tick | CRC-32 | bytes |")
  IO.println "|---|---|---|---|---|---|---|---|---|"
  for ((c, x, y, z), sum) in (cases.zip results).zip sums do
    let (m, _, _) := summary y
    let (ref, ratio) := if x.isEmpty then ("none", "none")
      else (micros x, decimal 2 (summary x).1 (max m 1))
    let (crc, bytes) := sum.getD (0, 0)
    let share := decimal 3 (100 * m) 1000000000
    IO.println (s!"| {c.name} | {ref} | {micros y} | {ratio} | {decimal 2 m c.frames} " ++
      s!"| {share} % | {decimal 1 (summary z).1 1000} | {crc ^^^ 0xFFFFFFFF} | {bytes} |")

end Tests.Bench.Audio

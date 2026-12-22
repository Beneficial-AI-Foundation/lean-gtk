import LeanGtk.Audio.Voices
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Clip and voice suite (task 20.21a; Plan.md §4.15 M-2, M-3, M-4, M-5)

Random histories of a voice pool against a renderer written here on its own: it computes each
output frame of each voice from the clip in closed form (no state, no chunks), sums the
products, and encodes the bytes itself. Then random chunk splits, and fixed examples: tones
and ramps, loops of 1 to 5 frames at odd ratios, limits, extreme gains and ratios, handles,
and a WAV file played back. The properties are proved in
`LeanGtk/Proofs/Correctness/Voices.lean`; these tests run the compiled code.
-/

namespace Tests.Audio.Voices

open LeanGtk LeanGtk.Audio Tests.Kit

/-! ## The reference renderer -/

/-- A sound as the reference sees it: its rate, its channels and its frames. -/
structure Sound where
  /-- Frames per second. -/
  rate : Nat
  /-- Two channels? -/
  stereo : Bool
  /-- The frames; a mono frame has its sample twice. -/
  frames : Array (Int × Int)

/-- Input frame `i` for a pool with one or two channels; a loop starts again. -/
def Sound.input (x : Sound) (stereo loop : Bool) (i : Nat) : Int × Int :=
  let (l, r) := x.frames.getD (if loop then i % x.frames.size else i) (0, 0)
  if stereo then (l, r) else
    let m := Int.fdiv (l + r) 2
    (m, m)

/-- A voice as the reference sees it. The ratio is not reduced. -/
structure RefVoice where
  /-- Its number, in the order of starting. -/
  id : Nat
  /-- What it plays. -/
  sound : Sound
  /-- Output units. -/
  num : Nat
  /-- Input units. -/
  den : Nat
  /-- The gain. -/
  gain : Nat
  /-- Does it start again? -/
  loop : Bool
  /-- The frames given so far. -/
  at_ : Nat := 0

/-- Output frame `k` of a voice, in closed form. -/
def RefVoice.out (v : RefVoice) (stereo : Bool) (k : Nat) : Int × Int :=
  let x := v.sound.input stereo v.loop
  if !v.loop && v.sound.frames.size * v.num / v.den ≤ k then (0, 0)
  else if v.num ≤ v.den then
    let first := k * v.den / v.num
    let last := ((k + 1) * v.den - 1) / v.num
    let sum := (List.range (last + 1 - first)).foldl (fun (a : Int × Int) j =>
      let i := first + j
      let w : Int := (min ((k + 1) * v.den) ((i + 1) * v.num) : Nat) -
        (max (k * v.den) (i * v.num) : Nat)
      (a.1 + w * (x i).1, a.2 + w * (x i).2)) (0, 0)
    (Int.fdiv sum.1 v.den, Int.fdiv sum.2 v.den)
  else
    let time := (k + 1) * v.den
    let i := (time - 1) / v.num
    let cur := x i
    let prev := if i = 0 then cur else x (i - 1)
    let before : Int := (i + 1) * v.num - time
    (Int.fdiv (before * prev.1 + (v.num - before) * cur.1) v.num,
      Int.fdiv (before * prev.2 + (v.num - before) * cur.2) v.num)

/-- The bytes of a mixed value. -/
def encode (s16 : Bool) (total : Int) : List UInt8 :=
  let y := Int.fdiv total 65536
  let y := if y > 32767 then 32767 else if y < -32768 then -32768 else y
  if s16 then
    let u := (if y < 0 then y + 65536 else y).toNat
    [UInt8.ofNat (u % 256), UInt8.ofNat (u / 256)]
  else [UInt8.ofNat ((y + 32768).toNat / 256)]

/-- `n` frames of the mix of the voices. -/
def refRender (stereo s16 : Bool) (vs : List RefVoice) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun f =>
    let t := vs.foldl (fun (a : Int × Int) v =>
      let o := v.out stereo (v.at_ + f)
      (a.1 + o.1 * v.gain, a.2 + o.2 * v.gain)) (0, 0)
    if stereo then encode s16 t.1 ++ encode s16 t.2 else encode s16 t.1

/-! ## Random histories -/

/-- A spec from raw test material. -/
def mkSpec (rate : Nat) (stereo s16 : Bool) : Audio.Spec :=
  { rate, channels := if stereo then .stereo else .mono, format := if s16 then .s16le else .u8 }

/-- The rates in the tests. -/
def rates : List Nat := [8000, 11025, 44100, 48000]

/-- The speeds in the tests, with the pool rates never outside the range of ratios. -/
def speeds : List (Nat × Nat) := [(1, 1), (3, 2), (2, 3), (7, 5), (1, 8), (8, 1), (5, 1)]

/-- The gains in the tests. -/
def gains : List Nat := [65536, 65536, 32768, 0, 1, 100000, 16777216]

/-- A speed from its parts, or normal speed. -/
def speed (a b : Nat) : Ratio :=
  (Ratio.check a b).toOption.getD ⟨1, 1, by decide, by decide⟩

/-- A pseudo-random sample, one time in four at an end of the range. -/
def noise (seed i : Nat) : Int :=
  let h := (seed * 7919 + i * 104729 + 13) % 65537
  let h := h * h % 65537
  if h % 8 = 0 then 32767 else if h % 8 = 1 then -32768 else ((h % 65536 : Nat) : Int) - 32768

/-- A sound for the pool and for the reference. In `u8` the values are multiples of 256. -/
def mkSound (rate len seed : Nat) (stereo s16 : Bool) : Option (Clip Limits.default) × Sound :=
  let v := fun i => let x := noise seed i; if s16 then x else Int.fdiv x 256 * 256
  let g := fun f c => if stereo then v (2 * f + c) else v f
  ((Clip.tabulate Limits.default (mkSpec rate stereo s16) len g).toOption,
    { rate, stereo, frames := ((List.range len).map fun f => (g f 0, g f 1)).toArray.map
        fun (l, r) => if stereo then (l, r) else (l, l) })

/-- A pool beside its reference. -/
structure Pair (s : Audio.Spec) where
  /-- The pool under test. -/
  pool : Voices Limits.default s
  /-- The voices of the reference, ended ones included. -/
  ref : List RefVoice := []
  /-- The handles given so far, newest first. -/
  handles : List VoiceId := []
  /-- Did everything agree so far? -/
  ok : Bool := true

/-- One event: play, stop or set a gain, chosen by the first number, and then a chunk whose
length is the last number. -/
def Pair.event {s : Audio.Spec} (x : Pair s) (e : List Nat) : Pair s :=
  let a := fun i => e.getD i 0
  let stereo := s.channels == .stereo
  let s16 := s.format == .s16le
  let x : Pair s :=
    if a 0 < 5 then
      let rate := rates.getD (a 1 % 4) 8000
      let (n, d) := speeds.getD (a 2 % 7) (1, 1)
      let gain := gains.getD (a 3 % 7) 0
      let loop := a 4 % 2 == 1 && a 5 % 8 != 0
      let (clip, sound) := mkSound rate (a 5 % 8) (a 6) (a 4 / 2 % 2 == 1) (a 4 / 4 % 2 == 1)
      match clip with
      | none => { x with ok := false }
      | some c =>
        match x.pool.play c { gain, speed := speed n d, looping := loop } with
        | .error _ => { x with ok := false }
        | .ok (h, pool) =>
          { x with
            pool
            handles := h :: x.handles
            ref := x.ref ++ [{ id := h.id, sound, num := s.rate * d, den := rate * n, gain, loop }]
            ok := x.ok && !x.handles.contains h }
    else
      match x.handles[a 1 % (x.handles.length + 1)]? with
      | none => x
      | some h =>
        if a 0 < 7 then
          { x with pool := x.pool.stop h, ref := x.ref.filter fun v => v.id != h.id }
        else
          let gain := gains.getD (a 3 % 7) 0
          match x.pool.setGain h gain with
          | .error _ => { x with ok := false }
          | .ok pool =>
            { x with pool, ref := x.ref.map fun v => if v.id == h.id then { v with gain } else v }
  let n := a 7
  match x.pool.render n with
  | .error _ => { x with ok := false }
  | .ok (out, pool) =>
    let ref := x.ref.map fun v => { v with at_ := v.at_ + n }
    let alive := ref.filter fun v =>
      v.loop || decide (v.at_ < v.sound.frames.size * v.num / v.den)
    { x with
      pool, ref
      ok := x.ok && out.bytes.toList == refRender stereo s16 x.ref n && out.spec == s &&
        pool.list.map (·.id) == alive.map (·.id) &&
        x.handles.all fun h => pool.isPlaying h == alive.any fun v => v.id == h.id }

/-- Raw material: the shape of the pool and a list of events. -/
def genHistory : Gen (Nat × List (List Nat)) :=
  Gen.pair (Gen.nat 15) (Gen.listOf 8 (Gen.vector 8 (Gen.nat 9)))

/-- The format of a pool from one number. -/
def poolSpec (k : Nat) : Audio.Spec :=
  mkSpec (rates.getD (k % 4) 8000) (k / 4 % 2 == 1) (k / 8 % 2 == 1)

/-- Render the chunks one after the other and append the bytes. -/
def renderAll {s : Audio.Spec} (p : Voices Limits.default s) (ns : List Nat) :
    Option (List UInt8 × Voices Limits.default s) :=
  ns.foldl (fun o n => o.bind fun (b, p) =>
    (p.render n).toOption.map fun (out, p) => (b ++ out.bytes.toList, p)) (some ([], p))

/-- What identifies the state of a voice. -/
def fingerprint {s : Audio.Spec} (p : Voices Limits.default s) :
    List (Nat × Nat × Resample.State × List UInt8) :=
  p.list.map fun v => (v.id, v.pos, v.state, v.ready.bytes.toList)

/-- Property checks. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "random histories give the bytes of the reference renderer" genHistory
    (fun (k, events) =>
      match Voices.create Limits.default (poolSpec k) with
      | .error _ => false
      | .ok pool => (events.foldl Pair.event ({ pool } : Pair (poolSpec k))).ok)
    (trials := trials))
  fails := fails + (← check "any split into chunks gives the same bytes and the same state"
    (Gen.pair genHistory (Gen.listOf 8 (Gen.nat 20)))
    (fun ((k, events), cuts) =>
      match Voices.create Limits.default (poolSpec k) with
      | .error _ => false
      | .ok pool =>
        let p := (events.foldl Pair.event ({ pool } : Pair (poolSpec k))).pool
        match renderAll p cuts, renderAll p [cuts.sum] with
        | some (a, q), some (b, r) => a == b && fingerprint q == fingerprint r
        | _, _ => false)
    (trials := trials))
  return fails

/-! ## Examples -/

/-- A clip from samples, under the default limits. -/
def clipOf (s : Audio.Spec) (xs : List Int) : Option (Clip Limits.default) :=
  (Clip.ofSamples Limits.default s xs).toOption

/-- Play one clip in an empty pool of the format `s` and render the chunks: the samples. -/
def playOne (s : Audio.Spec) (c : Option (Clip Limits.default)) (cfg : PlayConfig)
    (ns : List Nat) : Option (List Int) := do
  let c ← c
  let p ← (Voices.create Limits.default s).toOption
  let (_, p) ← (p.play c cfg).toOption
  let (_, xs) ← ns.foldl (fun o n => o.bind fun (p, xs) =>
    (p.render n).toOption.map fun (out, p) => (p, xs ++ out.samples)) (some (p, []))
  return xs

/-- Is the result this error? -/
def isError {α : Type} (r : Result α) (e : Error) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-- Is the result an invalid-argument error? -/
def isInvalid {α : Type} (r : Result α) : Bool :=
  match r with
  | .error (.invalidArgument _) => true
  | _ => false

/-- Examples for clips. -/
def clipExamples : IO Nat := do
  let mut fails := 0
  let s := mkSpec 8000 false true
  let tone := Clip.tabulate Limits.default s 400 fun f _ => if f / 20 % 2 = 0 then 9000 else -9000
  let file := tone.toOption.bind fun c => (Wav.encode Limits.default c.pcm).toOption
  fails := fails + (← expect "a tone written to a WAV file comes back as the same clip"
    (tone.toOption.isSome &&
      (file.bind fun b => (Clip.ofWav Limits.default b).toOption) == tone.toOption))
  fails := fails + (← expect "and plays as the same bytes"
    (match file.bind fun b => (Clip.ofWav Limits.default b).toOption, tone.toOption with
      | some c, some t => playOne s (some c) {} [150, 0, 250] == some t.pcm.samples
      | _, _ => false))
  fails := fails + (← expect "a cut file is refused with the error of the decoder"
    (match file with
      | some b =>
        let cut := b.extract 0 (b.size - 1)
        match Clip.ofWav Limits.default cut, Wav.decode Limits.default cut with
        | .error e, .error e' => e == e'
        | _, _ => false
      | none => false))
  let small : Limits := { Limits.default with audioClip := 7 }
  fails := fails + (← expect "clips above the limit are refused, from every source"
    (isError (Clip.ofPcm small (Pcm.silence s 4)) (.limitExceeded .audioClip 8 7) &&
      isError (Clip.ofSamples small s [1, 2, 3, 4]) (.limitExceeded .audioClip 8 7) &&
      isError (Clip.tabulate small s 4 fun _ _ => 0) (.limitExceeded .audioClip 8 7)))
  fails := fails + (← expect "a rate out of scope and half a frame are refused"
    ((Clip.ofPcm Limits.default (Pcm.silence (mkSpec 7999 false true) 4)).toOption.isNone &&
      isError (Clip.ofPcm Limits.default (Pcm.silence (mkSpec 192001 false true) 4))
        (.limitExceeded .audioRate 192001 192000) &&
      (clipOf (mkSpec 8000 true true) [1, 2, 3]).isNone))
  return fails

/-- Examples for one voice. -/
def voiceExamples : IO Nat := do
  let mut fails := 0
  let s := mkSpec 8000 false true
  let ramp := clipOf s [10, 20, 30]
  fails := fails + (← expect "a clip in the pool's format comes out, then silence"
    (playOne s ramp {} [2, 4] == some [10, 20, 30, 0, 0, 0]))
  fails := fails + (← expect "a loop has no gap"
    (playOne s ramp { looping := true } [2, 5] == some [10, 20, 30, 10, 20, 30, 10]))
  fails := fails + (← expect "going up, a loop interpolates across its end"
    (playOne s ramp { looping := true, speed := speed 1 2 } [3, 1, 5] ==
      some [10, 10, 15, 20, 25, 30, 20, 10, 15]))
  fails := fails + (← expect "going down, a loop averages across its end"
    (playOne s ramp { looping := true, speed := speed 2 1 } [1, 3] == some [15, 20, 25, 15]))
  fails := fails + (← expect "a last output that is not complete is not played"
    (playOne s ramp { speed := speed 2 1 } [3] == some [15, 0, 0]))
  fails := fails + (← expect "half gain rounds down, 256 times unity saturates, 0 is silent"
    (playOne s (clipOf s [3, -3, 200]) { gain := 32768 } [3] == some [1, -2, 100] &&
      playOne s (clipOf s [3, -3, 200]) { gain := maxVoiceGain } [3] == some [768, -768, 32767] &&
      playOne s (clipOf s [3, -3, 200]) { gain := 0 } [3] == some [0, 0, 0]))
  fails := fails + (← expect "stereo in a mono pool is mixed down; mono in stereo is copied"
    (playOne s (clipOf (mkSpec 8000 true true) [10, 20, -1, -2]) {} [2] == some [15, -2] &&
      playOne (mkSpec 8000 true true) ramp {} [2] == some [10, 10, 20, 20]))
  -- Loops of 1 to 5 frames at odd ratios, against the reference.
  let mut good := true
  for len in [1, 2, 3, 4, 5] do
    for (a, b) in [(7, 3), (3, 7), (64, 1), (1, 64), (63, 2), (2, 63), (101, 100)] do
      let (clip, sound) := mkSound 8000 len (len * a + b) false true
      let v : RefVoice := { id := 0, sound, num := b, den := a, gain := 65536, loop := true }
      let want := (List.range 70).map fun k => (v.out false k).1
      let got := playOne s clip { looping := true, speed := speed a b } [1, 0, 33, 2, 34]
      good := good && got == some want
  fails := fails + (← expect "loops of 1 to 5 frames at ratios up to 64 either way" good)
  fails := fails + (← expect "an empty clip is silent, also in a loop"
    (playOne s (clipOf s []) { looping := true } [2, 2] == some [0, 0, 0, 0]))
  return fails

/-- Examples for the pool. -/
def poolExamples : IO Nat := do
  let mut fails := 0
  let s := mkSpec 8000 false true
  let some c := clipOf s [20000, 20000, 20000, 20000]
    | return 1
  let some e := clipOf s []
    | return 1
  let lim : Limits := { Limits.default with audioVoices := 2, audioQueue := 10 }
  let some cs := (Clip.ofPcm lim c.pcm).toOption
    | return 1
  let some p0 := (Voices.create lim s).toOption
    | return 1
  let .ok (h1, p1) := p0.play cs { looping := true }
    | return 1
  let .ok (h2, p2) := p1.play cs
    | return 1
  let samples := fun (p : Voices lim s) (n : Nat) =>
    ((p.render n).toOption.map fun o => o.1.samples)
  fails := fails + (← expect "two loud voices saturate once"
    (samples p2 5 == some [32767, 32767, 32767, 32767, 20000]))
  fails := fails + (← expect "a full pool refuses and keeps its voices"
    (isError (p2.play cs) (.limitExceeded .audioVoices 3 2) && p2.count == 2 &&
      p2.oldest == some h1))
  fails := fails + (← expect "a stopped voice is silent from the next frame"
    (samples (p2.stop h1) 5 == some [20000, 20000, 20000, 20000, 0] &&
      samples (p2.stop h2) 5 == samples p1 5 && samples p2.stopAll 3 == some [0, 0, 0] &&
      p2.stopAll.count == 0))
  fails := fails + (← expect "an ended voice makes room and its handle is not used again"
    (match p2.render 4 with
      | .ok (_, q) =>
        q.count == 1 && !q.isPlaying h2 && q.isPlaying h1 &&
          (match q.play cs with
            | .ok (h3, r) => h3 != h1 && h3 != h2 && r.count == 2
            | .error _ => false)
      | .error _ => false))
  fails := fails + (← expect "more frames than the limit are refused"
    (isError (p2.render 11) (.limitExceeded .audioQueue 11 10) &&
      (p2.render 10).toOption.isSome))
  fails := fails + (← expect "gains and ratios out of range are refused"
    (isInvalid (p1.play cs { gain := maxVoiceGain + 1 }) &&
      isInvalid (p1.setGain h1 (maxVoiceGain + 1)) &&
      isInvalid (p1.play cs { speed := speed 65 1 }) &&
      isInvalid (p1.play cs { speed := speed 1 65 }) &&
      (p1.play cs { speed := speed 64 1 }).toOption.isSome))
  fails := fails + (← expect "a loop that is turned off plays its pass to the end"
    (match p1.render 6 with
      | .ok (_, q) => samples (q.setLooping h1 false) 4 == some [20000, 20000, 0, 0]
      | .error _ => false))
  fails := fails + (← expect "changes to a voice that has left change nothing"
    (samples ((p2.stop h2).setLooping h2 true) 6 == samples p1 6 &&
      ((p2.stop h2).setGain h2 0).toOption.map (samples · 6) == some (samples p1 6)))
  let some q0 := (Voices.create Limits.default s).toOption
    | return 1
  fails := fails + (← expect "an empty clip leaves at the next render"
    (match q0.play e with
      | .ok (h, q) => q.isPlaying h && ((q.render 0).toOption.map fun o => o.2.count) == some 0
      | .error _ => false))
  let many := (List.range 70).foldl (fun (p, n) _ =>
    match p.play c with
    | .ok (_, p) => (p, n)
    | .error _ => (p, n + 1)) (q0, 0)
  fails := fails + (← expect "64 voices by default" (many.1.count == 64 && many.2 == 6))
  fails := fails + (← expect "a pool with a rate out of scope is refused"
    ((Voices.create Limits.default (mkSpec 7999 true true)).toOption.isNone &&
      (Voices.create Limits.default (mkSpec 192001 true true)).toOption.isNone))
  -- A long request over a one-frame loop: no stack, one pass at a time.
  fails := fails + (← expect "100000 frames of a one-frame loop"
    (match (clipOf s [7]).map fun c => q0.play c { looping := true, speed := speed 3 1 } with
      | some (.ok (_, q)) =>
        (match q.render 100000 with
          | .ok (out, _) => out.frames == 100000 && out.sample 0 0 == 7 && out.sample 99999 0 == 7
          | .error _ => false)
      | _ => false))
  return fails

/-- The clip and voice suite. -/
def suite : Suite where
  name := "audio.voices"
  run := do
    return (← props) + (← clipExamples) + (← voiceExamples) + (← poolExamples)

end Tests.Audio.Voices

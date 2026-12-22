import LeanGtk.Audio.Convert
import Tests.Audio.Pcm

/-!
# PCM conversion suite (task 20.3; Plan.md §4.15 M-1, §5.10)

Fixed byte vectors and property tests for `Audio.Pcm.convert`, `toFormat`, `toChannels` and
`Audio.mixDown`: the round trips of M-1 (`u8 → s16le → u8`, mono → stereo → mono), what the
lossy directions keep, and the facts a stream machine relies on (frames kept, the same
format is the identity, chunks convert like the whole). The properties are proved in
`LeanGtk/Proofs/Correctness/Pcm.lean`; these tests exercise the compiled code.
-/

namespace Tests.Audio.Convert

open LeanGtk LeanGtk.Audio Tests.Kit Tests.Audio.Pcm

/-- The bytes of a buffer after a conversion. -/
def convBytes (ch : Channels) (fmt : SampleFormat) (p : Audio.Pcm) : List Nat :=
  nats (p.convert ch fmt).bytes

/-- The four targets of a conversion. -/
def targets : List (Channels × SampleFormat) :=
  [(.mono, .u8), (.mono, .s16le), (.stereo, .u8), (.stereo, .s16le)]

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "u8 → s16le → u8 is the identity on every buffer"
    (Gen.pair Gen.bool (Gen.listOf 48 (Gen.nat 255)))
    (fun (st, raw) =>
      let p := mk (mkSpec 22050 st false) raw
      (p.toFormat .s16le).toFormat .u8 == p && (p.toFormat .s16le).samples == p.samples &&
        (p.toFormat .s16le).bytes.size == 2 * p.bytes.size)
    (trials := trials))
  fails := fails + (← check "widening to s16le and back to the own format is the identity"
    genRaw
    (fun ((st, s16), raw) =>
      let p := mk (mkSpec 44100 st s16) raw
      (p.toFormat .s16le).toFormat p.spec.format == p)
    (trials := trials))
  fails := fails + (← check "s16le → u8 → s16le clears the low byte of every sample"
    (Gen.pair Gen.bool (Gen.listOf 48 (Gen.nat 255)))
    (fun (st, raw) =>
      let p := mk (mkSpec 48000 st true) raw
      let q := (p.toFormat .u8).toFormat .s16le
      q.samples == p.samples.map (fun x => x / 256 * 256) &&
        ((p.samples.zip q.samples).all fun (x, y) => decide (y ≤ x ∧ x < y + 256)) &&
        q.frames == p.frames &&
        -- Once the low bytes are gone, the round trip is the identity.
        (q.toFormat .u8).toFormat .s16le == q)
    (trials := trials))
  fails := fails + (← check "mono → stereo → mono is the identity on every buffer"
    (Gen.pair Gen.bool (Gen.listOf 48 (Gen.nat 255)))
    (fun (s16, raw) =>
      let p := mk (mkSpec 8000 false s16) raw
      let q := p.toChannels .stereo
      q.toChannels .mono == p && q.frames == p.frames &&
        q.samples == p.samples.flatMap (fun x => [x, x]))
    (trials := trials))
  fails := fails + (← check "stereo → mono is the floor of the average of each frame"
    (Gen.pair Gen.bool (Gen.listOf 48 (Gen.nat 255)))
    (fun (s16, raw) =>
      let p := mk (mkSpec 48000 true s16) raw
      let m := p.toChannels .mono
      m.frames == p.frames &&
        (List.range p.frames).all fun f =>
          let l := p.sample f 0
          let r := p.sample f 1
          let avg := (l + r) / 2
          m.sample f 0 == (if s16 then avg else avg / 256 * 256) &&
            mixDown l r == avg && decide (2 * avg ≤ l + r ∧ l + r ≤ 2 * avg + 1) &&
            decide (min l r ≤ avg ∧ avg ≤ max l r) && inRange avg)
    (trials := trials))
  fails := fails + (← check "conversion to the same layout and format is the identity" genRaw
    (fun ((st, s16), raw) =>
      let p := mk (mkSpec 48000 st s16) raw
      p.convert p.spec.channels p.spec.format == p && p.toFormat p.spec.format == p &&
        p.toChannels p.spec.channels == p)
    (trials := trials))
  fails := fails + (← check "conversion keeps rate and frames; bytes = frames · channels · width"
    genRaw
    (fun ((st, s16), raw) =>
      let p := mk (mkSpec 32000 st s16) raw
      targets.all fun (ch, fmt) =>
        let q := p.convert ch fmt
        q.frames == p.frames && q.spec == { rate := 32000, channels := ch, format := fmt } &&
          q.bytes.size == p.frames * ch.count * fmt.width && q.samples.all inRange)
    (trials := trials))
  fails := fails + (← check "converting chunk by chunk equals converting the whole"
    (Gen.pair genRaw (Gen.listOf 48 (Gen.nat 255)))
    (fun (((st, s16), raw), raw2) =>
      let s := mkSpec 48000 st s16
      let p := mk s raw
      let q := mk s raw2
      if h : q.spec = p.spec then
        targets.all fun (ch, fmt) =>
          convBytes ch fmt (p.append q h) == convBytes ch fmt p ++ convBytes ch fmt q
      else false)
    (trials := trials))
  fails := fails + (← check "silence converts to silence"
    (Gen.pair (Gen.pair Gen.bool Gen.bool) (Gen.nat 24))
    (fun ((st, s16), n) =>
      let s := mkSpec 48000 st s16
      targets.all fun (ch, fmt) =>
        (Pcm.silence s n).convert ch fmt ==
          Pcm.silence { rate := 48000, channels := ch, format := fmt } n)
    (trials := trials))
  return fails

/-- Fixed examples: byte vectors of each conversion, rounding, degenerate buffers. -/
def examples : IO Nat := do
  let mut fails := 0
  let monoU8 := mkSpec 8000 false false
  let monoS16 := mkSpec 44100 false true
  let stereoU8 := mkSpec 22050 true false
  let stereoS16 := mkSpec 48000 true true
  -- Format conversion.
  fails := fails + (← expect "u8 → s16le: bytes 0, 127, 128, 255 become -32768, -256, 0, 32512"
    (nats ((mk monoU8 [0, 127, 128, 255]).toFormat .s16le).bytes ==
      [0x00, 0x80, 0x00, 0xff, 0x00, 0x00, 0x00, 0x7f]))
  fails := fails + (← expect "s16le → u8 keeps the top byte"
    ((encoded monoS16 [-32768, -1, 0, 255, 256, 32767]).map
      (fun p => nats (p.toFormat .u8).bytes) == some [0, 127, 128, 128, 129, 255]))
  fails := fails + (← expect "s16le → u8 → s16le rounds down to a multiple of 256"
    ((encoded monoS16 [-32768, -1, 0, 255, 256, 32767]).map
      (fun p => ((p.toFormat .u8).toFormat .s16le).samples) ==
        some [-32768, -256, 0, 0, 256, 32512]))
  fails := fails + (← expect "toFormat keeps rate and layout"
    (((mk stereoU8 [1, 2]).toFormat .s16le).spec == mkSpec 22050 true true))
  -- Mono to stereo.
  fails := fails + (← expect "mono → stereo copies each sample to left and right"
    ((encoded monoS16 [1, -2]).map (fun p => nats (p.toChannels .stereo).bytes) ==
      some [0x01, 0x00, 0x01, 0x00, 0xfe, 0xff, 0xfe, 0xff]))
  fails := fails + (← expect "mono → stereo in u8"
    (nats ((mk monoU8 [0, 200]).toChannels .stereo).bytes == [0, 0, 200, 200]))
  -- Stereo to mono: the floor of the average.
  fails := fails + (← expect "stereo → mono rounds the average down, also below zero"
    ((encoded stereoS16 [3, 4, -3, -4, -1, 0, 1, 2, 5, 5]).map
      (fun p => (p.toChannels .mono).samples) == some [3, -4, -1, 1, 5]))
  fails := fails + (← expect "stereo → mono at the extremes needs no saturation"
    ((encoded stereoS16 [32767, 32767, -32768, -32768, 32767, -32768, -32768, 32767]).map
      (fun p => (p.toChannels .mono).samples) == some [32767, -32768, -1, -1]))
  fails := fails + (← expect "mixDown is the floor of the average"
    (mixDown 3 4 == 3 && mixDown (-3) (-4) == -4 && mixDown (-1) 0 == -1 && mixDown 7 7 == 7 &&
      mixDown 32767 (-32768) == -1 && mixDown 4 3 == 3 && mixDown 0 0 == 0))
  fails := fails + (← expect "stereo → mono in u8 keeps the top byte of the average"
    (nats ((mk stereoU8 [0, 255, 128, 129, 130, 132, 255, 255]).toChannels .mono).bytes ==
      [127, 128, 131, 255]))
  -- A full conversion quantises once, at the end.
  fails := fails + (← expect "stereo u8 → mono s16le keeps the half step of the average"
    (((mk stereoU8 [128, 129]).convert .mono .s16le).samples == [128]))
  fails := fails + (← expect "stereo s16le → mono u8 averages at full precision first"
    ((encoded stereoS16 [255, 257]).map (fun p => (p.convert .mono .u8).samples) == some [256]))
  fails := fails + (← expect "mono u8 → stereo s16le"
    (convBytes .stereo .s16le (mk monoU8 [129]) == [0x00, 0x01, 0x00, 0x01]))
  -- The same format, the empty buffer, silence.
  fails := fails + (← expect "conversion to the same format is the identity, for every shape"
    (shapes.all fun (st, s16) =>
      let p := mk (mkSpec 48000 st s16) [1, 2, 3, 4, 250, 251, 252, 253]
      p.convert p.spec.channels p.spec.format == p))
  fails := fails + (← expect "the empty buffer converts to the empty buffer, for every target"
    (targets.all fun (ch, fmt) =>
      (Pcm.empty stereoS16).convert ch fmt ==
        Pcm.empty { rate := 48000, channels := ch, format := fmt }))
  fails := fails + (← expect "s16le silence converts to u8 silence (byte 128)"
    (convBytes .mono .u8 (Pcm.silence stereoS16 3) == [128, 128, 128]))
  fails := fails + (← expect "u8 silence converts to s16le silence (zero bytes)"
    (convBytes .stereo .s16le (Pcm.silence monoU8 2) == [0, 0, 0, 0, 0, 0, 0, 0]))
  fails := fails + (← expect "conversion keeps the frame count, for every target"
    (targets.all fun (ch, fmt) =>
      ((mk stereoS16 (List.replicate 20 7)).convert ch fmt).frames == 5))
  return fails

/-- The PCM conversion suite. -/
def suite : Suite where
  name := "audio.convert"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Convert

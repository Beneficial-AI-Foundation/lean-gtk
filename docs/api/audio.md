<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Sound

A program asks for sound with values of `Audio.Request`, which it sends through an effect of its
own. [sound.md](../sound.md) is the guide.

[All pages](README.md)

## LeanGtk.Audio.Format

Defined in [LeanGtk/Audio/Format.lean](../../LeanGtk/Audio/Format.lean).

### `Audio.SampleFormat`

```lean
inductive Audio.SampleFormat : Type
```

How one sample is stored in a byte stream (Plan.md §5.10). Inside the toolkit a sample
is an `Int` in `[−32768, 32767]` whatever the format (Plan.md §3.5).

- `.u8` — Unsigned 8-bit: one byte, silence is 128.
- `.s16le` — Signed 16-bit, little-endian: two bytes, silence is 0.

### `Audio.Channels`

```lean
inductive Audio.Channels : Type
```

The channel layout of a stream (Plan.md §5.10). Stereo frames are interleaved: left,
then right.

- `.mono` — One channel.
- `.stereo` — Two channels: left, then right.

### `Audio.Spec`

```lean
structure Audio.Spec : Type
```

Frames per second, channel layout and sample encoding of one stream (Plan.md §5.10).
The defaults are 48 000 Hz, stereo, signed 16-bit. Any `Nat` is a rate here; `Spec.check`
accepts the rates in scope and `Spec.Valid` names them.

- `rate : Nat := 48000` — Frames per second.
- `channels : Audio.Channels := Audio.Channels.stereo` — The channel layout.
- `format : Audio.SampleFormat := Audio.SampleFormat.s16le` — The sample encoding.

## LeanGtk.Audio.Request

Defined in [LeanGtk/Audio/Request.lean](../../LeanGtk/Audio/Request.lean).

### `Audio.StreamId`

```lean
abbrev Audio.StreamId : Type := Nat
```

The app's own name for a stream (Plan.md §5.10).

### `Audio.StreamConfig`

```lean
structure Audio.StreamConfig : Type
```

How a stream is buffered (Plan.md §5.10). Durations are nanoseconds.

- `latency : Nat := 80000000` — The latency target of the device's buffer: 80 ms.
- `maxQueue : Nat := 250000000` — The most sound the stream's own queue holds: 250 ms.
- `overflow : Audio.Overflow := Audio.Overflow.flush` — What happens to a write that would exceed `maxQueue`.

### `Audio.Request`

```lean
inductive Audio.Request : Type
```

Everything an app can ask of the sound session (Plan.md §5.10). The set is closed, and
nothing in it records (M-9).

- `.start (id : Audio.StreamId) (spec : Audio.Spec) (cfg : Audio.StreamConfig := { })` — Open a stream for frames of the format `spec`. Answered with a `Status`.
- `.write (id : Audio.StreamId) (pcm : ByteArray)` — Queue interleaved bytes, a whole number of frames of the stream's format.
- `.pause (id : Audio.StreamId) (paused : Bool)` — Hold the stream (`true`) or let it go on (`false`). What is queued stays queued.
- `.flush (id : Audio.StreamId)` — Drop what is queued.
- `.gain (id : Audio.StreamId) (q16 : Nat)` — Set the gain in units of 1/65536; 65536 is unity.
- `.query (id : Audio.StreamId)` — Ask for the `Status`.
- `.stop (id : Audio.StreamId) (drain : Bool := true)` — End the stream: after playing what is queued (`drain = true`), or at once. Answered with a `Status`.

### `Audio.StreamState`

```lean
inductive Audio.StreamState : Type
```

Where a stream is in its life (Plan.md §5.10).

- `.closed` — Not open: never started, stopped, or drained.
- `.starting` — Open, but the device has not started yet.
- `.playing` — The device takes frames. A stream that drains is still playing.
- `.paused` — Held by the app.
- `.failed (reason : String)` — The device failed for this reason. The stream goes on against a silent device.

### `Audio.Status`

```lean
structure Audio.Status : Type
```

The answer to `start`, `query` and `stop` (Plan.md §5.10). The counters are in frames
since the stream was opened, except `underruns`, which counts events. For the status of a
stream, `accepted = delivered + queued + dropped` (M-5). The default is the status of a
stream that was never opened.

- `state : Audio.StreamState := Audio.StreamState.closed` — The state of the stream.
- `accepted : Nat := 0` — Frames taken from the app, including those dropped later.
- `delivered : Nat := 0` — Frames handed to the device; silence put in for missing frames is not counted.
- `queued : Nat := 0` — Frames waiting now.
- `dropped : Nat := 0` — Frames lost, by overflow, by `flush` or by a stop without a drain.
- `underruns : Nat := 0` — Times the device ran out of sound while the app was expected to supply it.

## LeanGtk.App.Audio

Defined in [LeanGtk/App/Audio.lean](../../LeanGtk/App/Audio.lean).

### `Audio.Player`

```lean
structure Audio.Player (ε : Type) : Type
```

One sound stream as an app sees it: how its requests become effects of the app, its id,
its format and its buffering.

- `effect : Audio.Request → ε` — The constructor of the app's effect type that carries sound requests.
- `id : Audio.StreamId := 0` — The stream. Two players of one app need different ids.
- `spec : Audio.Spec := { }` — The format of the bytes given to `write`.
- `cfg : Audio.StreamConfig := { }` — Latency target, cap of the queue and overflow policy.

### `Audio.Player.start`

```lean
def Audio.Player.start {μ ε : Type} (p : Audio.Player ε) : Cmd μ ε
```

Open the stream. Answered with a `Status`.

### `Audio.Player.write`

```lean
def Audio.Player.write {μ ε : Type} (p : Audio.Player ε) (pcm : ByteArray) : Cmd μ ε
```

Queue interleaved bytes: a whole number of frames in the format `p.spec`.

### `Audio.Player.pause`

```lean
def Audio.Player.pause {μ ε : Type} (p : Audio.Player ε) (paused : Bool := true) : Cmd μ ε
```

Hold the stream, or let it go on with `false`. What is queued stays queued.

### `Audio.Player.resume`

```lean
def Audio.Player.resume {μ ε : Type} (p : Audio.Player ε) : Cmd μ ε
```

Let a held stream go on.

### `Audio.Player.flush`

```lean
def Audio.Player.flush {μ ε : Type} (p : Audio.Player ε) : Cmd μ ε
```

Drop what is queued, for example when a game is reset.

### `Audio.Player.gain`

```lean
def Audio.Player.gain {μ ε : Type} (p : Audio.Player ε) (q16 : Nat) : Cmd μ ε
```

Set the gain in units of 1/65536: 65536 is unity and 0 is silence.

### `Audio.Player.volume`

```lean
def Audio.Player.volume {μ ε : Type} (p : Audio.Player ε) (percent : Nat) : Cmd μ ε
```

Set the volume in percent of the original sound, at most 100.

### `Audio.Player.query`

```lean
def Audio.Player.query {μ ε : Type} (p : Audio.Player ε) : Cmd μ ε
```

Ask for the `Status`.

### `Audio.Player.stop`

```lean
def Audio.Player.stop {μ ε : Type} (p : Audio.Player ε) (drain : Bool := true) : Cmd μ ε
```

End the stream: after what is queued has been played, or at once with `false`. Answered
with a `Status`.

### `Audio.reply`

```lean
def Audio.reply {μ : Type} (message : Audio.Status → μ) : EffectId → Audio.Status → Option μ
```

A `Program.onEffect` for a program whose only answers are those of the sound session:
each `Status` becomes a message.

### `Audio.Status.failure?`

```lean
def Audio.Status.failure? (s : Audio.Status) : Option String
```

Why the stream failed, if it did. A failed stream goes on in silence, so an app may show
the reason and need do nothing else.

### `Audio.route`

```lean
def Audio.route {m : Type → Type} [Functor m] {ε ρ : Type}
    (request? : ε → Option Audio.Request) (answer : Audio.Status → ρ)
    (sound : Audio.Request → m (Option Audio.Status)) (app : ε → m (Option ρ)) (effect : ε)
    : m (Option ρ)
```

An effect handler made of two: `sound` gets the requests that `request?` finds, and `app`
gets every other effect. `answer` puts a `Status` into the app's type of answers.

### `Audio.silent`

```lean
def Audio.silent {m : Type → Type} [Pure m] : Audio.Request → m (Option Audio.Status)
```

The sound handler of a program without sound. Every request is acknowledged and none is
answered. It needs no sound session, so none is opened (C-0).

### `Audio.requests`

```lean
def Audio.requests {μ ε : Type} (request? : ε → Option Audio.Request) (cmds : List (Cmd μ ε))
    : List Audio.Request
```

The sound requests among commands, in order.

## LeanGtk.Audio.Pcm

Defined in [LeanGtk/Audio/Pcm.lean](../../LeanGtk/Audio/Pcm.lean).

### `Audio.Pcm`

```lean
structure Audio.Pcm : Type
```

A PCM buffer of whole frames: the stream format, the interleaved bytes as an app writes
them (frame by frame; in a stereo frame left, then right; in a signed 16-bit sample low byte,
then high byte), and the proof that the bytes are a whole number of frames. The rate is part
of the format, although no byte depends on it (see the module doc).

- `spec : Audio.Spec` — Rate, channel layout and sample encoding.
- `bytes : ByteArray` — The interleaved bytes.
- `whole : spec.WholeFrames bytes.size` — The bytes are a whole number of frames.

### `Audio.Pcm.append`

```lean
def Audio.Pcm.append (p q : Audio.Pcm) (h : q.spec = p.spec) : Audio.Pcm
```

`p` followed by `q`. Both must have the same format, rate included.

### `Audio.Pcm.silence`

```lean
def Audio.Pcm.silence (s : Audio.Spec) (n : Nat) : Audio.Pcm
```

`n` frames of silence: byte 128 throughout for `u8`, zero bytes for `s16le`.

### `Audio.Pcm.ofSamples`

```lean
def Audio.Pcm.ofSamples (s : Audio.Spec) (xs : List Int) (h : xs.length % s.channels.count = 0)
    : Audio.Pcm
```

The buffer that holds the given values, encoded in order (frame by frame, channel by
channel). The list must be a whole number of frames; each value is saturated and, for `u8`,
loses its low byte (`samples_ofSamples`).

## LeanGtk.Audio.Clip

Defined in [LeanGtk/Audio/Clip.lean](../../LeanGtk/Audio/Clip.lean).

### `Audio.Clip`

```lean
structure Audio.Clip (lim : Limits) : Type
```

A finished sound in memory, within the limits.

- `pcm : Audio.Pcm` — The sound.
- `valid : Audio.Spec.Valid lim pcm.spec` — Its format is in scope.
- `size_le : pcm.bytes.size ≤ lim.audioClip` — Its bytes are within the limit for clips.

### `Audio.Clip.frames`

```lean
def Audio.Clip.frames {lim : Limits} (c : Audio.Clip lim) : Nat
```

The frames in the clip.

### `Audio.Clip.ofPcm`

```lean
def Audio.Clip.ofPcm (lim : Limits) (p : Audio.Pcm) : Result (Audio.Clip lim)
```

A buffer as a clip, unchanged. Refused: a format out of scope (as in `Spec.check`) and
more bytes than `lim.audioClip`.

### `Audio.Clip.ofWav`

```lean
def Audio.Clip.ofWav (lim : Limits) (b : ByteArray) : Result (Audio.Clip lim)
```

The sound of a WAV file, from its bytes. The bytes are untrusted: anything but a
well-formed file within the limits is an error.

### `Audio.Clip.ofSamples`

```lean
def Audio.Clip.ofSamples (lim : Limits) (s : Audio.Spec) (xs : List Int) : Result (Audio.Clip lim)
```

A clip from samples in stream order: frame by frame, channel by channel. Each value is
saturated and encoded in the format of `s`. Refused before anything is built: a format out
of scope, a size above `lim.audioClip`, and samples that end inside a frame.

## LeanGtk.Audio.Voices

Defined in [LeanGtk/Audio/Voices.lean](../../LeanGtk/Audio/Voices.lean).

### `Audio.VoiceId`

```lean
structure Audio.VoiceId : Type
```

The handle of a voice, given by `Voices.play`. It belongs to the pool that gave it, and
that pool never gives it again.

- `id : Nat` — The number of the voice.

### `Audio.PlayConfig`

```lean
structure Audio.PlayConfig : Type
```

How a clip is played.

- `gain : Nat := Audio.unityGain` — The gain in units of 1/65536; 65536 is unity. At most `maxVoiceGain`.
- `speed : Audio.Ratio := { num := 1, den := 1, num_pos := ⋯, den_pos := ⋯ }` — How fast the clip is read: 2/1 is twice as fast and an octave higher.
- `looping : Bool := false` — Start again at the end of the clip, without a gap, until stopped?

### `Audio.Voices`

```lean
structure Audio.Voices (lim : Limits) (s : Audio.Spec) : Type
```

A pool of voices that gives sound of the format `s`. Its bounds are part of the type.

- `list : List (Audio.Voice s)` — The voices, oldest first.
- `next : Nat` — The number of the next voice.
- `spec_ok : Audio.Spec.Valid lim s` — The format is in scope.
- `good : ∀ (v : Audio.Voice s), v ∈ list → Audio.Voice.Good lim v` — Every voice is within its bounds.
- `length_le : list.length ≤ lim.audioVoices` — The number of voices is within the limit.
- `sorted : List.Pairwise (fun v w => v.id < w.id) list` — The numbers go up, so no two voices have the same.
- `id_lt : ∀ (v : Audio.Voice s), v ∈ list → v.id < next` — Every number was given out before.

### `Audio.Voices.create`

```lean
def Audio.Voices.create (lim : Limits) (s : Audio.Spec) : Result (Audio.Voices lim s)
```

An empty pool that gives sound of the format `s`; a format out of scope is refused as in
`Spec.check`.

### `Audio.Voices.count`

```lean
def Audio.Voices.count {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s) : Nat
```

The number of voices in the pool.

### `Audio.Voices.isPlaying`

```lean
def Audio.Voices.isPlaying {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s)
    (h : Audio.VoiceId) : Bool
```

Is the voice still in the pool? A voice leaves when it is stopped, or at the end of the
`render` that gave its last frame.

### `Audio.Voices.play`

```lean
def Audio.Voices.play {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s)
    (c : Audio.Clip lim) (cfg : Audio.PlayConfig := { }) : Result
    (Audio.VoiceId × Audio.Voices lim s)
```

Start a clip and return the handle of its voice. The voice sounds from the next rendered
frame on. Refused, with the pool unchanged: a voice more than `lim.audioVoices`
(`Error.limitExceeded .audioVoices`; no voice is stolen), a gain above `maxVoiceGain`, and a
ratio outside `StepInRange`.

### `Audio.Voices.stop`

```lean
def Audio.Voices.stop {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s)
    (h : Audio.VoiceId) : Audio.Voices lim s
```

Take a voice out of the pool: it is silent from the next rendered frame on. A handle that
is not in the pool changes nothing.

### `Audio.Voices.stopAll`

```lean
def Audio.Voices.stopAll {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s) : Audio.Voices lim s
```

Take every voice out of the pool.

### `Audio.Voices.setGain`

```lean
def Audio.Voices.setGain {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s)
    (h : Audio.VoiceId) (gain : Nat) : Result (Audio.Voices lim s)
```

Set the gain of a voice, from the next rendered frame on. A gain above `maxVoiceGain` is
refused. A handle that is not in the pool changes nothing.

### `Audio.Voices.setLooping`

```lean
def Audio.Voices.setLooping {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s)
    (h : Audio.VoiceId) (looping : Bool) : Audio.Voices lim s
```

Set whether a voice starts again at the end of its clip. A voice that stops looping plays
the pass it has begun to its end; a pass has begun when its first frame was read, up to one
frame of the clip before it is heard in full. A handle that is not in the pool changes
nothing.

### `Audio.Voices.render`

```lean
def Audio.Voices.render {lim : Limits} {s : Audio.Spec} (p : Audio.Voices lim s) (n : Nat)
    : Result (Audio.Pcm × Audio.Voices lim s)
```

The next `n` frames of the pool, exactly `n` in the format `s`, and the pool after them.
All voices are mixed once with their gains; where no voice sounds there is silence. More than
`lim.audioQueue` frames are refused, before any work. Each voice reads at most
`maxStep · n` frames of its clip (`Voice.reads_le`).

## LeanGtk.Driver.AudioSession

Defined in [LeanGtk/Driver/AudioSession.lean](../../LeanGtk/Driver/AudioSession.lean).

### `Driver.Audio.Session`

```lean
structure Driver.Audio.Session : Type
```

An open sound session. Valid inside the scope that gave it; afterwards requests are refused.

- `handle : Audio.Request → IO (Option Audio.Status)` — Hand over one request, in order. Never waits for the server and never fails because of it. Gives the status for `start`, `query` and `stop`, and `none` for the others and after the scope. Fits the `effect` of `Driver.run`.

### `Driver.Audio.Config`

```lean
structure Driver.Audio.Config : Type
```

Names and limits of a session.

- `applicationName : String` — Shown by the user's mixer.
- `streamName : String := "sound"` — The name of each stream there.
- `limits : Limits := Limits.default` — The bounds of `Core/Limits.lean`.
- `log : String → IO Unit := fun x => pure ()` — Hears why the server is not used, and other errors. Runs on the worker: it must not wait. What it throws is ignored.

## LeanGtk.Driver.Audio

Defined in [LeanGtk/Driver/Audio.lean](../../LeanGtk/Driver/Audio.lean).

### `Driver.Audio.withSession`

```lean
def Driver.Audio.withSession {α : Type} (cfg : Driver.Audio.Config)
    (use : Driver.Audio.Session → IO α) : IO α
```

Open a sound session for the time of `use`. Reads five environment variables and, once, the
cookie files they name; connects when the first stream starts. Without a server the sound is
silent. Throws before `use` runs if a name in `cfg` is not valid. On Windows it reads none of these,
and the sound goes to the default device (`Driver.WinAudio`).

## LeanGtk.Driver.MacAudio

Defined in [LeanGtk/Driver/MacAudio.lean](../../LeanGtk/Driver/MacAudio.lean).

### `Driver.MacAudio.withSession`

```lean
def Driver.MacAudio.withSession {α : Type} (cfg : Driver.Audio.Config)
    (use : Driver.Audio.Session → IO α) : IO α
```

Open a sound session for the time of `use`: `Driver.Audio.withSession` for macOS. Opens the
default output device when the first stream starts. A stream that the device refuses is silent.
Throws before `use` runs if a name in `cfg` is not one that Linux takes; macOS shows neither.

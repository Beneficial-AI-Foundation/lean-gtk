# Sound for lean-gtk — implementation plan

**Status:** agreed on 2026-12-22 with the defaults of section 13, except for the position
(decision 2): the phase is delivered on its own branch, `phase-20-sound`, cut from `main`,
with its own pull request. The edits of section 11 are applied on that branch. No task of
section 10 has run yet.

**Based on:** written against branch `phase-16-fast-kernels` at `2a40f91` (wave 102) and
nes-lean at `1ec816d`, then checked against `main` at `d7a0124` (phases 0–15 merged), where
the branch starts. `Plan.md` and `CLAUDE.md` are the same on both. Every file a task edits
exists on `main`, except the reviewed-additions list of the API check (task 20.20).

**Answers:** the open question in Plan.md §10 and item 1 under "Blocked / questions for the
human" in the ledger: *"Audio: stay out (default), or add a sibling PCM output module for
nes-lean?"*

Contents: 1 Summary · 2 Scope · 3 What was checked · 4 Architecture · 5 API · 6 Properties ·
7 Linux · 8 macOS · 9 Testing · 10 Phase and tasks · 11 Edits to apply · 12 Risks ·
13 Decisions

---

## 1. Summary

1. **Sound becomes a sibling module, as §10 anticipated.** `Runtime.step`, `HostOutput`,
   `Cmd`, `Sub` and `Backend.Interface` do not change. An app asks for sound with values of
   a closed type `Audio.Request`, carried in its own effect type through the existing
   `Cmd.app` hook (R-NES-7). The host hands them to an audio session.
2. **The sound pipeline is a second pure state machine.** Queue, gain, mixing, resampling,
   format conversion and WAV decoding are total functions in a new layer `LeanGtk/Audio/`,
   with integer arithmetic only. PCM output is bit-identical on every platform.
3. **On Linux the sound-server client is written in Lean at the wire level**, like the X11,
   Wayland and D-Bus clients (decision 2 of §10). It speaks the PulseAudio native protocol
   over the Unix socket. That one protocol reaches PulseAudio, PipeWire (through
   `pipewire-pulse`) and WSLg. No system library is linked. The C shim grows by one
   function.
4. **On macOS a small C shim wraps AudioToolbox**, the way the AppKit shim wraps windows.
5. **Proved properties**, a new family M-1…M-11: exact formats and time, mixing that never
   wraps, exact resampling, bounded queues that account for every frame, a total and bounded
   codec, credit-safe protocol discipline, "what is sent is what was queued", and a closed
   footprint with no way to record.
6. **It is tested end to end in the sandbox.** A private PulseAudio or PipeWire server
   plays into a pipe sink and the test reads back exactly the bytes it sent. This plan was
   checked that way (section 3).
7. **Delivery:** a new **Phase 20 — Sound** with 24 tasks, on its own branch cut from `main`
   with its own pull request; Release becomes phase 21.

---

## 2. Scope

| In (phase 20) | Later (Tier 2) | Out |
|---|---|---|
| PCM output streams: open, write, pause, flush, gain, status, close | Compressed formats (FLAC, Ogg, MP3) | Recording and any other capture |
| Formats: unsigned 8-bit and signed 16-bit little-endian; mono and stereo; 8 000–192 000 Hz | Device enumeration and selection | Video and media playback (already out in §1.3) |
| Gain, fades, mixing, resampling, channel conversion | Dynamic rate control for emulators | MIDI and synthesis |
| WAV decoding (untrusted input) and encoding | Windows (WASAPI), with the Windows backend | Spatial audio |
| Clips and a bounded pool of voices | Sound from widgets (clicks, the error bell) | ALSA direct, JACK, PipeWire native |
| Linux through the sound server; macOS through AudioToolbox; a null device everywhere | System bell (`Bell` request on X11, `NSBeep`) | |

The first consumer decides the minimum. nes-lean today opens one stream of signed 16-bit
mono at 44 100 Hz through SDL3, queues each frame's samples as they are produced, and clears
the queue when it holds more than 250 ms (`SRC/LEAN/CODE/Play/app.c`). Three requests cover
it: `start`, `write` and a queue cap with the `flush` policy.

---

## 3. What was checked for this plan

Everything below ran in the development sandbox on 2026-12-22. The scripts are in
[docs/probes/sound/](probes/sound/) and [docs/probes/SoundApi.lean](probes/SoundApi.lean).
Nothing was installed: the servers ran from packages extracted with `dpkg -x`.

| Question | Result |
|---|---|
| Can a client with libc sockets only (no libpulse, no shared memory, no descriptor passing) play sound? | Yes. A standard-library Python client of about 250 lines authenticated, created a stream, wrote PCM against the server's flow control, drained and closed, on **PulseAudio 17.0** and on **pipewire-pulse 1.4.2**. |
| Is delivery byte-exact? | Yes on both. One second of a known pattern, written to a pipe sink, came back identical, with pure silence before and after. It needs the stream's rate to equal the sink's rate (PulseAudio) or the graph rate (PipeWire, 48 000 by default) and unity volume. |
| Which protocol version? | Version 13 works on both; both servers report 35. Version 13 has the property list and the `STARTED` and `UNDERFLOW` messages and needs no format negotiation. |
| Does authentication work without the cookie file? | Not reliably. pipewire-pulse ignores the cookie. PulseAudio accepts a same-user client by socket credentials, but **1 of 614 attempts was denied** while the server was busy: its log shows `Got credentials: uid=65534 … success=0`. The kernel attaches credentials only once the server has enabled them on the accepted socket, and a fast client can send first. With the real cookie no attempt failed. |
| Do pause, flush, latency query and close behave the same? | Yes. After a flush the write index equals the read index on both. A request for a closed stream gives error 5 on both. |
| Is there a sound device in the sandbox? | No `/dev/snd`. A private server with a null or pipe sink needs none. |
| Do the servers install? | `pipewire`, `pipewire-pulse` and `wireplumber` install cleanly (12 to 15 new packages, no upgrades). `apt-get install pulseaudio` fails: the installed `libpulse0` (`17.0+dfsg1-2+dhi0`) is older than the one the repository's `pulseaudio` wants. Extracting the packages works. |
| Does the API sketch elaborate, and does the proof style work without Mathlib? | Yes, on Lean 4.36.0. `SoundApi.lean` checks the request types and the emulator example, and proves samples of M-1, M-2, M-3 and M-5 with `omega` and `simp`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only. |

Observed message numbers: 0 error, 2 reply, 3 create playback stream, 4 delete, 8 auth,
9 set client name, 12 drain, 14 latency, 41 cork, 42 flush, 61 request, 63 underflow,
86 started. Numbers 62 (overflow), 64 (killed), 76 (suspended) and 78 (moved) are from
memory of the PulseAudio headers and were not observed; task 20.11 confirms them.

Not checked: macOS (no machine), a real sound card, long-running pacing against a real
frame clock, PulseAudio versions other than 17.0.

---

## 4. Architecture

### 4.1 Data flow

```
 update ─► Cmd.app (.audio r) ─► HostOutput.effects ─► the host's effect handler
                                                        │ main thread, never blocks
                                                        ▼
                                  Audio.Session.step (pure, total)  ◄── clock readings
                            queue ─► gain ─► convert ─► frames for the device
                                                        │
                ┌───────────────────────────────────────┼─────────────────────────────┐
                ▼                                       ▼                             ▼
  Pulse.Stream / Pulse.Client (pure)          macOS ring buffer (C)        Null / Capture (pure)
  bytes ⇄ worker thread ⇄ Unix socket         AudioToolbox callback        tests, CI, fallback
```

`start`, `query` and `stop` are answered with the stream's `Status`, which comes back
through `effectDone` and `Program.onEffect`. It is part of the input trace, so a replay
needs no sound device. `write` and the other requests are only acknowledged: a playing
stream costs the app no extra message per frame. A failure is reported once, in the answer
to the next request.

### 4.2 Layers

```
  Audio/           formats, exact time, PCM, gain, mix, resample, WAV, queue, stream, voices
  Backend/Pulse/   sound-server wire client: frames, tagged values, commands, handshake,
                   stream, session loop over abstract operations
  Backend/Audio/   Null and Capture devices; the pure side of the macOS path
  App/Audio.lean   helpers for embedding requests in an app's effect type
 ───────────────────────── everything above is pure and total ─────────────────────────
  Driver/Audio.lean      opens the session, reads the cookie, runs the worker thread
  c/lgtk_posix_common.h  + one function (a socket pair to wake the worker)
  c/macos/lgtk_audio.c   AudioToolbox output queue and a ring buffer
```

`Audio/` imports only `Core/`. It gets rank 1 in `scripts/hygiene.py`, next to `Graphics/`.

### 4.3 Why not a built-in command

A `Cmd.audio` constructor would have to be routed by four backends (headless, X11, Wayland,
macOS) and by `Embed`, and would change types frozen as 0.9. Sound does not depend on the
display. Keeping it in `ε` costs the app one constructor (`| audio (r : Audio.Request)`),
keeps C-2 intact (the app can still prove which effects it emits) and lets a host with its
own effect system interpret sound itself (R-PDF-10).

### 4.4 Threads

The host runs effects in line, in command order (`Backend.Jobs.Ops.effect`). The handler
therefore must not block, and something else must talk to the server between effects:
credits arrive every 20 to 40 ms, and a clip longer than the server's buffer needs more
than one write.

* **Linux:** one worker thread per session. It blocks in the existing two-descriptor poll
  on the sound socket and on one end of a socket pair. The handler changes the pure state
  under a mutex and writes one byte to the other end. The worker is `recv → step → send →
  wait`, the same shape as the display loop. With no stream open it waits without a
  timeout: zero wake-ups (M-10).
* **macOS:** AudioToolbox calls back on its own thread. The callback only copies frames
  from the ring buffer and writes silence when it is empty. The same worker as on Linux
  refills the ring and looks at its status while something plays (changed during the work: see
  the ledger's Decisions, task 20.19).
* **Embedding and tests:** the session loop is written over abstract operations
  (`Ops m`), as `XHost` is. A host or a test can drive it step by step with no thread.

The host loops are not touched. `lgtk_poll` waits on at most two descriptors (display and
bus); a third would mean changing the X11, Wayland and macOS loops for something that is
independent of all three.

### 4.5 Trust boundary (additions to Plan.md §3.4)

| Trusted (not proved) | Size | Mitigation |
|---|---|---|
| `LeanGtk/Driver/Audio.lean` | ≤ 150 lines | moves bytes, holds one mutex; the capability scan lists exactly what it may call |
| `c/lgtk_posix_common.h`: `lgtk_pair` | ≈ 15 lines, libc only | covered by `Tests/Backend/Posix.c` and the sanitiser build |
| `c/macos/lgtk_audio.c` | ≤ 300 lines | no parsing, no policy; status crosses as a flat struct and is validated in Lean; ABI replay test on Linux |
| The sound server | — | **untrusted peer**: every byte goes through total, bounded decoders (M-6, M-7) |

C-0 changes only for an app that opens an audio session: one more local connection, and one
bounded read of the cookie file named at start-up. `App.run` and `Driver.run` without a
session open nothing new.

### 4.6 Failure is silence, never an error for the app

No server, a refused connection, a protocol error, a killed stream: the session switches to
the null device, which consumes frames at the nominal rate against the clock, and records
the reason. The app's queue keeps draining and its logic does not change.

---

## 5. API

Checked in [docs/probes/SoundApi.lean](probes/SoundApi.lean).

```lean
namespace LeanGtk.Audio

structure Spec where
  rate     : Nat          := 48000        -- frames per second
  channels : Channels     := .stereo      -- .mono | .stereo
  format   : SampleFormat := .s16le       -- .u8 | .s16le

structure StreamConfig where
  latency  : Duration := 80000000         -- target, 80 ms
  maxQueue : Duration := 250000000        -- cap of the local queue
  overflow : Overflow := .flush           -- .dropNewest | .dropOldest | .flush

inductive Request where                   -- closed; nothing here records
  | start (id : StreamId) (spec : Spec) (cfg : StreamConfig := {})
  | write (id : StreamId) (pcm : ByteArray)      -- interleaved, whole frames
  | pause (id : StreamId) (paused : Bool)
  | flush (id : StreamId)
  | gain  (id : StreamId) (q16 : Nat)            -- 65536 is unity
  | query (id : StreamId)
  | stop  (id : StreamId) (drain : Bool := true)

structure Status where                    -- the answer to start, query and stop
  state     : StreamState                 -- closed | starting | playing | paused | failed
  accepted delivered queued dropped underruns : Nat   -- frames; M-5 relates them
```

The emulator of Plan.md §5.8 with sound:

```lean
inductive Fx | audio (r : Audio.Request)

def update : Msg → Session → Session × List (Cmd Msg Fx)
  | .frame info, s => let (s, pcm) := s.runUntil info.time; (s, [.app (.audio (.write 0 pcm))])
  | .sound st,   s => ({ s with sound := st }, [])
  | .key e,      s => (s.setPad e, [])

def program : Program Session Msg Fx Audio.Status where
  init := (…, [.app (.audio (.start 0 { rate := 44100, channels := .mono }))])
  update := update
  scene s := Window "NES" (view s)
  subscriptions _ := [.frames Msg.frame, .rawKeys Msg.key]
  onEffect _ st := some (.sound st)

def main : IO UInt32 :=
  Driver.Audio.withSession { applicationName := "nes-lean" } fun sound => do
    return (← Driver.run program cfg (effect := fun | .audio r => sound.handle r)).code
```

Clips and voices (task 20.21) sit on top: `Audio.Clip.ofWav bytes` decodes untrusted bytes;
`Voices.play clip`, `.stop`, `.loop` keep a bounded pool; each frame the app writes
`voices.render n` to a stream. Files are never opened by the toolkit: the app supplies
bytes, as with images (C-3).

Tests need no device: `LeanGtk.Test.Audio.run` feeds the requests a program emitted to the
capture device and returns the PCM, which is compared with a golden WAV.

---

## 6. Properties (new §4 family: M — sound)

Notation: a *frame* is one sample per channel. `Lim` is the active `Limits`.

| ID | Property | Kind |
|---|---|---|
| M-1 | **Formats and time are exact.** `bytes = frames · channels · width`. Decoding then encoding a sample is the identity for each format. Widening a format and narrowing back is the identity; mono → stereo → mono is the identity. Frames due for a duration carry their remainder, so any split of an interval gives the same frames and the same remainder: no drift. | P |
| M-2 | **Gain and mixing never wrap.** A mix is the exact sum of its voices saturated once to `[−32768, 32767]`, so it does not depend on their order. The empty mix is silence; one voice in range is itself. Gain 65536 is the identity bit for bit; gain 0 is silence; a gain of at most unity keeps every sample in range. A fade is monotone and reaches its target exactly at its last frame. | P |
| M-3 | **Resampling is exact in count and bounded in value.** `n` input frames at ratio `p/q` give `⌊(phase + n·p)/q⌋` output frames; resampling a stream in chunks equals resampling it whole. Each output sample is an average or an interpolation whose non-negative weights sum to exactly one, so it lies between the smallest and largest input it reads. Ratio 1 is the identity; a constant input gives a constant output. | P |
| M-4 | **Sound files are untrusted.** WAV decoding is total and bounded: every offset and size is checked, unknown chunks are skipped, at most `Lim.audioClip` bytes are accepted. A hostile file gives an error or a clip whose data length is a whole number of frames. `decode (encode clip) = clip`. | P; 10⁵ mutated files: T |
| M-5 | **Queues are bounded and account for every frame.** In every reachable state `accepted = delivered + queued + dropped` and `queued ≤` the stream's cap `≤ Lim.audioQueue`. Delivered frames are accepted frames in order, none twice; with no drop they are a prefix. Overflow follows the stream's stated policy and is counted. When a device that must be fed asks for more than is queued, the rest is exact silence and one underrun is counted. | P |
| M-6 | **The sound-server codec is total and bounded** (B-1) **and well formed** (B-2): decoders never read past their input, consume at least one byte on success, and accept at most `Lim.audioReply` bytes per frame; each encoded frame's length field equals its payload; `decodeRequest (encode r) = r` against our own model decoder. | P |
| M-7 | **Protocol discipline.** (a) Each reply is attributed to the request with its tag; tags of outstanding requests are distinct and their number is bounded. (b) **Credit:** the bytes written to a stream never exceed the bytes the server asked for, and every write is a whole number of frames. (c) **Lifetime:** nothing is sent for a stream before its creation reply or after its deletion or kill. (d) Every server message, including unknown commands and malformed values, gives a new state or a protocol error. | P |
| M-8 | **What is sent is what was queued.** The audio bytes sent on a stream are exactly the encoding of the frames delivered from its queue after gain and conversion, in order. | P for the pure path; against real servers: T |
| M-9 | **Closed footprint.** The request type has no constructor that opens a record stream, loads a module, uploads a sample, or changes another client, a sink or a default. The session connects only to a local Unix socket named at start-up and reads only the cookie file named at start-up. Sound is produced only from frames the app wrote. | C (closed types, capability scan) |
| M-10 | **Quiescence.** With no stream open, or every stream paused and drained, the session writes no bytes and asks for no wake-up. | P; 0 wake-ups in 5 s: T |
| M-11 | **Backends agree.** The same requests and the same schedule of device demands give the same PCM bytes on the null, sound-server and macOS paths. | T (conformance); the pure pipeline is shared: C |

S-1…S-7 apply to the new layer unchanged: total, no `Float`, bounded work and size.
S-5 extends to sound: golden WAV files are byte-identical on all three platforms.

Not claimed: anything about latency, drift against the display clock, or what the listener
hears. The server and the device are outside the proofs (§4.14).

---

## 7. Linux: the sound-server client

**Transport.** The Unix socket at `$PULSE_SERVER` (only a `unix:` path or an absolute path
is accepted; TCP and server lists are refused), else `$XDG_RUNTIME_DIR/pulse/native`. The
existing `socketName` check applies (at most 107 bytes).

**Framing.** A 20-byte descriptor of five big-endian words (length, channel, offset high,
offset low, flags), then the payload. Channel `0xFFFFFFFF` marks a control packet: a
sequence of tagged values starting with command and tag. Any other channel carries raw PCM
for that stream.

**The closed command set** (protocol version 13, no shared-memory bits):

| Client sends | Purpose |
|---|---|
| auth | version and a cookie of exactly 256 bytes |
| set client name | `application.name` from the session config, validated |
| create playback stream | spec, channel map, buffer targets from `StreamConfig.latency`, unity volume, `media.name` |
| audio frames | whole frames, at most 64 KiB each, never beyond the credit |
| cork, flush, drain, latency, delete | pause, drop, finish, measure, close |

| Server sends | Handling |
|---|---|
| reply, error | matched by tag (M-7a) |
| request | adds credit for a stream (M-7b) |
| underflow, started, overflow | counted in `Status` |
| killed, suspended, moved | stream state; killed is final |
| anything else | skipped by its length, never interpreted |

**Authentication.** Read the cookie from `$PULSE_COOKIE`, else
`$XDG_CONFIG_HOME/pulse/cookie`, else `~/.config/pulse/cookie`, else `~/.pulse-cookie`;
one bounded read, used only if it is exactly 256 bytes. Otherwise send zeros, which
pipewire-pulse accepts and PulseAudio accepts by socket credentials most of the time
(section 3). On an access error with a zero cookie, reconnect once after a short wait. If
the regression test of task 20.17 still fails, sending credentials explicitly (about 20
more lines of C) needs a Decisions entry.

**Flow control.** The server's creation reply and its `request` messages grant bytes. The
stream machine sends `min(credit, queued)` rounded down to whole frames and never pads:
on an underrun the server plays silence itself. `latency` is asked only on `query`.

**Volume** is applied in Lean (M-2). The server-side volume stays with the user's mixer.

**Provenance.** No code is ported from PulseAudio or PipeWire. Command numbers and field
orders are facts of the protocol; task 20.10 writes them down in `docs/sound-protocol.md`
from the public headers and from observation, and the codec is written from that document.

---

## 8. macOS

`c/macos/lgtk_audio.c` uses an AudioToolbox output queue in integer PCM. Lean sees six
functions: open (rate, channels, ring size), write (bytes, offset → frames accepted),
status (a flat struct: queued, delivered, underruns, running), pause, flush, close. The
callback copies from the ring and zero-fills. Policy stays in Lean: the same `Audio.Stream`
machine decides what to write and when to drop.

Testing follows the AppKit shim. A portable ABI test replays the calls on Linux against a
fake of the six functions (`scripts/test-macos-driver.sh`). On the macOS runner an
**offline render** (`AudioQueueOfflineRender`) pulls a known pattern through the real
callback with no output device and compares the bytes, since hosted runners have none.
`scripts/macos-lean.sh` gains `-framework AudioToolbox`.

---

## 9. Testing

* **Unit and property tests** for every `Audio/` module, with the project's test kit.
* **Golden WAV files** under `Tests/golden/audio/`, compared byte for byte;
  `LGTK_GOLDEN_UPDATE=1` regenerates them.
* **Scripted sessions:** the Pulse client, stream and loop run against scripted operations,
  including short writes, would-block, EOF inside a frame and a server that grants nothing.
* **A private server:** `scripts/with-pulse.sh` starts PulseAudio with a pipe sink and a
  null sink in a private directory, as `with-xvfb.sh` does for X. It never uses the user's
  server. It skips cleanly when the binary is missing, and fails when `CI` is set.
* **End to end (`scripts/test-audio.sh`):** byte-exact delivery of a prebuffered clip and
  of a streamed one; the same run against pipewire-pulse when it is installed; the cookie
  path and the zero-cookie retry under a busy server; a server killed in mid-stream;
  zero wake-ups with no stream.
* **An adversarial peer** (`scripts/pulse-peer.py`): a fake server that sends malformed
  frames, oversized lengths, replies to unknown tags, zero credit, and kills streams.
* **Fuzzing:** `lake exe fuzz pulse` (mutated server streams) and `lake exe fuzz wav`.
* **Conformance (M-11):** one request script through the null, sound-server and macOS paths.
* **Measurement:** Lantern Bay for 60 s at 60.0988 Hz on the private server: underruns,
  queue depth over time, worker wake-ups per second. A bench scene S9 times the kernels.

Two facts from section 3 shape the tests. PulseAudio's pipe sink is not clocked: it renders
as fast as its reader reads, so a streaming client underruns constantly there; the exact
test prebuffers the whole clip and the streaming test uses the null sink. PipeWire
resamples to its graph rate, so its exact test runs at 48 000 Hz.

---

## 10. Phase and tasks

**Phase 20 — Sound.** Release 1.0 becomes phase 21. No task below depends on phases 16–19,
so the phase runs on its own branch, `phase-20-sound`, cut from `main` (phases 0–15), with
its own pull request. It is not stacked on the performance phases and its tasks do not enter
their waves. Merging the two lines of work is arranged by the human.

**Exit criterion:** M-1…M-8 and M-10 are proved and listed in `specs.csv`, and M-9 holds
by its closed types and the capability scan; `scripts/test-audio.sh`
plays a known pattern through a private PulseAudio pipe sink and reads back exactly those
bytes, and passes against pipewire-pulse where it is installed; 10⁵ mutated server streams
and 10⁵ mutated WAV files cause no crash and no allocation beyond the limit; Lantern Bay
plays 60 s at 60.0988 Hz on the private server with no underrun after the first second at
the default latency, or the default is amended by a Decisions entry with the measurement;
with no stream open the worker makes 0 wake-ups in 5 s; with no sound server the demo runs
silently and reports why; the macOS job passes the offline-render comparison; the
conformance suite (M-11) passes on every available path.

**Requirements in scope:** R-NES-7 (from "pass with silent stub" to "pass with sound").

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 20.1 | New layer and limits: `Audio` in `LAYER_RANK` with fixtures; `Limits` gains `audioRate`, `audioQueue`, `audioWrite`, `audioReply`, `audioClip`, `audioStreams`, `audioVoices` with their `LimitKind`s and well-formedness; layout line in CLAUDE.md | — | `scripts/hygiene.py`, `scripts/hygiene-fixtures/layer-audio-*`, `Core/Limits.lean`, `CLAUDE.md` | solo | todo |
| 20.2 | `SampleFormat`, `Channels`, `Spec` with a checked constructor; frame, byte and duration arithmetic with a carried remainder; M-1 | 20.1 | `Audio/Format.lean`, `Audio/Time.lean`, S/P `Correctness/AudioFormat` | new | todo |
| 20.3 | PCM buffers of whole frames; sample decode and encode; format and channel conversion; M-1 round trips | 20.2 | `Audio/Pcm.lean`, `Audio/Convert.lean`, S/P `Correctness/Pcm` | new | todo |
| 20.4 | Gain in 1/65536 units, fades, saturating mix; M-2 | 20.3 | `Audio/Gain.lean`, `Audio/Mix.lean`, S/P `Correctness/AudioMix` | new | todo |
| 20.5 | Streaming resampler for a rational ratio: box average down, linear interpolation up; M-3 | 20.3 | `Audio/Resample.lean`, S/P `Correctness/Resample` | new | todo |
| 20.6 | WAV decoder for untrusted bytes and canonical encoder; M-4 | 20.3 | `Audio/Wav.lean`, S/P `Stability/Wav` | new | todo |
| 20.7 | Bounded frame queue with the three overflow policies, counters and silence on underrun; M-5 | 20.3 | `Audio/Queue.lean`, S/P `Stability/AudioQueue` | new | todo |
| 20.8 | `Request`, `Status`, `StreamConfig`; the stream machine (queue, gain, conversion, device demand in credit and callback styles); a session of at most `Lim.audioStreams` streams; M-5, M-8 (pure), M-10 | 20.4, 20.7 | `Audio/Request.lean`, `Audio/Stream.lean`, `Audio/Session.lean`, S/P `Correctness/AudioDelivery` | new | todo |
| 20.9 | Null device (clocked) and capture device; `Test.Audio.run`; golden WAV files; the request script of the conformance suite | 20.6, 20.8 | `Backend/Audio/Null.lean`, `Test/Audio.lean`, `Tests/golden/audio/` | wt | todo |
| 20.10 | `docs/sound-protocol.md`; descriptor framing and tagged values; M-6 for both | 20.1 | `docs/sound-protocol.md`, `Backend/Pulse/Wire/Frame.lean`, `Backend/Pulse/Wire/Value.lean`, S/P `Stability/PulseFrame`, `Stability/PulseValue` | new | todo |
| 20.11 | The closed request type with encoders for version 13, its model decoder, and the server message decoder; M-6, M-9 | 20.10 | `Backend/Pulse/Wire/Request.lean`, `Backend/Pulse/Wire/RequestModel.lean`, `Backend/Pulse/Wire/Message.lean`, S/P `Stability/PulseCodec`, `Privacy/AudioFootprint` | new | todo |
| 20.12 | Server address and cookie as pure functions of environment values; handshake machine; tags and reply matching; M-7 (a) | 20.11 | `Backend/Pulse/Address.lean`, `Backend/Pulse/Client.lean`, S/P `Stability/PulseClient` | new | todo |
| 20.13 | Playback stream over the client: creation, credit, chunked writes, cork, flush, drain, delete, latency, and the unsolicited messages; glue to `Audio.Stream`; M-7 (b)–(d), M-8 | 20.8, 20.12 | `Backend/Pulse/Stream.lean`, S/P `Correctness/PulseStream` | new | todo |
| 20.14 | Session loop over abstract operations: what to poll, deadlines, shutdown with a drain deadline, fallback to the null device with a recorded reason; scripted-operation tests; M-10 | 20.9, 20.13 | `Backend/Pulse/Loop.lean`, S/P `Stability/PulseLoop` | new | todo |
| 20.15 | `scripts/with-pulse.sh` (private server; extraction fallback for the sandbox), the adversarial peer, the independent probe client moved from `docs/probes/sound/` | — | `scripts/with-pulse.sh`, `scripts/pulse-peer.py`, `scripts/pulse-probe.py` | wt | todo |
| 20.16 | Linux driver: `lgtk_pair` in the shim, `Socket` pair and scoped connect, the session with its mutex and worker thread, bounded cookie read; capability-scan grants and a planted fixture for the audio driver | 20.14, 20.15 | `c/lgtk_posix_common.h`, `Driver/Posix.lean`, `Driver/Audio.lean`, `Tests/Backend/Posix.c`, `scripts/envscan.lean`, `scripts/envscan-fixtures/` | wt | todo |
| 20.17 | `scripts/test-audio.sh` with the five end-to-end cases of section 9; gate and CI wiring (CI installs `pulseaudio`, `pipewire-pulse`, `wireplumber`) | 20.16 | `scripts/test-audio.sh`, `Tests/Driver/Audio.lean`, `scripts/gate.sh`, `.github/workflows/ci.yml` | wt | todo |
| 20.18 | Fuzz targets `pulse` and `wav` with invariant checkers | 20.6, 20.14 | `Tests/Fuzz/Pulse.lean`, `Tests/Fuzz/Wav.lean`, `apps/Fuzz.lean` | wt | todo |
| 20.19 | macOS: the AudioToolbox shim, the pure side, the driver entry, the portable ABI test, the offline-render test in CI, link arguments | 20.9 | `c/macos/lgtk_audio.c`, `c/macos/lgtk_audio.h`, `Backend/Audio/Mac.lean`, `Driver/MacAudio.lean`, `Tests/Backend/MacAudio.c`, `scripts/macos-lean.sh`, `scripts/test-macos-driver.sh`, `.github/workflows/ci.yml` | wt | todo |
| 20.20 | App helpers; Lantern Bay plays through `Audio.Request` (signed 16-bit mono, 44 100 Hz); `demo-nes --mute`; §5.8 example; migration note; reviewed API additions (the additions list exists only on `phase-16-fast-kernels`: take `scripts/api-additions.py` and its `check-api.sh` change from there unchanged, and start `docs/api-additions.tsv` with the sound names only) | 20.16 | `App/Audio.lean`, `App/NesShell.lean`, `apps/NesShellDemo.lean`, `Tests/Apps/NesShell.lean`, `Tests/Api/PlanExamples.lean`, `docs/migration/nes-lean.md`, `docs/api-0.9.md`, `scripts/check-api.sh`, `scripts/api-additions.py`, `docs/api-additions.tsv` | wt | todo |
| 20.21 | Clips and a bounded voice pool (play, stop, loop, per-voice gain and rate); a sound-board demo with tones synthesised in Lean, so no new asset is pinned | 20.5, 20.6, 20.8 | `Audio/Clip.lean`, `Audio/Voices.lean`, S/P `Correctness/Voices`, `apps/DemoSound.lean`, `lakefile.lean` | wt | todo |
| 20.22 | Fast kernels beside the references (in-place convert, gain, mix, resample) with P-1 and `@[csimp]`; bench scene S9; experiment record under §8.2 | 20.4, 20.5 | `Audio/Fast/`, S/P `Correctness/FastAudio`, `Tests/Bench/Audio.lean`, `scripts/codegen-hot.txt`, `docs/perf/experiments/audio.md` | wt | todo |
| 20.23 | Pacing measurement: 60 s of Lantern Bay on the private server; underruns, queue depth, wake-ups; defaults for `latency` and `maxQueue` confirmed or amended by a Decisions entry | 20.20 | `scripts/audio-pacing.sh`, `docs/perf/audio-pacing.md` | wt | todo |
| 20.24 | `docs/sound.md` (architecture, platform matrix, testing, troubleshooting); M rows in `docs/safety.md`; `specs.csv`; exit criterion | 20.17–20.23 | `docs/sound.md`, `docs/safety.md` | solo | todo |

Shape: 12 `new`, 10 `wt`, 2 `solo`. The longest dependency chain has 11 tasks
(20.1 → 20.2 → 20.3 → 20.7 → 20.8 → 20.13 → 20.14 → 20.16 → 20.20 → 20.23 → 20.24).
Tasks 20.17 and 20.19 both touch `ci.yml`; run them in different waves.

Gotchas to seed in the ledger (from section 3):

* **Sound servers.** The sandbox has no `/dev/snd` and no server. Start a private one
  (`scripts/with-pulse.sh`); never use `$PULSE_SERVER` or `$XDG_RUNTIME_DIR/pulse`.
* **`apt-get install pulseaudio` fails in the sandbox** (`libpulse0` version skew). Use
  `apt-get download` and `dpkg -x`; the daemon also needs `libtdb1`, and the modules
  directory must be on `LD_LIBRARY_PATH` for `libprotocol-native.so`. `pipewire`,
  `pipewire-pulse` and `wireplumber` install cleanly; pipewire-pulse needs WirePlumber
  running to link a stream to a sink.
* **Cookie.** The auth cookie value must be exactly 256 bytes even when it is all zeros.
  Zero-cookie auth on PulseAudio is racy (`uid=65534 … success=0` in its log); send the
  real cookie when it can be read.
* **Exact comparison** needs unity volume and the stream's rate equal to the pipe sink's
  rate (PulseAudio) or the graph rate (PipeWire, 48 000).
* **PulseAudio's pipe sink is not clocked**; prebuffer the whole clip (target length = clip
  bytes) for an exact test. PipeWire's pipe sink is clocked.
* **pipewire-pulse** reports protocol 35 and server version 15.0.0, and gives
  `underrun_for = 2⁶⁴−1` in a latency reply while not underrunning.
* **After a flush** the write index equals the read index on both servers, but PulseAudio
  resets both differently from PipeWire; compare the difference, not the values.

---

## 11. Edits applied on `phase-20-sound`

**Plan.md** (the design document; changed only with your agreement)

| Section | Change |
|---|---|
| §1.1 item 1 | add "sound output" to the list of what the toolkit contains |
| §1.2 | new row: *GtkMediaStream, `gdk_display_beep`; libcanberra, libpulse* · sound output · `Audio/`, `Backend/Pulse` · PCM pipeline in Lean; sound-server protocol written in Lean; AudioToolbox through a C shim |
| §1.3 | Tier 1 adds "PCM sound output (phase 20)"; Tier 2 adds the "Later" column of section 2; "media playback" stays out of scope |
| §1.4 | R-NES-7 becomes "A hook for app-defined effects, and PCM output through the sound module" · 6.8, 14.8, 20.20 |
| §1.5 | replace the Audio bullet with: "**Recording, codecs and media playback.** The toolkit plays PCM that the app supplies (section 4.15). It cannot record, and it decodes only WAV." |
| §3.1, §12 | add the lines of section 4.2 |
| §3.4 | add the rows of section 4.5 |
| §3.5 | add: sample · `Int` in `[−32768, 32767]`; gain · 1/65536 units; rate · `Nat` Hz; position · `Nat` frames |
| §3.7 | add the limits of task 20.1 with defaults: rate 192 000, queue 2¹⁸ frames, write 1 MiB, reply 64 KiB, clip 64 MiB, streams 8, voices 64 |
| §4 | new **§4.15 M — sound** with the table of section 6. It goes at the end so that the section numbers cited across the code do not move |
| §4.11 C-0 | "…one connection to the display, the clock, and reading the fonts and authority file named at start-up" gains "; and, only for an app that opens an audio session, one connection to the sound server and one read of its cookie file" |
| §5 | new §5.10 Sound with section 5; the §5.8 emulator example uses `.audio (.write 0 pcm)` |
| §7 | row 20 Sound with the exit criterion of section 10; Release 1.0 becomes row 21; the introduction says that phase 20 is not stacked |
| §8.3 | scene S9: eight voices resampled and mixed to 48 000 Hz stereo; provisional target ≤ 2 % of one core, confirmed or amended by task 20.22 |
| §9 | add the private sound server, golden WAV files and the two fuzz targets |
| §10 | decision 12: "Sound is a sibling module: PCM output only, requests through the app-effect hook, the sound-server client written in Lean, AudioToolbox through a shim, no recording." Remove the Audio bullet from the open questions |
| §11 | add the rows of section 12 |

**progress.md**

* Header: `Loop scope: phases 20–20`, for this branch only.
* "How to read": phases 8–21 are coarser.
* Branches: phases 0–15 are recorded as merged; `20 · phase-20-sound · origin/main`;
  `21 · phase-21-release · phase-19-parallel-present`.
* New section "Phase 20 — Sound" with the table of section 10.
* "Phase 20 — Release 1.0" becomes phase 21; tasks 20.1–20.6 become 21.1–21.6 (all are
  `todo`, and nothing else cites them). 21.1's list gains sound-server streams and WAV;
  21.2 covers `c/macos/lgtk_audio.c`.
* Blocked item 1 (Audio): "Resolved <date>; see Decisions."
* Decisions: the choice of section 1; the independent branch and what its loop leaves
  alone; wave names that cannot collide with the performance stack's.
* Gotchas: the list at the end of section 10.

**CLAUDE.md:** `Audio` in the layout line; `scripts/test-audio.sh` in the commands table;
a convention next to "Displays": never rely on the user's sound server; anything that
needs one runs through `scripts/with-pulse.sh`.

**Kit (outside the repository):** add `pipewire`, `pipewire-pulse` and `wireplumber` to
the sandbox image, and fix the `libpulse0` skew so `pulseaudio` installs. Until then task
20.15's extraction fallback is enough.

---

## 12. Risks

| Risk | Mitigation |
|---|---|
| The native protocol is specified by its implementation, not by a standard | one pinned version; a closed subset of eight commands; tested against two independent servers; the server is an untrusted peer; any surprise degrades to silence |
| A worker thread sits outside the verified tree | all decisions stay in the pure loop; the driver is ≤ 150 lines with one mutex; a stress test hammers `handle` from the main thread while a peer stalls |
| Underruns while frame pacing is still rough (S3 jitter is a phase 19 target) | 80 ms default target; task 20.23 measures before the defaults are fixed; the criterion allows the first second and an amended default |
| The reference kernels are too slow | the load is small (88 200 samples per second for 44 100 Hz stereo); task 20.22 adds fast paths with P-1; S9 measures |
| macOS cannot be tested in the sandbox | portable ABI replay on Linux; offline render on the CI runner, which needs no device |
| PulseAudio does not install in the sandbox | extraction fallback now; kit update later; CI installs it normally |
| Zero-cookie authentication fails now and then | cookie first; one delayed retry; explicit credentials as a recorded fallback |
| Scope creep toward a media framework | section 2's columns; codecs, capture and device selection each need a new decision |
| Licence hygiene | nothing is ported from PulseAudio (LGPL) or PipeWire; the codec is written from `docs/sound-protocol.md` |

---

## 13. Decisions

Taken by the human on 2026-12-22: the defaults below, except decision 2.

1. **Scope.** Default: streams, the signal chain, WAV, clips and voices (all of section 2's
   first column). Smaller alternative: streams only, which drops 20.21 and makes 20.5 and
   the decoding half of 20.6 optional; that is enough for nes-lean.
2. **Position.** Decided otherwise: an independent pull request for this phase alone, based
   on `main`; merging with phases 16–19 is arranged later by the human. (The default was
   phase 20 stacked after phase 19, with its `new` tasks filling spare slots of the
   performance waves. The alternative was to make it the current phase, which would slow
   phases 16–19.)
3. **Linux backend.** Default: the PulseAudio native protocol in Lean. Alternatives that
   were rejected: ALSA by ioctl (no device in the sandbox, bypasses the sound server),
   PipeWire native (needs shared memory and descriptor passing for the data path), linking
   libpulse or SDL (against decision 2).
4. **A worker thread in the driver.** Default: yes, on Linux. Alternative: pump only when
   the app sends a request, which is enough for a game loop but stalls clips.
5. **Property family letter.** Default: M.
6. **Sandbox packages.** Default: the extraction fallback until the kit is updated.
7. **System bell and widget sounds.** Default: not in this phase.

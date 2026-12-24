# Sound

How an application plays sound with lean-gtk, how it works inside, how it is tested, and what to
do when nothing is heard. The design and its reasons are in [sound-plan.md](sound-plan.md), the
wire protocol in [sound-protocol.md](sound-protocol.md), the guarantees (M-1 to M-11) in
[Plan.md](../Plan.md) §4.15 and, with their theorems, in [safety.md](safety.md#sound).

## Use

An application asks for sound with values of the closed type `Audio.Request`, carried in its own
effect type. The host hands them to a sound session. The answers come back as messages.

```lean
def main : IO UInt32 :=
  Driver.Audio.withSession { applicationName := "my-app", log := IO.eprintln } fun sound => do
    return (← Driver.run program cfg (effect := fun | .audio r => sound.handle r)).code
```

[Plan.md](../Plan.md) §5.10 has the types, and `Tests/Api/PlanExamples.lean` a complete program
that is checked by every build. Two demos use it, on Linux with X11 and on Windows: `lake exe demo-nes` (a tune, `--mute`) and
`lake exe demo-sound` (eight pads, `--mute`).

* **Requests:** `start`, `write`, `pause`, `flush`, `gain`, `query`, `stop`. `start`, `query` and
  `stop` are answered with a `Status`; its counters satisfy
  `accepted = delivered + queued + dropped`, in frames. `underruns` counts gaps, one for each.
* **Formats:** signed 16-bit little-endian or unsigned 8-bit, mono or stereo. Prefer 16-bit:
  PipeWire 1.6.2 was seen to play a click after an 8-bit stream.
* **Latency and queue:** `StreamConfig` has a latency target of 80 ms, at most 250 ms in the
  stream's own queue, and what happens to a write beyond that (`flush` by default, `dropOldest`,
  `dropNewest`). [perf/audio-pacing.md](perf/audio-pacing.md) has the measurements behind them.
* **When sound begins:** while the server has nothing of a stream, sound is held until the latency
  target is queued or the stream drains, and otherwise for its own length and 10 ms. A click of
  20 ms so begins about 30 ms later; a write longer than the target does not wait.
* **Clips and voices:** `Audio.Clip.ofWav` decodes the bytes of a WAV file. The toolkit never opens
  a sound file. `Audio.Voices` is a bounded pool that mixes clips into one stream, with loops,
  gain and rate for each voice.
* **No recording.** Nothing in the interface records, on any platform.
* **Quiet when idle:** a program whose streams are closed, paused or
  not fed costs no wake-ups for sound.

The limits are in `Limits.default`: 192,000 frames/s, 2^18 frames in a queue, 1 MiB for a write,
64 MiB for a clip, 8 streams, 64 voices.

## Platforms

| | Linux | macOS | Windows | Tests |
|---|---|---|---|---|
| Session | `Driver.Audio.withSession` | `Driver.MacAudio.withSession`, same `Config` and `Session` | `Driver.Audio.withSession` | `Test.Audio.run` |
| Device | PulseAudio, or PipeWire with `pipewire-pulse`, over its local socket; no library | AudioToolbox output queue through `c/macos/lgtk_audio.c` | WASAPI in shared mode through `c/win/lgtk_wasapi.c` | capture device, exact bytes |
| Build | `lake build` | `scripts/macos-lean.sh --sound ROOT.lean OUT` | `lake build`, with CLANG64 of MSYS2 ([windows.md](windows.md)) | `lake build tests` |
| Checked on | PulseAudio 17.0, PipeWire 1.4.2, private null and pipe sinks | macOS 15.8.3, the virtual device of a CI runner | Windows 11, the device of a virtual machine | every platform |

For macOS a root chooses by its imports, as with the display drivers. No physical sound card
was tested on any platform. There is no direct ALSA, JACK or remote-server support: a system
without a sound server is silent. Streams do not move back to a server that was lost; a new
session does.

## Inside

```text
app ── Audio.Request ──> Session.handle ──> Audio.Session      queues, gain, conversion, counters
                                             │
           Linux: Pulse.Playback, Pulse.Loop │ macOS, Windows: Audio.Mac   what to send, when to wake
                                             │
          Driver.Audio: socket and clock     │ Driver.DeviceAudio: native stream and clock
```

Everything above the last line is pure Lean and is where the theorems are. The driver holds one
mutex, runs one worker thread and carries out operations that the pure machines return. If the
device fails, a stream goes on against a silent one that takes frames at the nominal rate, so the
application keeps its pace. At the end of a session the streams drain for at most 3 s.

| Part | Modules |
|---|---|
| Formats, time, samples, conversion | `Audio.Format`, `.Time`, `.Pcm`, `.Convert` |
| Gain, mix, resampling, and their fast equals | `Audio.Gain`, `.Mix`, `.Resample`, `.Fast.*` |
| Files and voices | `Audio.Wav`, `.Clip`, `.Voices` |
| Streams | `Audio.Queue`, `.Request`, `.Stream`, `.Session` |
| Sound server | `Backend.Pulse.*` |
| Silent, capture, macOS and Windows devices | `Backend.Audio.*`, `Test.Audio` |

## Tests

| What | Command |
|---|---|
| Suites, with golden WAV files and the conformance script | `lake exe tests` |
| Both real servers, a hostile peer, no server (about 20 s) | `scripts/test-audio.sh [NAME...]` |
| Mutated server streams and WAV files | `lake exe fuzz pulse 100000`, `lake exe fuzz wav 100000` |
| The macOS driver on Linux, against a fake device | `scripts/test-macos-driver.sh` |
| The macOS driver on macOS | `scripts/macos-sound.sh` |
| The Windows driver and its shim | `scripts/test-win-sound.sh` |
| Pacing over a minute (not part of the gate) | `scripts/audio-pacing.sh` |

Tests never use your sound server. `scripts/with-pulse.sh COMMAND` runs a command against a
private one, with sinks that make no noise.

An application tests its own sound without a device: `Audio.requests` collects what an update
asked for, and `Test.Audio.run` gives the PCM. The answers of the session are ordinary inputs, so
a recorded run replays without sound.

## When nothing is heard

Pass `log := IO.eprintln` in `Config`, or read `Status.failure?`. A program without sound goes on
running, so look for the reason there.

| Reason or sign | What it means |
|---|---|
| `no sound device` | Windows has no output device, or none is enabled. |
| `sound stream …: HRESULT 0x…` | WASAPI refused. The number is from Microsoft's list of `AUDCLNT_E_…` errors. |
| `WASAPI needs Windows and a build with MSYS2 CLANG64` | The program was built without that compiler ([windows.md](windows.md)). |
| `local connect (error code: 2)` | No socket: no sound server runs, or it is elsewhere. The session uses `$PULSE_SERVER` if set, else `$XDG_RUNTIME_DIR/pulse/native`. On PipeWire, `pipewire-pulse` must be installed. |
| `local connect (error code: 111)` | A socket is there, but no server listens. |
| `sound server address: only local sockets are used`, `… a list or a machine prefix` | Only a local path is accepted, not TCP and not a list of servers. |
| `the sound server refused the connection: …` | Often the cookie does not fit. It is read from `$PULSE_COOKIE`, `$XDG_CONFIG_HOME/pulse/cookie`, `~/.config/pulse/cookie` or `~/.pulse-cookie`. Without one, a very busy PulseAudio refused about 1 session in 100. |
| `the sound server did not answer in time`, `… stopped reading` | The server hangs. The program goes on silently after 5 s. |
| `the sound server takes no sound for the stream` | The server gave no credit. The stream was given up after about 5 s and goes on silently, for example when WirePlumber does not run. |
| `failure?` is empty and `delivered` grows | The server has the sound. Look at the mixer's volume and output device. |
| `underruns` grows | The application writes too late or too little. Write in larger pieces or raise `latency`. |
| `dropped` grows | The application writes faster than the device plays. |

## Known limits

* **Clock drift is not corrected.** A sound card's clock differs from the computer's. For a program
  that makes sound by the computer's clock, arithmetic at a difference of 100 ppm gives a gap of up
  to 80 ms every few minutes, or a skip of a quarter of a second after about 45 minutes. This was not
  measured on a real card. An application can resample slightly (`Audio.Resample`) when `queued`
  grows; it cannot see a card that is too fast.
* **Extra delay after a stall can stay.** A queue that has filled up empties only if the program
  makes less sound than is played. `flush` removes it. `maxQueue` bounds it.
* **A busy machine can cause gaps.** 2 of 16 runs of a minute or more had them on PulseAudio, none
  of 14 on PipeWire.
* **The first click of a PipeWire stream** may be silent.
* `demo-sound` can leave gaps while pads are clicked with the mouse on a busy machine.

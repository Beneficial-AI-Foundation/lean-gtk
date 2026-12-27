# Migrating nes-lean to lean-gtk

**Checked against** nes-lean `db5890b` (2026-12-22), on 2026-12-24. Paths such as `window.c:125` are
in that commit. [Plan.md](../../Plan.md) §1.4 surveyed the older commit `359e024`.

**The Linux app can move to 1.0 with small losses. For the macOS and Windows apps take the version after
1.0.0-rc1**: it opens files from the Finder, and 1.0.0-rc1 has no driver for Windows.
[What is missing](#what-the-client-has-now-that-this-toolkit-does-not) has the list.

[Lantern Bay](../../LeanGtk/App/NesShell.lean) is a mock emulator client.
It draws an original scene with a 256×240 indexed framebuffer. It needs no
ROM, and it runs without a sound device. Start with the [executable](../../apps/NesShellDemo.lean)
and [headless tests](../../Tests/Apps/NesShell.lean).

## What nes-lean has today

It has three players over one Lean module, `SRC/LEAN/CODE/Play/Core.lean`: `load`, `frame`, `rgb` and
`pcm`. The players themselves are C and scripts.

| | LeanNES, the shipped app | `nes-play` | Browser |
|---|---|---|---|
| Toolkit | Tcl/Tk 9: `SRC/NATIVE/window.c` (722 lines) and `window.tcl` (227 lines) | SDL3: `SRC/LEAN/CODE/Play/app.c` | the same `app.c`, compiled to WebAssembly |
| Systems | Linux, macOS, Windows | Linux, macOS; built from source | any |
| Pixels | RGB24 from Lean, enlarged in C and copied into a Tk image (`window.c:354`) | RGB24 texture | the same |
| Keys | key names, so they follow the keyboard layout (`window.c:326`) | physical keys (`app.c:81`) | physical keys |
| Sound | ALSA, AudioQueue or winmm, at most 100 ms waiting (`window.c:125`) | SDL stream, cleared above 250 ms (`app.c:33`) | the same |
| Late frames | at most 2 at a time (`window.c:420`) | at most 4 (`app.c:177`) | the same |

The survey for the requirements saw only the SDL player. This guide is now about LeanNES. The browser
player is outside the scope of lean-gtk and can stay as it is.

What a move has to keep, all in `window.tcl` unless said otherwise: a start screen with a button and
three links, menus with Pause, Reset, Sound and four picture sizes, a window of exactly that size, the
name of the game in the title, a "Paused" sign, messages for files that cannot be played, a file dialog,
keys that let go when the window loses the focus, and a game file on the command line (`window.c:674`).

## Run the client

- `lake exe demo-nes` opens an X11 window. A and D steer, Space toggles the
  beacon, M mutes, and Escape quits.
- The game plays a tune on the user's sound server, and a steady tone while
  the beacon is lit. Without a server it runs silently and says why once on
  standard error. `demo-nes --mute` opens no sound session: it neither
  connects to the server nor reads its cookie file.
- F2 or Ctrl+O pauses simulation and opens the in-memory chooser. Press
  Enter once to select Signal.lantern and again to confirm. Escape cancels.
- Drop files onto the image to start a mock session. The shell retains
  ordered local grants. It never reads filenames as ROM bytes or shows
  untrusted paths in the title. A real host must enforce its own path and
  read policy before opening a file.
- `lake exe demo-nes --headless` runs 30 deterministic ticks and only counts
  the PCM bytes. `scripts/x11-nes.sh` also tests native interaction and
  measures uploads on a private Xvfb display.
- `scripts/with-pulse.sh --default-sink null scripts/with-xvfb.sh
  .lake/build/bin/demo-nes --measure 20` plays for 20 seconds on a private
  sound server and prints the counters of the stream.

## Requirement checklist

All suites named here passed on macOS on 2026-12-24, and so did `demo-nes --headless` and
`demo-nes --toolkit-3x`. `scripts/x11-nes.sh` needs Linux. It is part of `scripts/gate.sh` and was not run
again for this check.

| Requirement | Evidence | Result |
|---|---|---|
| R-NES-1 · Framebuffer and cadence | [`widgets.canvas`](../../Tests/Widgets/Canvas.lean) tests RGB24, RGBA, indexed images and scaling. `apps.nesShell` compares the initial image and checks 1,000 tick boundaries. [`app.cadence`](../../Tests/App/Cadence.lean) checks the timer. | Met with a timer. Lantern Bay reached 60.0 to 60.1 frames per second on Xvfb and 60.1 in a macOS window, see [the measurements](#performance). Nobody has measured a real X11 screen. |
| R-NES-2 · Timing | `app.gameLoop` and `apps.nesShell` exercise monotone time, fractional carry, stale readings and capped catch-up. | Pass. LeanNES runs at most two late frames: set `GameLoop.Rate.cap` to 2. |
| R-NES-3 · Controller | `app.gameLoop` and `apps.nesShell` cover polled keys, repeats, a tap between frames and focus loss. | Pass, with two things to know about [keys](#keys). |
| R-NES-4 · Ownership | `runtime.ownership` checks the compiled update path. `widgets.canvas` checks detached pixels. | Pass for the tested path |
| R-NES-5 · Window and files | `apps.nesShell` checks chooser activation and provenance. `scripts/x11-nes.sh` drives cancellation, open, select, confirm, two XDND grants via INCR, title changes and quit. | Pass on X11 with mock files. On X11 `Cmd.openDialog` shows the dialog of the desktop portal under `Driver.runWithPortals`. The port does not use it yet: it draws `FileChooser` and lists folders itself. On macOS the driver opens a native panel if `Mac.Service.Config.panel` is set, files can be dropped on the window, and `Mac.Service.Config.opened` gets files opened with the app. LeanNES itself has no drop onto the window. |
| R-NES-6 · macOS main thread | `apps.nesShell` replays the shared AppKit ABI. `scripts/macos-smoke.sh` tests the toolkit worker and native readback on macOS, in CI on every run. | Pass. A program with modules of its own needs [another link command](#link-a-macos-program-with-modules). |
| R-NES-7 · App effects | `apps.nesShell` checks the PCM of scripted sessions on the recording device, a replay without a device, the bound of the queue, mute, pause and reset. `api.planExamples` compiles and runs the example below. | Pass with sound. On Windows a person heard it play cleanly, in a virtual machine; nobody has listened on Linux and macOS, and no physical sound card was tested. |
| R-NES-8 · 3× toolkit overhead | Scene S3 of the [benchmark](../perf/final.md) times it and compares each frame with the reference. `demo-nes --toolkit-3x` does the same in one command. | **Met:** at most 0.64 ms against 2 ms. |

## What the client has now that this toolkit does not

Ordered by how much each one blocks a move. "App" means that nes-lean can build it on 1.0.

| LeanNES has | In lean-gtk 1.0 | Consequence |
|---|---|---|
| **Windows** version, with an installer | After 1.0.0-rc1 there is a [Windows driver](../windows.md) with sound, file dialogs, drops and the name in the title. Lantern Bay reached 60.1 frames per second on it, on one machine. [win-program.py](../../scripts/win-program.py) removes the console window and sets the icon. No installer and no signature. | Can move, with the losses of Linux below. Keep the installer script. |
| **On macOS**, the game's name in the title, and a game opened by a drop on the app's icon or with "Open With" (`window.tcl:214`) | Both since 1.0.0-rc1. The title follows the view. `Mac.Service.Config.opened` gives a message with the path for each file, also when the file starts the app. | Can move. Claim the `.nes` type in the `Info.plist` of the bundle, as [macos-smoke.sh](../../scripts/macos-smoke.sh) does for its test, and start the game in `update` as after the file dialog. Several files come as several messages; the last one stays. |
| **Picture sizes 1× to 4×** that set the size of the window, which cannot be resized by hand | `WindowOptions.initial` applies only when a window opens. On X11 `minimum` and `maximum` can hold a window at one size, but a change of them only advises the window manager. On macOS, since 1.0.0-rc1, the window moves to the size they allow. | Let the user resize the window. `.integerNearest` always picks the largest whole zoom that fits. |
| First size chosen from the height of the screen (`window.tcl:16`) | `Driver.Mac.room` and `Driver.Win.room` tell the room on the main screen, since 1.0.0-rc1. X11 and Wayland tell nothing. | Ask before `run` on macOS and Windows. On Linux start at 3× or less. |
| Links on the start screen that open the browser | X11: `Cmd.openURI`, only with `Driver.runWithPortals`. macOS and Windows: the driver refuses it. | App: an effect that starts `xdg-open`, `open` or `explorer`, as today. |
| Check marks and radio groups in menus | [`Menu.Item`](../../LeanGtk/Widgets/Menu.lean) has none. | App: write the mark into the title. |
| Icon of the window (`window.tcl:217`) | `Driver.Config.icons` on X11, since 1.0.0-rc1. | None on X11. On macOS the bundle names the icon, on Windows [win-program.py](../../scripts/win-program.py) adds it. |
| Sound through ALSA | PulseAudio, or PipeWire with `pipewire-pulse` ([sound.md](../sound.md#platforms)) | A Linux system with neither is silent. |
| Packages: `.deb`, archive, `.dmg`, installer | None. Lake builds the programs for Linux and Windows and a script the Mac program. | App: keep `SRC/packaging`. Tcl/Tk drops out of it. |

Not a loss: the start screen, the "Paused" sign, menus and messages are ordinary views. The command line
and `--selftest` stay in the program's own `main`. Accessibility would be new on Linux; it needs
`Driver.runWithBus`, which cannot be combined with `runWithPortals`.

Known limits of 1.0 are in [safety.md](../safety.md#known-limits-of-10). One matters for the start
screen: text that wraps in a stack is cut to one line. Break the lines with `\n`.

## Connect the core

Replace `NesShell.Core` and the mock framebuffer generator with your
session. Use `GameLoop.subscriptions` for frame, key and window messages.
`NesShell.advance` converts absolute animation time to billionths of a
simulation tick using 150247/2500 Hz. Pass the result to the fixed-step
accumulator. The first callback anchors time. Later callbacks execute up
to four ticks. Count dropped ticks explicitly and keep the fractional
remainder. `NesShell.tickTime 1` sets the requested native wake interval.
The display server and rendering work determine actual delivery.

In nes-lean the core is `Play.Core`. For each due tick call `Play.frame session keys`, which consumes
the session and returns the next one, and append `Play.pcm`. After the last tick show `Play.rgb`. This is
the `Session.runUntil` of the example below. Reset is bit 9 of `keys`, for one tick. `load` returns the
message for a file that cannot be played.

Reading the game file is an effect. Check its size before reading, as `window.c:444` does.
The effect handler runs between frames, so it must not wait for long.

### Keys

Configure `NesShell.Pad` with physical codes for the active backend.
Process `KeyState.update` on every edge and poll `pressed` for held actions.
Use the repeat flag for one-shot actions. Call `KeyState.window` to clear
held keys on focus loss and disconnect.

* **Layout.** Physical codes differ between X11 and macOS, and they ignore the keyboard layout. LeanNES
  goes by key names today. `KeyEvent.logical` gives the name, but it does not tell the right Shift key
  from the left one: use the physical code for that.
* **A held key on X11** arrives again and again as a release and a press with the same time. The press is
  marked as a repeat, but the release is passed on too. A frame between the two sees the key up. LeanNES
  therefore counts a release only after 30 ms (`window.c:321`). Keep that rule.
* **Opposite directions.** Mask them as `window.c:348` does. The toolkit does not.

Return PCM from updates as sound requests, as [below](#r-nes-7--replace-the-sound-output).

### Link a macOS program with modules

`scripts/macos-lean.sh --driver Root.lean OUT` compiles one file, as in
[the native fixture](../../scripts/macos-fixtures/Smoke.lean). If the root imports modules of the
application, such as `Play.Core`, the link fails with an undefined `initialize_…` symbol. The other form
of the script takes the C file of the root and more objects:

```sh
scripts/macos-lean.sh Root.c OUT Core.o "$(lake query LeanGtk:static)"
```

Run it in the lean-gtk folder. Make `Root.c` with `lean -c`, and compile the C file of every other module
with `leanc -c`. Archives work like objects. This was tried on 2026-12-24 with a root and one module: it
linked. The program was not started.

## R-NES-7 · Replace the sound output

All players make signed 16-bit mono at 44 100 Hz. LeanNES has a driver of its own for each system
(`window.c:130` to `:307`) and `nes-play` uses SDL3. Sound requests replace both:

| Today | Sound request |
|---|---|
| open the device and the stream | `start`, once, in `Program.init` |
| queue the samples of a frame | `write`, from the frame message |
| `nes-play`: clear the queue above 250 ms | nothing: `maxQueue := 250000000` with `overflow := .flush` |
| LeanNES: drop new samples above 100 ms | nothing: `maxQueue := 100000000` with `overflow := .dropNewest` |
| pause, resume | `pause` |
| reset, load another cartridge | `flush` |
| volume, mute | `gain`, or `Audio.Player.volume` in percent |
| close | `stop (drain := false)`, before `.quit` |

The example uses the rule of `nes-play`. The rule of LeanNES keeps the delay shorter, but it was not
measured with this toolkit: [the sound measurements](../perf/audio-pacing.md) recommend 250 ms.

`Audio.Player` names the stream once and makes the commands. The effect type
of the application needs one constructor for sound. This is the whole program
around a core with `Session.runUntil`, which returns the samples of the time
that has passed. [PlanExamples](../../Tests/Api/PlanExamples.lean) compiles it.

```lean
private inductive Fx where
  | audio (r : Audio.Request)

private inductive Msg where
  | frame (info : FrameInfo)
  | key (e : KeyEvent)
  | sound (status : Audio.Status)
  | window (e : WindowEvent)
  | activate

/-- The one stream of the emulator: signed 16-bit mono, 44 100 Hz. More than 250 ms in the
queue is dropped at once, as the SDL player did. -/
private def apu : Audio.Player Fx where
  effect := .audio
  spec := {rate := 44100, channels := .mono, format := .s16le}
  cfg := {maxQueue := 250000000, overflow := .flush}

private def update : Msg → Session → Session × List (Cmd Msg Fx)
  | .frame info, s =>
    let (s,pcm) := s.runUntil info.time
    (s, [apu.write pcm])
  | .key e, s => (s.setPad e, [])
  | .sound status, s => ({s with sound := status}, [])
  | .window .closeRequested, s => (s, [apu.stop (drain := false), .quit])
  | .window _, s | .activate, s => (s, [])

private def view (s : Session) : View Msg :=
  -- A tap action makes this custom view eligible for the default focus policy.
  PixelView (.indexed s.frame nesPalette 256 240) (scaling := .letterboxNearest)
    |>.onTap Msg.activate

private def program : Program Session Msg Fx Audio.Status where
  init := ({frame := Buf.build (256*240) fun _ => 0}, [apu.start])
  update := update
  scene s := Window "NES" (view s)
  subscriptions _ := [.frames Msg.frame, .rawKeys Msg.key, .windowEvents Msg.window]
  onEffect := Audio.reply Msg.sound

private def main : IO UInt32 :=
  Driver.Audio.withSession {applicationName := "nes-lean", log := IO.eprintln} fun sound => do
    return (← Driver.run program {applicationName := "nes-lean"}
      (effect := fun | .audio r => sound.handle r)).code
```

What to know when porting:

- **Samples.** `write` takes the bytes of whole frames: here two bytes for each
  sample, low byte first. A write that ends inside a frame is refused, and the
  next `Status` says so. `Audio.Pcm.ofSamples` encodes integers.
- **Pace.** Produce the sound that belongs to the simulated time, not to the
  number of callbacks. At 150247/2500 ticks a second a tick has 733 or 734
  frames. Count them from the start of the session with one division, as
  `NesShell.soundFrames` does, so that no rounding error builds up.
- **Overflow.** `flush` gives one audible gap and returns to a short delay.
  `dropOldest` and `dropNewest` would stay a quarter of a second behind the
  picture. For fast forward, write only the sound of the ticks at normal speed,
  or set the gain to 0. Pause the stream while single stepping.
- **Failure is silence.** Without a server the requests are accepted and the
  sound is discarded at the right speed. `Driver.Audio.Config.log` hears the
  reason, and `Status.failure?` reads it from the answer to `start`, `query` or
  `stop`.
- **Other effects.** An application with effects of its own passes
  `Audio.route` as the handler: it sends sound requests to `sound.handle` and
  the rest to the application. `Audio.silent` in place of `sound.handle` gives
  a program without sound, and then no session is needed.
- **Tests.** `Audio.requests` collects the requests of an update and
  `Test.Audio.run` returns the PCM they produce, without a device. The answers
  of the session are inputs, so a recorded session replays without one.

`Driver.Audio` is the driver for Linux and Windows. On macOS import `Driver.MacAudio` instead: its
`withSession` has the same type. [sound.md](../sound.md) covers all three, the limits and
what to do when nothing is heard.

## R-NES-4 · Keep one owner across updates

Use `Runtime.startOwned` when embedding the single-window runtime. Give
`Program.init` a small inert seed and pass the live, freshly allocated
session and its initial commands directly to `startOwned`. This entry point
ignores `Program.init`. Ordinary `Runtime.start` reads that field, so a
reusable program containing a live initial session can keep the first
model shared.

```lean
let (state, first) := Runtime.startOwned program cfg session initialCommands
-- After handling first and checking Runtime.continuation, consume state once.
let (state, out) := Runtime.step program state input first.retryCommands
```

Thread the returned state through subsequent inputs. Drain continuations
before taking fresh input, forwarding the latest command suffix each time.
Drop the previous state before the next step. In particular, a debugger
history of whole states or a closure capturing the session keeps a reference
alive. Store compact summaries for diagnostics. Keep the model out of
messages, scene callbacks, subscriptions and pending effects. Copy just the
audio samples needed by the PCM handler.

The runtime separates the model from its dispatch metadata before folding
messages. This lets Lean reuse a uniquely owned model even while a frame
is waiting for the rest of a batch. It cannot remove aliases retained by
the host or the application.

## R-NES-1 · Hand off a pixel frame

`Play.Core` keeps the finished picture as RGB24. `PixelView (.rgb24 (Play.rgb session) 256 240)` shows it
without any change to the core. The indexed form saves that conversion, but the colours also depend on the
emphasis bits of the picture chip (`toRgb` in `Nes/Frontend/Image.lean`), so it needs one palette for each of
their eight values.

`PixelView (.indexed session.frame nesPalette 256 240)` checks each byte
against the palette and snapshots the colours into an owned image. Use
a 64-entry `Array Rgba` for six-bit indices. Choose `.integerNearest` for the
largest whole zoom that fits, or `.letterboxNearest` for fractional fits.
For an unchanged frame, cache the result of `PixelStore.decode` separately
and use `PixelView.ofStore` to reuse that immutable snapshot. Keep writable
emulator bytes separate from the stored image.

## Checking ownership

Run `lake exe tests`. The `runtime.ownership` suite runs a compiled child
probe using `dbgTraceIfShared`. Three frame messages per tick and a budget
of two exercise both the batch fold and the continuation. A deliberately
shared font buffer must emit `OWNERSHIP_CONTROL`. Any
`OWNERSHIP_SHARED_MODEL` or `OWNERSHIP_SHARED_PIXELS` diagnostic fails the
suite. Run `.lake/build/bin/tests --ownership-probe` to inspect the trace
directly. This checks the compiled reference counts for the exercised
path. It does not establish uniqueness for arbitrary application callbacks.

## Performance

R-NES-8 asks for at most 2 ms of toolkit time for each frame at 3×. Scene S3 of the benchmark is this
case: a 256×240 indexed picture that changes in every frame, shown at 768×720 and 60.0988 Hz. It times
dispatch, palette, layout, drawing and the preparation of the upload. It leaves out the emulator, sound, the
window system and the screen. Each figure is the median of ten rounds, from
[final.md](../perf/final.md) and [phase19.md](../perf/phase19.md).

| S3 | Target | Mac | Linux |
|---|---:|---:|---:|
| toolkit time | 2 ms | 0.35 ms | 0.39 ms |
| toolkit time in `.bgrx`, the format of an X11 window | 2 ms | 0.61 ms | 0.64 ms |
| jitter, p95 | 1 ms | 0.48 ms | 2.15 ms, old wait loop |
| jitter in `.bgrx`, p95 | 1 ms | 0.08 ms | 1.48 ms, old wait loop |

* The Mac is an Apple M5 Max with 18 cores. Linux is a virtual machine, aarch64, with 8 processors and
  other work running. The two are not comparable with each other.
* **Jitter on Linux was not measured again.** The old loop measured the sleep of the system. It was
  repaired, and since then S3 has run only on the Mac. There it also reached 1.29 ms while other programs
  were busy ([pacing.md](../perf/pacing.md#the-s3-jitter)).

S3 has no window. In a window, Lantern Bay reached:

| Where | Frames per second | What is not known |
|---|---:|---|
| X11 on Xvfb, 4 runs of 40 s | 60.0 to 60.1 | Xvfb has no screen. Nothing was measured on a real one. |
| macOS window of 768×720 points, 10 s runs | 60.1, jitter p95 0.89 to 1.20 ms | when a frame reaches the screen |

Both are in [pacing.md](../perf/pacing.md). `Driver.Config.vsync` is off by default, exists for X11 only,
and made the pacing on Xvfb worse. Sound over a minute is in [audio-pacing.md](../perf/audio-pacing.md).

These commands give a quick check after a change:

| Command | Work measured | Mac, 2026-12-24, other programs running |
|---|---|---|
| `lake exe demo-nes --toolkit-3x` | 10 changed 768×720 frames after warm-up, each compared with `Image.scaleNearest` | 0.46 and 0.44 ms median, two runs |
| `lake exe demo-nes --headless` | 30 steps at 1× with the mock simulation and its sound | 1.43 ms mean, 1.72 ms maximum |
| `scripts/with-xvfb.sh .lake/build/bin/demo-nes --mute --measure 20` | uploads to a private X11 display | needs Linux, not run |

The emulator's own time was not measured with this toolkit. It has to fit into the 16.6 ms of a frame as well.

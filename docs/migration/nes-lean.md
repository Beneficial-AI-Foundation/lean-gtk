# Migrating nes-lean to lean-gtk

[Lantern Bay](../../LeanGtk/App/NesShell.lean) is a mock emulator client.
It draws an original scene with a 256×240 indexed framebuffer. It needs no
ROM or sound device. Start with the [executable](../../apps/NesShellDemo.lean)
and [headless tests](../../Tests/Apps/NesShell.lean).

## Run the client

- `lake exe demo-nes` opens an X11 window. A and D steer, Space toggles the
  beacon, and Escape quits.
- F2 or Ctrl+O pauses simulation and opens the in-memory chooser. Press
  Enter once to select Signal.lantern and again to confirm. Escape cancels.
- Drop files onto the image to start a mock session. The shell retains
  ordered local grants. It never reads filenames as ROM bytes or shows
  untrusted paths in the title. A real host must enforce its own path and
  read policy before opening a file.
- `lake exe demo-nes --headless` runs 30 deterministic ticks with the silent
  PCM consumer. `scripts/x11-nes.sh` also tests native interaction and
  measures uploads on a private Xvfb display.

## Requirement checklist

Run `lake exe tests` for the named suites. All 258 registered suites passed
on the measurement build. The later performance targets remain separate.

| Requirement | Evidence | Result |
|---|---|---|
| R-NES-1 · Framebuffer and cadence | `widgets.canvas` tests RGB24, RGBA, indexed images and scaling. `apps.nesShell` compares the initial image and checks 1,000 tick boundaries. | Pixel and simulation tests pass. Sustained native 60.0988 Hz remains open. |
| R-NES-2 · Timing | `app.gameLoop` and `apps.nesShell` exercise monotone time, fractional carry, stale readings and capped catch-up. | Pass |
| R-NES-3 · Controller | `app.gameLoop` and `apps.nesShell` cover polled keys, repeats, a tap between frames and focus loss. | Pass |
| R-NES-4 · Ownership | `runtime.ownership` checks the compiled update path. `widgets.canvas` checks detached pixels. | Pass for the tested path |
| R-NES-5 · Window and files | `apps.nesShell` checks chooser activation and provenance. `scripts/x11-nes.sh` drives cancellation, open, select, confirm, two XDND grants via INCR, title changes and quit. | Pass with mock file handling |
| R-NES-6 · macOS main thread | `apps.nesShell` replays the shared AppKit ABI. `scripts/macos-smoke.sh` tests the toolkit worker and native readback on macOS. | ABI replay passes on Linux. The [phase 13 ledger](../../progress.md) records native readback on macOS CI run 49592762981 at f9fc194. |
| R-NES-7 · App effects | `apps.nesShell` checks PCM bytes, effect delivery and acknowledgement. | Pass with silent stub |
| R-NES-8 · 3× toolkit overhead | `apps.nesShell` checks 3× mapping. `lake exe demo-nes --toolkit-3x` checks full frame equality and times presentation. | Pixel checks pass. Timing exceeds 2 ms. |

## Connect the core

Replace `NesShell.Core` and the mock framebuffer generator with your
session. Use `GameLoop.subscriptions` for frame, key and window messages.
`NesShell.advance` converts absolute animation time to billionths of a
simulation tick using 150247/2500 Hz. Pass the result to the fixed-step
accumulator. The first callback anchors time. Later callbacks execute up
to four ticks. Count dropped ticks explicitly and keep the fractional
remainder. `NesShell.tickTime 1` sets the requested native wake interval.
The display server and rendering work determine actual delivery.

Configure `NesShell.Pad` with physical codes for the active backend.
Process `KeyState.update` on every edge and poll `pressed` for held actions.
Use the repeat flag for one-shot actions. Call `KeyState.window` to clear
held keys on focus loss and disconnect.

Return PCM as `Cmd.app` from updates. Lantern Bay produces unsigned 8-bit
mono samples at 48 kHz. Its consumer counts samples and acknowledges the
effect. Replace that handler with the application's audio queue. Keep
audio device management outside the toolkit. For macOS, link the shared
worker with `scripts/macos-lean.sh --driver` as in
[the native fixture](../../scripts/macos-fixtures/Smoke.lean).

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

## Reproduce the measurements

These are diagnostic runs on 2026-12-21 with the reference renderer,
commit `aea31b3`, Lean 4.36.0, Linux aarch64, eight logical CPUs, in a
shared development workspace. Run `lake build demo-nes` first.

| Command | Work measured | Observed |
|---|---|---|
| `.lake/build/bin/demo-nes --headless` | 30 native-size steps including mock simulation and PCM | 7.38 ms mean, 8.90 ms maximum |
| `scripts/with-xvfb.sh .lake/build/bin/demo-nes --measure` | Native-size nonempty X11 submissions | 113 uploads in 1,993,936,251 ns, 17.80 ms per interval |
| `.lake/build/bin/demo-nes --toolkit-3x` | 10 changed 768×720 frames after warm-up | 2,362.88 ms median, 2,313.53–2,408.34 ms range |

X11 reports the time from first to last upload across 112 intervals.
This gives about 56.17 client submissions per second. It does not measure
scanout or vsync jitter.

The 3× probe generates the next indexed source before starting the
monotonic clock. Only `Runtime.step` is timed. The frame callback swaps in
those bytes, so the interval includes dispatch, palette expansion,
retention, layout, rendering and preparation of presentation data. It
excludes simulation, audio, display transport and the reference check.
After stopping the clock, the probe requires one frame message, an actual
publication with nonempty presentation data, and byte equality against
`Image.scaleNearest`. It discards one changed warm-up frame. Use
`--headless-3x` separately to include the mock core and PCM.

The ten toolkit samples in nanoseconds were
`2345677126, 2324942835, 2313529626, 2321958501, 2324694626, 2402015042, 2408337251, 2380079626, 2380583376, 2402240168`.
This single run supports no optimization claim. Phase 15 establishes the
controlled benchmark baseline. Phase 16 targets image kernels and phase
19 targets presentation pacing. [Plan §8](../../Plan.md) sets the S3
goals of at most 2 ms toolkit time and 1 ms p95 pacing jitter.

# The local X11 trust boundary

This inventory covers the Linux multi-window driver and the C-0 contract in
[Plan.md](../Plan.md#34-trust-boundary). It distinguishes Lean theorems about
returned values, executable capability checks, and code that still needs
manual review.

## What can leave the toolkit

[Runtime.stepWith](../LeanGtk/App/Runtime.lean) returns a new state and a
`HostOutput`. The same function serves startup, ordinary programs, retained
local state and retries. The toolkit has no file, socket, process or
environment operation. The following properties are checked in
[Footprint.lean](../LeanGtk/Proofs/Privacy/Footprint.lean).

* `host_footprint` reconstructs the complete native output. It contains pixel
  transfers, ordered command receipts, task and effect arrays projected from
  those receipts, cancellations, retry suffixes, input and message traces,
  errors, blocked slots, publication and frame flags, wake time and exit code.
  Native wire bytes are empty.
* `host_authority` traces each receipt to command processing. Privileged
  requests must match the original guarded command and an activation accepted
  by the ledger for that input.
* `display_footprint` describes the wire backend's outer output. It adds
  display bytes, upload counts, the batch of native outputs and polling
  controls. With `Empty` as the effect type, neither the effect array nor
  any receipt can carry an application effect.

The [X11 driver](../LeanGtk/Driver/Run.lean) runs every program through
[X11.Multi](../LeanGtk/Backend/X11/Multi.lean), sharing one socket and
one model across all the windows. The
[multi_display_footprint](../LeanGtk/Proofs/Privacy/MultiFootprint.lean)
theorem reconstructs the reviewed outer, window output, frame and receipt
fields from every possible batch. The task and effect projections retain
receipt order and window lifetime. An empty effect type excludes application
effects from both the projections and the receipts.

This theorem covers the output shape. The single-window `host_authority`
theorem above concerns `Runtime.stepWith`. Auditing the multi-window receipt
path also requires inspecting the shared command queue and retired-owner
handling in [Windows.lean](../LeanGtk/App/Windows.lean).
The driver processes application effects and pure tasks once in receipt order,
handles cancellations and feeds results back with their original owner and ID.
The runtime handles retries and serializes explicit clipboard commands.
URI launches, dialogs and outgoing drag requests remain host responsibilities.

The [selection transport](../LeanGtk/Backend/X11/SelectionWire.lean)
uses the same display connection. A write rechecks the window generation
and activation at handoff. Other X11 clients can request copied text while
the application owns the selection. A read requires an explicit command
and no activation token. Only complete, bounded UTF-8 reaches a live
window's paste callback. A refusal or timeout produces a denied receipt
and skips that callback. The driver ignores denied receipts. Protocol
errors can still close the connection. Application commands use
`CLIPBOARD`. The lower-level transport also supports `PRIMARY`.

Windows with file-drop handlers advertise XDND. The
[receiver](../LeanGtk/Backend/X11/XdndWire.lean) checks the selection
owner before and after conversion. Delivery requires an accepted Copy
drop over the same live target and a complete, bounded list of local
file URIs. The application receives validated path values. The toolkit
never opens them. A drop supplies no activation token. X11 messages
cannot establish that a physical user initiated the transfer. A host
that opens paths must enforce its own directory and symlink policy.

A host supplying its own effect interpreter to `Driver.run` must audit that
interpreter separately. The demos use an empty application effect type.

## Startup and runtime access

1. `Driver.run` uses the supplied display address or reads `DISPLAY`. The
   [startup parser](../LeanGtk/Backend/X11/Startup.lean) accepts local
   `:N[.S]` or `unix:N[.S]` addresses only. The driver connects to
   `/tmp/.X11-unix/XN` over a local Unix stream socket.
2. [Driver.credentials](../LeanGtk/Driver/Display.lean) uses an explicit
   authority path when supplied. An explicitly configured empty string
   selects anonymous setup. Otherwise, absent an explicit path, the driver
   reads `XAUTHORITY` and falls back to `HOME/.Xauthority` only when that
   variable is absent. It opens the chosen file read-only and reads up to
   16 MiB plus one byte for overflow detection, in chunks of at most 64 KiB.
   It queries the OS host name to prefer a matching local record over a
   wildcard record. Setup sends the selected 16-byte MIT-MAGIC-COOKIE-1
   credential to the display. Choose the display and authority source with
   care. The selected server receives this credential.
3. The build verifies and embeds six font files (2,360,400 bytes). At startup
   the driver copies Inter Regular, Inter SemiBold and JetBrains Mono Regular
   from linked data into Lean byte arrays and parses them. There is no
   runtime font search or font file read.
4. The driver reads the monotonic clock, polls the socket and exchanges X11
   packets. The connection carries setup, keyboard and modifier maps,
   resource data including `Xft.dpi`, window properties such as the title,
   events and pixel uploads. The host uses in-process references, tasks and
   synchronization. It closes the connection on return or exception.
5. The Counter demo accepts optional `--idle-test`, `--windows-test`,
   `--clipboard-owner`, `--clipboard-reader` and `--drop-test` arguments.
   The [file-drop test](../scripts/x11-drop.sh) uses a separate Xlib
   source on a private display and sends only test URIs.
   The [clipboard test](../scripts/x11-clipboard.sh) exchanges test strings
   between two Counter processes on a private display.
   The [two-window test](x11-windows.md) uses an external test
   peer on a private display. No peer code runs in the driver.
6. The pixel demo reads its duration argument and prints usage or measured
   submission statistics to standard output. Its rate counts complete client
   uploads, independent of display scanout.

The display server and window manager are untrusted peers. The C shim moves
bytes and reports readiness. Protocol decoding and budget checks run in Lean.
The server can see the window contents and provide input. The C-0 statement
does not promise confidentiality from that server or prove the honesty of
native events.

## Trusted code inventory

Physical lines include comments and blank lines. The counts below can be
reproduced after `lake build` from the repository root.

| Component | Lines | Responsibility |
| --- | ---: | --- |
| `LeanGtk/Driver/App.lean` | 7 | Program entry |
| `LeanGtk/Driver/Assets.lean` | 42 | Foreign access to linked bytes |
| `LeanGtk/Driver/Display.lean` | 31 | Startup authority reads |
| `LeanGtk/Driver/Posix.lean` | 78 | Socket lifetime and foreign declarations |
| `LeanGtk/Driver/Run.lean` | 140 | Driver loop and scheduling |
| **Lean driver total** | **298** | Plan budget 300 |
| `c/lgtk_posix.c` | 106 | Local socket, polling and clock, budget 200 |
| `c/lgtk_assets.c` | 20 | Copy from generated font tables |
| `scripts/embed-assets.py` | 55 | Build-time asset verification and generation |
| `.lake/build/c/lgtk_assets.inc` | 73,792 | Generated byte arrays and index, counted separately |
| Lean 4.36.0, build toolchain, libc and OS | — | Kernel, elaboration, compilation, runtime, linking and system services |

```sh
wc -l LeanGtk/Driver/*.lean
wc -l c/lgtk_posix.c c/lgtk_assets.c scripts/embed-assets.py .lake/build/c/lgtk_assets.inc
wc -c assets/fonts/*.ttf
```

## Reproducing the capability guard

Run `scripts/gate.sh`. It builds the targets and runs the test suites,
[safety scans](../scripts/check-hygiene.sh), planted violations, specification
checks and available probes. The scan rejects stale executable modules.

* The verified-tree environment scan checks declarations and generated
  helpers, including those unreachable from demos. The source guard checks
  layer imports. Driver and development modules are outside that proof base.
* `--host` examines all five driver modules, even unused definitions. The
  [capability list](../scripts/envscan.lean) restricts foreign declarations
  and calls to reviewed primitive names by module.
* `--demo` follows each shipped application's entry point and project startup
  functions, including reachable code in test modules. It checks executable
  bodies, implementation replacements and compiler recursion helpers.
  The root can enter the driver through an effectful `main`. Only
  `DemoPixels.main` gets the direct `IO.println` exception.
* The development tools `Snap` and `Fuzz` retain root I/O privileges. The
  test executable `TestsMain` is exempt. All other roots in `apps/` go
  through the strict demo policy. Run
  `scripts/test-hygiene.sh caps-demo caps-host` to exercise rejection of an
  environment read in a shipped entry point and unapproved driver output.

The guard checks Lean declarations and call edges. Reviewers must still
check arguments such as environment names, file paths and open modes, native
symbol bindings and C bodies. Compiler or runtime behavior, arbitrary native
code and application-supplied effect interpreters are outside its guarantee.

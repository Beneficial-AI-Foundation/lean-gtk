# Native calls in Hello on Linux/X11

The ordinary Hello executable has **no established camera restriction**. This inventory
covers the path to audit for [9a](../review/PLAN.md#9-native-boundary). It records
source review and static ELF inspection. It supplies no sandbox or live denial evidence.

## Artifact and scope

The local AArch64 Linux build inspected at source revision
`f92df0ba767cae7b6cc3926b261290b74c20c36d` used Lean 4.36.0.
The SHA-256 of `.lake/build/bin/demo-hello` was
`6745385ab399ff645015d8f9d5b79cc39d88852b98263106affd4877d657357c`.
Recompute these observations for a restricted artifact. A rebuild can change the digest.

```sh
artifact=.lake/build/bin/demo-hello
sha256sum "$artifact"
readelf -hld "$artifact"
nm --defined-only "$artifact" | grep ' T lgtk_'
nm -u "$artifact"
```

The interpreter was `/lib/ld-linux-aarch64.so.1`. Direct NEEDED entries were
`libc.so.6`, `libpthread.so.0`, `libdl.so.2`, `librt.so.1` and `libm.so.6`.
These names do not identify library contents. The tables account for all 34 exported
`T lgtk_*` symbols in that image, including optional paths and refusal stubs.
The binary also imports general-purpose functions such as `open`, `ioctl`, `recvmsg`,
`fork`, `execv`, `execvp` and `popen`. Presence alone does not establish invocation.
Absence of a named camera API would leave direct syscalls and delegated access open.

## Entry and decisions

The generated `.lake/build/ir/DemoHello.c` calls `lean_setup_args`, initializes runtime
and imported modules, marks initialization complete, starts the task manager on success,
runs the Lean entry and finalizes the manager. Errors reach `lean_io_result_show_error`
and exit code 1. The loader, initializers, runtime workers, standard streams and inherited
descriptors lie outside the verified program. Establish restrictions before loading any
app-controlled code. Do not rely on the Lean entry to sanitize its own environment.

[DemoHello](../apps/DemoHello.lean) supplies a view, a Boolean state and a button update
through App.simple. It sets a 300 × 196 logical window and a background. It supplies no
privileged IO handler. [App.run](../LeanGtk/Driver/App.lean) calls
[Driver.run](../LeanGtk/Driver/Run.lean) with Empty effects, ordinary routing, no late
handler and the default throwing effect handler. On Linux the host selects `.display`.
[Config](../LeanGtk/Backend/X11/Loop.lean) defaults to environment display and authority,
bundled fonts, **shared memory enabled**, vsync and latching off.
[XHost.connect and run](../LeanGtk/Backend/X11/Host.lean) enable XSETTINGS and XKB,
load startup resources, open the display and drive Multi.start and Multi.step.
Settings, monitor events, window manager interactions, selections and drag traffic share
the display connection. Command-free updates alone cannot establish wire silence.

The module column below refers to [envscan.grant and transport](../scripts/envscan.lean)
under LeanGtk.Driver. The scan constrains primitive references. The argument and lifetime
rules below come from reading callers and [shims](shims.md). Test the scan with
`scripts/check-hygiene.sh` and `scripts/test-hygiene.sh`. Neither establishes the runtime
values passed to permitted functions.

## The checked acquisition (rows 9b and 9b.shim)

Since 2026-12-29 one path is decided in Lean before anything is opened: the socket of the display together with
its authority file. It was chosen because every start on X11 uses it, also a restricted Hello, which has no bus,
no font folder and no shared memory. The socket carries everything else that Hello does, and the file is the
only one that Hello opens by a name from outside.

[NativeRequest](../LeanGtk/Backend/X11/NativeRequest.lean) takes the address, the setting, what the environment
says and the `Grant` of the launch. It answers with a refusal or with a `Request`, whose plan is at most one
`AuthorityRead` and then one `DisplayConnect`. Their constructors are private, and the driver functions
`readAuthority` and `Posix.openPlanned` take nothing else.
[The statements](../LeanGtk/Spec/Security/NativeRequests.lean) cover the ordinary start with each kind of second
connection, and the restricted start, scoped or by class.

| Start | Grant |
|---|---|
| `run`, `runWithBus`, `runWithPortals`, `runWithIBus` | `Grant.ordinary`: every local display, every file |
| `runRestricted`, scoped or `.classOnly` | the argument `native`, by default `Grant.ordinary` |
| `runSealed`, for `sealed-hello` in the [sandbox](restricted-linux.md) | `⟨.only number, .only file⟩`, from the arguments that the launcher writes |
| `Posix.connect`, `Posix.withSocket`, `Driver.credentials` (tests and tools) | `Grant.ordinary` |

**Not decided by it**, so each still rests on the review of its caller below:

* the desktop bus, the input method and the sound server, through the general `lgtk_connect`;
* shared memory, the wake-up pair and the font folder;
* which environment variables are read;
* what a path leads to. The Lean runtime opens the authority file, so a link is followed, and a pipe or a
  device is opened. The path is compared as text;
* who listens on the socket of the display, and the hard-coded folder `/tmp/.X11-unix`.

The compiler refuses `⟨…⟩`, `{…}` and the name of a private constructor in another module. Lean 4.36 accepts the
tactic `constructor` and a structure that extends the type, so `scripts/envscan.lean` also refuses every definition
outside `Tests` that uses a private constructor of another module. A `Request` made that way would still have to
prove that its grant has the display and the file.

The scan of the driver confines the foreign function to `Driver.Posix`, by its Lean name and not by the C symbol. It
does not say which grant a caller chooses: a module of the driver can ask with `Grant.ordinary`.

The symbol table above is that of the older artifact. A build of today also exports `lgtk_connect_display` and
`lgtk_seal_display`, and Hello no longer calls `lgtk_connect`.

## Startup grants and non-shim actions

| Module and caller | Arguments and operation | Owner, error and cleanup |
|---|---|---|
| Run.operations.defaultDisplay | IO.getEnv DISPLAY when no explicit display. [Startup.display](../LeanGtk/Backend/X11/Startup.lean) accepts up to 26 UTF-8 bytes, empty or unix host, number ≤ 2³²−1 and optional screen ≤ 255. | Host owns parsed values. Missing defaults to empty and invalid input fails startup. No descriptor. |
| [Display.authorityEnvironment](../LeanGtk/Driver/Display.lean), then the pure `Native.source` | IO.getEnv XAUTHORITY then HOME if unset. Explicit path overrides lookup. Otherwise use HOME plus /.Xauthority. Only explicit empty configuration requests anonymous access directly. | Missing HOME or missing default file permits anonymous setup. A missing named file fails. Environment strings are process inputs. |
| Display.readAuthority, only for an `AuthorityRead` of a checked plan | IO.FS.withFile in read mode and Handle.read chunks up to 65,536 bytes, checking displayReply with one extra byte for overflow. Std.Async.System.getHostName supplies the local name. Startup.authority selects a 16-byte MIT cookie for the display number, preferring local over wildcard. | Scoped file handle. Other IO, malformed data or missing match in an existing file fails startup. Setup sends the selected secret to the display. No erasure guarantee. A byte limit cannot prevent opening a device or blocking on a FIFO. |
| Run.operations.entropy | IO.getRandomBytes 16 for a service token only when requested by the optional bus loop. | Service owns bytes. Attempted service errors become failure results. No such peer in Hello. |
| [Worker.jobOps](../LeanGtk/Driver/Worker.lean), Run.host | Registry dispatches effects and may spawn, probe or cancel Lean Tasks. Deferred answers require a separate late handler. Hello supplies neither jobs nor such handlers. | Host reference retains registry for cleanup in finally. A task is runtime work, distinct from launching a child process. No process launcher is configured. |

## Linux shim calls on the display path

Symbol names omit the `lgtk_` prefix. [Posix](../LeanGtk/Driver/Posix.lean) owns a
socket and a mutex-protected closed flag shared across aliases. Data transfers and
waits borrow the descriptor under that lock. Native errors normally become IO errors
and unwind through withDisplay. See [common transport](../c/lgtk_posix_common.h)
and [Linux operations](../c/lgtk_posix.c).

| Symbol | Module, caller and accepted arguments | Native action, failure and cleanup |
|---|---|---|
| font_bytes | [Assets](../LeanGtk/Driver/Assets.lean), FontAsset.bytes via startupFonts, six linked face indices 0–5 | [Copy](../c/lgtk_assets.c) into a Lean-owned array. Invalid index returns empty. Bundled font parsing is checked in Lean. No file handle. |
| connect_display | XHost.acquire → Posix.withDisplay → openPlanned → openDisplay, only for a `DisplayConnect` of a checked plan. The argument is the display number as UInt32. | C adds the fixed path /tmp/.X11-unix/X, the decimal number and one NUL. AF_UNIX stream, nonblocking and close-on-exec. Close on failed connect, also after EINTR, which is not repeated. Return owned fd on success. The identity of the peer requires an independent control. |
| seal_display | Not called by Hello. `sealed-hello`: XHost.acquire → Posix.withSealedDisplay → sealDisplay, in the place of connect_display and with the same argument. | [Check](../c/lgtk_seal.c) that descriptor 3 is connected to this display and that the launcher's rules hold, set the second filter for all threads, return 3. Any failure throws and gives no descriptor. It opens nothing. A refusal on every system but aarch64 Linux. |
| connect | Not called by Hello. Posix.withBus, withOptionalBus and withSoundServer → openLocal → openFd, with the bytes of [socketName](../LeanGtk/Backend/Posix.lean). | As connect_display, but C accepts every address within sun_path. Reject empty or overlong name. |
| close | Posix.Socket.close → closeFd on a live owned fd | Set closed before close. Surface failure without retry on a possibly reused number. withDisplay closes in finally. |
| clock | Posix.now via Run.operations.clock | CLOCK_MONOTONIC in nanoseconds via UInt64. Throw on clock failure. No handle retained. |
| wait | Posix.Socket.wait → waitFine. Display fd, unused second slot all ones, output interest, timeout in ns up to 2³¹−1 ms or all ones for infinity. | ppoll. Interrupt returns flags for deadline recomputation. Invalid fd or other error fails. No new handle. Optional waitPair borrows two distinct locked fds. |
| recv | Posix.Socket.read, positive budget capped at 65,536 before conversion to UInt32 | recv into a Lean buffer. Retryable errors including interruption free the buffer and return none. Empty success means EOF. No ancillary descriptor extraction. |
| send | Posix.Socket.write, byte array and offset ≤ size, converted to USize | send remaining bytes with MSG_NOSIGNAL. Empty suffix or retryable error returns zero. Host tracks short writes. No ownership transfer of the array. |
| shm_create | [Shm](../LeanGtk/Driver/Shm.lean), Segment.create via operations.reserve, 1 through 2³¹−1 bytes after negotiation | [Create](../c/lgtk_shm.c) close-on-exec memfd, reserve storage and seal size changes and further seals. Failure closes fd and frees wrapper. External object finalizer closes local fd. Seals do not prevent writes. |
| shm_write | Shm.Segment.write via XHost.copies, offset ≤ 2³¹−1 and data fitting segment remainder | Borrow segment. Loop over pwrite, retry interruption. Range failure writes nothing. Later failure can leave a partial copy. Host reports failed fill. |
| shm_send | Shm.Segment.attach via Posix.Socket.attach and XHost.submit, nonempty attach packet on locked display fd | sendmsg with one SCM_RIGHTS fd on the first byte. Zero on retry, send suffix as ordinary bytes after progress. Server owns its duplicate independently. On reserve or attach error submit sends ordinary bytes and relies on server refusal for fallback. |

## Other linked paths

| Symbol | Caller and grant | Operation, owner and failure |
|---|---|---|
| read_fonts | [Fonts.fontCatalog](../LeanGtk/Driver/Fonts.lean) with optional directory, validated absolute path, suffix, UInt32 entry and byte budgets | Linux openat2, no symlinks, pin entries and check single-link regular files before reading through /proc/self/fd. Close pins, data fds and directory. Return owned arrays or fail the read. Hello grants no directory. |
| pair | Posix.withPair for an optional late wake-up | Nonblocking close-on-exec socketpair. Error throws. Both ends closed by nested finally around use. No late server here. |
| wait3 | Posix.Socket.waitThree via bell, distinct display, peer and wake fds, same ns limits as wait | Borrow ordered locks. ppoll reports interruption or throws as for wait. Requires peer and bell. |
| poll | Posix.Socket.poll or pollPair, one or two fds and bounded signed milliseconds or all ones | Borrow locked sockets. poll returns readiness or interrupt flags, throws on invalid fd or other error. Available in operations, ordinary XHost wait uses waitFine. |
| euid | Posix.withBus or withOptionalBus via operations.peer | Read effective uid for EXTERNAL authentication. No new handle. Optional bus open failure is reported to the caller. No bus in display mode. |
| win_lean_open, configure, room, close, next, wake, present, readback, copy, paste, files, dialog, chosen, appearance, ime, pointer, publish, request, now (all win_lean_ prefixed) | [Win](../LeanGtk/Driver/Win.lean) bindings for the Windows branch. No approved invocation on Linux. | All 19 [non-Windows stubs](../c/win/lgtk_win_lean.c) refuse every argument and acquire no resources. |

The generic connect and send shims also serve optional local peers. Posix.socketName
accepts an absolute path or abstract endpoint of 1–107 non-NUL bytes plus a marker.
Bus and sound wrappers scope successful connections with finally. Socket.writeChecked
revalidates a service write at offset zero under lock. Neither D-Bus, portal handlers,
IBus, AT-SPI nor a sound session is requested here. Wayland, AppKit and native sound
shims were absent from the exported lgtk set of this artifact.

## Calls for authentication, not linked by Hello

Only `Driver.Wayland.run` with `authentication` makes them, see [authentication.md](authentication.md).

| Symbol | Module, caller and accepted arguments | Native action, failure and cleanup |
|---|---|---|
| wl_lean_peer | [Wayland](../LeanGtk/Driver/Wayland.lean), once after connect, on the live endpoint | [getsockopt](../c/lgtk_wl_lean.c) with SO_PEERCRED on the borrowed descriptor. The answer is one number: the user of the process that listens in the upper half, the number of the process in the lower one. 0 if the kernel does not say. A closed endpoint throws. No new handle. |
| connect, pair, wait, recv, send, euid, close | [Authentication](../LeanGtk/Driver/Authentication.lean) through Posix.withBus and withPair: the fixed `/run/user/N/bus` for the check, then `/run/dbus/system_bus_socket` only after a yes. N is the user of the compositor, and the check wants it to be ours. | As above. One thread owns the sockets. A failure ends the connection and gives `unavailable`. The end of `run` waits for the thread, which gives the last messages up to 0.5 s. |
| IO.Process.getPID | Authentication, for the check that the bus counts processes as the kernel does | No handle. |

## Controls still required

* 9b binds the display number and the authority path to an external grant, see above.
  The launcher of [the sandbox](restricted-linux.md) chooses it for `sealed-hello`. For the
  other programs the default pins nothing. Even a
  correctly formatted path may resolve to a substituted peer or file.
* The runtime opens two rings of `io_uring` before `main`, one with a kernel thread. Such a ring goes around a
  sandbox that is closed later, see [the specification of the sandbox](restricted-linux.md).
* The sandbox of row 9c.launch has its attacks (`scripts/test-restricted.sh`) and its record
  (`scripts/profile-evidence.py`). Both are tested on one aarch64 machine only.
* The record has to have, and has for `sealed-hello`: resolved loader and library identities, launcher, policy, executable,
  configuration and environment. Check pre-main execution, inherited standard and
  extra handles, later descriptor acquisition, filesystem and device access, network
  and abstract sockets, brokers and child launch. Abort on setup failure. Socket
  close-on-exec only affects descriptors created with that flag.
* Record isolated positive and negative tests, sanitizer results and interruption
  paths separately. Restrict what a display peer can delegate. Receiving pixels
  from a peer is distinct from opening a camera. Other platforms and configurations
  require their own artifact and call reviews before any claim extends to them.

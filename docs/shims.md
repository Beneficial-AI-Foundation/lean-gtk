# The C shims: sanitizers, tests and review

Plan.md §3.4, §4.13 (tasks 21.2 and 21.2b). The shims are trusted: they
are tested and reviewed, not proved.

`scripts/sanitize.sh` builds the shims from source with ASan and UBSan
(`-fsanitize=address,undefined,float-cast-overflow -fno-sanitize-recover=all`) and runs
`Tests/Backend/*.c`. Its table maps every file and exported function to a test, and it fails if
a file under `c/` or an exported function has no entry. It also checks, with gcov on Linux and
llvm-cov on macOS, that each function that can run there was called. It prints what it cannot
run as SKIPPED and does not count it. A full check therefore needs a run on both systems; CI does
both. On Windows it goes to `scripts/sanitize-win.sh`, see [Windows](#windows).

**Leaks of C memory are looked for on Linux only.** The address sanitizer has no leak
detection on macOS and Windows, so nothing here says that the AppKit shim or the real AudioToolbox path is free of
leaks. Lean objects that are never released are found on all three systems.

Lean's allocator hides its memory from ASan: with the real runtime a write one byte past a
`ByteArray` went unnoticed. The script therefore links `Tests/Backend/LeanRuntime.c`, a
stand-in where each object is a block of its own and an object left at the exit is a failure.
`scripts/test-{posix,shm,wayland-lean,macos-driver}.sh` use the real runtime.
`Tests/Backend/Faults.c` makes chosen system calls and allocations fail (Linux).

## Windows

`scripts/sanitize-win.sh` builds `c/win` with the clang of CLANG64 and the same sanitizers and runs the tests
of `test-win.sh`, `test-win-sound.sh` and `test-win-posix.sh`. It takes about half a minute and runs in the
Windows job of CI. It first shows that four planted faults are caught, and ends with the lines that ran.

* ASan depends on the version of Windows. On our machine it starts only with
  `windows_hook_rtl_allocators=true`. With that, on the Windows Server 2025 of CI, every program that uses
  `user32.dll` ends before `main`, also one without code of ours (C0000142). The script asks a bare window which
  setting works: `true` on our machine, `false` in CI, and both runs are clean (2026-12-25). If none does, it says
  that ASan is SKIPPED, and all that uses windows or COM has UBSan only.
* On our machine too, ASan cannot run beside the real UI
  Automation and the real file dialogs: a program with no code of ours ends too, with a damaged heap. Those two
  tests have UBSan only.
* `WinUiaAlone.c` therefore plays Windows for `lgtk_uia.c`, under both sanitizers: random trees, elements that
  outlive them and the window, new trees in the middle of a call, failed allocations. It counts blocks, so a leak
  there is found. Four bugs planted in copies of the shim were caught (2026-12-24).
* `-fsanitize=function` is off, because every COM call goes through a table of another type.
* What it found: `lgtk_wasapi_lean.c` lost two strings for each refused sound call. `lean_string_append`
  only borrows its second argument. Fixed.

## Native macOS

`LGTK_SANITIZE=address,undefined,float-cast-overflow` makes `scripts/macos-build.sh`,
`macos-smoke.sh` and `macos-sound.sh` build the shims and their C clients with sanitizers, and
`sanitize.sh` runs the last two that way. The Lean clients are left out, because `leanc` has no
sanitizer runtime; `macos-lean.sh` refuses the variable for a native build. The flags are in
`scripts/macos-sanitize.sh`.

* The clients open small windows for a few seconds, so a WindowServer session is needed. The test
  build of the shim uses a pasteboard of its own and leaves the clipboard alone. The offline render
  is silent.
* No report is suppressed. `macos-smoke.sh` turns `strict_string_checks` off: with it, ASan rejects
  `strndup(p, n)` on `n` bytes without a NUL, which is legal and which CoreGraphics does when a file
  panel draws an icon. The shim calls no function that this option checks.
* Planted in a scratch copy and caught (task 21.2b): a reply and an accessibility action allocated
  one byte short, a readback of one row too many, an action freed twice, a shift by 32, and a sound
  ring of half its size. An event written one place too far in the ring was caught by the test, not
  by a sanitizer.

## Files

"Lines ran" was measured by gcov on Linux, and by llvm-cov on macOS 27 for the last three rows.

| File | Lines | Budget (Plan.md §3.4) | Tests in `Tests/Backend/` | Lines ran |
|---|---:|---|---|---|
| `c/lgtk_posix_common.h` | 169 | `lgtk_pair` about 15: has 20 | `Posix.c`, `ShimPaths.c` | all, but not the Darwin branch |
| `c/lgtk_posix.c` | 120 | 200; 289 with the shared header | `Posix.c`, `ShimPaths.c` | all |
| `c/lgtk_seal.c`, `.h` | 59, 101 | none given | `Seal.c`; `scripts/test-sealed-hello.sh`, without sanitizers | 17 of 32; the header has data only |
| `c/lgtk_launch.c` | 217 | none given | `Seal.c`; `scripts/test-sealed-hello.sh`, without sanitizers | 83 of 127 |
| `c/lgtk_shm.c` | 106 | "small" | `Shm.c`, `ShimPaths.c` | all but `visit`; also the refusals for other systems |
| `c/lgtk_wl.c`, `.h` | 241, 68 | "small" | `WaylandTransport.c`, `ShimPaths.c` | all |
| `c/lgtk_wl_lean.c` | 371 | none given | `WaylandLean.c`, `ShimPaths.c` | all but `visit` |
| `c/lgtk_assets.c` | 20 | none given | `Assets.c` | all |
| `c/macos/lgtk_audio.c`, `.h` | 263, 77 | 300 for the `.c` | `MacAudio.c`, on a fake AudioToolbox; `scripts/macos-fixtures/Offline.c`, on the real one | all; TSan in `scripts/test-macos-driver.sh` |
| `c/macos/lgtk_audio_lean.c` | 121 | none given | `MacAudioLean.c`, same fake | all but `visit` |
| `c/macos/lgtk_appkit_lean.c` | 232 | none given | `AppKitLean.c`, on stubs | all |
| `c/macos/lgtk_posix.c` | 71 | 200; 240 with the shared header | `Posix.c` | all |
| `c/macos/lgtk_appkit.m`, `.h` | 1058, 179 | 1500; **2506, over the budget,** with the header and the seven `.inc` files | `AppKit.c`; surfaces in `scripts/macos-fixtures/Surfaces.c` | 783 of 836; all exported functions |
| `c/macos/lgtk_ax.inc` | 198 | counted with the shim | `AppKit.c` | 141 of 169; the exported function |
| `c/macos/lgtk_menu.inc` | 110 | counted with the shim | `AppKit.c` | 77 of 77; it exports nothing |
| `c/macos/lgtk_drop.inc` | 267 | counted with the shim | `AppKit.c` | 185 of 186; it exports `lgtk_mac_drag_answer` |
| `c/macos/lgtk_screen.inc` | 85 | counted with the shim | `AppKit.c` | 61 of 62; the exported function |
| `c/macos/lgtk_ime.inc` | 394 | counted with the shim | `AppKit.c` | 305 of 307; the exported function |
| `c/macos/lgtk_pointer.inc` | 183 | counted with the shim | `AppKit.c` | 121 of 122; the exported function |
| `c/macos/lgtk_pinch.inc` | 58 | counted with the shim | `AppKit.c` | 31 of 31; it exports nothing |
| `c/win/lgtk_win.c`, `lgtk_win.h` | 1391 | 1,500 with the services | `Win.c`, `WinClipboard.c`, `WinDialog.c`, `WinAppearance.c`, `WinDeadKeys.c`, `WinIme.c`, `WinPointer.c`, `WinUia.c`, by `scripts/test-win.sh` | 980 of 1011 |
| `c/win/lgtk_uia.c`, `.h` | 679 | none was set; with the window 2,070 | `WinUiaAlone.c`; `WinUia.c`, with the UI Automation of Windows, by `scripts/test-win.sh` | 480 of 480 |
| `c/win/lgtk_win_lean.c` | 253 | counted with it | `WinLean.c`, by `scripts/test-win.sh`, as glue and as refusals | 68 of 77; on Linux and macOS it only refuses |
| `c/win/lgtk_wasapi.c`, `.h` | 319, 56 | 300 for the `.c` | `WinSound.c`, on a stand-in for the device and on the real one, by `scripts/test-win-sound.sh` | 230 of 231 |
| `c/win/lgtk_wasapi_lean.c` | 211 | none given | `WinSoundLean.c`, by the same script, as glue and as refusals | 77 of 78; on Linux and macOS it only refuses |
| `c/win/lgtk_posix.c` | 206 | none given | `WinPosix.c`, by `scripts/test-win-posix.sh`; the font reader also in the suite `font.directory` | 133 of 134, before `lgtk_connect_display` |

The functions of each file are in the table at the top of `scripts/sanitize.sh`.

## Budget excesses, for a decision

* `LeanGtk/Driver/Audio.lean`: within its 150 lines since 22.10 (136; `AudioSession.lean`, with the
  worker, has 58). `DeviceAudio.lean`, the driver of macOS and Windows, has 156, of which 94 are code.
* `c/win/lgtk_wasapi.c`: 319 lines against 300. The rest is the change to another device.
* `LeanGtk/Driver/`: 2168 lines against 300; 1730 without the five sound modules (438).
  It holds the wake-up pair, the nanosecond wait, shared memory, and the macOS, Windows and Wayland
  drivers. The plan does not say which files are "the IO loop".
* `c/lgtk_posix.c` is within its budget alone, but at 289 lines over it with the shared header;
  so is `c/macos/lgtk_posix.c`, at 240.

* `c/lgtk_launch.c` and `c/lgtk_seal.c`, `.h` (377 lines, row 9c.launch) came after the plan, which gives them no
  budget. About 70 lines are SHA-256 and 50 the two filter tables. `LeanGtk/Driver/` grew by 88 lines.

## The sandbox

[The page](restricted-linux.md) says what `c/lgtk_launch.c` and `c/lgtk_seal.c` do. Both compile to refusals for every
system but aarch64 Linux, and `scripts/sanitize.sh` runs these refusals too.

* **With sanitizers** (`Seal.c`): both filter tables in an interpreter, with each constant and each jump changed, SHA-256
  against Python's `hashlib`, the checks of arguments and streams, the launcher up to a display that does not exist, and each
  check of the seal in a process of its own. The complete seal is set there as well, on two threads.
* **SKIPPED with sanitizers:** the launcher after the display, and the program under the filters. The runtimes of ASan
  and gcov make calls that the filters refuse, and a sealed process cannot write its counts. So these lines count as
  not run. `scripts/test-sealed-hello.sh` runs them in the real binaries, with one start for each failed step, and
  `scripts/test-restricted.sh` attacks them there.

## The socket of the display

`lgtk_connect_display` takes a `uint32_t` and no address (review/PLAN.md, row 9b.shim). The path is fixed text
with the number in it, so a caller with a wrong number reaches another display of this machine at most, and no
other socket. The decision about the number is made in Lean, in `Backend/X11/NativeRequest.lean`.

* **Sizes.** Lean proves that the number fits 32 bits before it is converted. The buffer holds the text and ten
  digits, and a static assertion compares it with `sun_path`.
* **Failure.** Each path after `socket` closes the descriptor and gives the errno of the call that failed, not of
  `close`. `ShimPaths.c` checks this for `EMFILE`, `EINTR`, `EAGAIN`, `ECONNREFUSED` and `EACCES`. Another check lets
  `close` fail too.
* **Interruption.** An interrupted `connect` ends the start with `EINTR`. It is not repeated: the socket does not
  block, so Linux and Darwin have no wait there that a signal could interrupt.
* **Address.** `ShimPaths.c` looks at the bytes that reach `connect` for six numbers, among them the largest.
  `Tests/Driver/Display.lean` checks the same names in `Posix.displayName`.

`lgtk_connect` still takes any address of 1 to 108 bytes. The desktop bus, the input method and the sound server
use it, each with an address that Lean has checked, but without a grant.

## Review

All files were read by hand. No defect that the Lean drivers can reach was found, and that review
changed no shim. Observations, none fixed:

1. `lgtk_poll` with 2^31 to 2^32 - 2 ms casts to a negative `int` and waits without limit,
   where `lgtk_wait` refuses. `Backend.Posix.timeout` never passes such a value. A refusal
   would change the function for its Lean caller, so it needs a decision.
2. `lgtk_recv` with a count of 0 gives empty bytes, which mean end of stream. `Socket.read`
   refuses 0.
3. After a refused pause or flush, the text from `lgtk_audio_lean.c` shows the first OSStatus
   since the stream was opened, which can be an older one.
4. `lgtk_wl.c` reports an interrupted `pread` or `pwrite` as an error, where `lgtk_shm.c`
   retries `pwrite`. It uses them on memory files only.

## Cannot be tested

* `visit` in three files: only the runtime calls it, and it does nothing.
* Exhausted memory inside Lean's allocator: the runtime ends the process.

## Not covered on macOS

The sanitizers have not seen these parts of the AppKit shim, all of them callbacks or failures of
the system:

* The callbacks for pointer, keyboard, wheel and window events and for a request to quit. The test
  makes key presses, key releases and clicks for the input methods, and no other input events.
* The callbacks that only an assistive client makes: hit testing, the focused element, increment and
  decrement, custom actions.
* The path of a file that was chosen in a panel. The test cancels every panel.
* Refusals by the system: no memory, a surface of another shape, a thread that does not start.

Covering the first three needs more test hooks in the shim (`LGTK_TEST`).

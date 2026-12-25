# The C shims: sanitizers, tests and review

Plan.md §3.4, §4.13 (tasks 21.2 and 21.2b). The shims are trusted: they
are tested and reviewed, not proved.

`scripts/sanitize.sh` builds the shims from source with ASan and UBSan
(`-fsanitize=address,undefined,float-cast-overflow -fno-sanitize-recover=all`) and runs
`Tests/Backend/*.c`. Its table maps every file and exported function to a test, and it fails if
a file under `c/` or an exported function has no entry. It also checks, with gcov on Linux and
llvm-cov on macOS, that each function that can run there was called. It prints what it cannot
run as SKIPPED and does not count it. A full check therefore needs a run on both systems; CI does
both.

**Leaks of C memory are looked for on Linux only.** Apple's address sanitizer has no leak
detection, so nothing here says that the AppKit shim or the real AudioToolbox path is free of
leaks. Lean objects that are never released are found on both systems.

Lean's allocator hides its memory from ASan: with the real runtime a write one byte past a
`ByteArray` went unnoticed. The script therefore links `Tests/Backend/LeanRuntime.c`, a
stand-in where each object is a block of its own and an object left at the exit is a failure.
`scripts/test-{posix,shm,wayland-lean,macos-driver}.sh` use the real runtime.
`Tests/Backend/Faults.c` makes chosen system calls and allocations fail (Linux).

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
| `c/lgtk_posix_common.h` | 113 | `lgtk_pair` about 15: has 20 | `Posix.c`, `ShimPaths.c` | all, but not the Darwin branch |
| `c/lgtk_posix.c` | 128 | 200; 241 with the shared header | `Posix.c`, `ShimPaths.c` | all |
| `c/lgtk_shm.c` | 106 | "small" | `Shm.c`, `ShimPaths.c` | all but `visit`; also the refusals for other systems |
| `c/lgtk_wl.c`, `.h` | 171, 48 | "small" | `WaylandTransport.c`, `ShimPaths.c` | all |
| `c/lgtk_wl_lean.c` | 221 | none given | `WaylandLean.c`, `ShimPaths.c` | all but `visit` |
| `c/lgtk_assets.c` | 20 | none given | `Assets.c` | all |
| `c/macos/lgtk_audio.c`, `.h` | 263, 77 | 300 for the `.c` | `MacAudio.c`, on a fake AudioToolbox; `scripts/macos-fixtures/Offline.c`, on the real one | all; TSan in `scripts/test-macos-driver.sh` |
| `c/macos/lgtk_audio_lean.c` | 121 | none given | `MacAudioLean.c`, same fake | all but `visit` |
| `c/macos/lgtk_appkit_lean.c` | 184 | none given | `AppKitLean.c`, on stubs | all |
| `c/macos/lgtk_posix.c` | 68 | 200; 181 with the shared header | `Posix.c` | all |
| `c/macos/lgtk_appkit.m`, `.h` | 802, 117 | 1500; 1117 with the header and `lgtk_ax.inc` | `AppKit.c`; surfaces in `scripts/macos-fixtures/Surfaces.c` | 558 of 654; all exported functions |
| `c/macos/lgtk_ax.inc` | 198 | counted with the shim | `AppKit.c` | 141 of 169; the exported function |
| `c/win/lgtk_win.c`, `lgtk_win.h` | 1250 | 1,500 with the services | `Win.c`, `WinClipboard.c`, `WinDialog.c`, `WinAppearance.c`, `WinDeadKeys.c`, `WinIme.c`, `WinUia.c`, by `scripts/test-win.sh` | not measured; no sanitizer yet (task 22.14) |
| `c/win/lgtk_uia.c`, `.h` | 679 | none was set; with the window 1,917 | `WinUia.c`, with the UI Automation of Windows, by `scripts/test-win.sh` | not measured; no sanitizer yet (task 22.14) |
| `c/win/lgtk_win_lean.c` | 228 | counted with it | `WinLean.c`, by `scripts/test-win.sh`, as glue and as refusals | the same; on Linux and macOS it only refuses |
| `c/win/lgtk_wasapi.c`, `.h` | 319, 56 | 300 for the `.c` | `WinSound.c`, on a stand-in for the device and on the real one, by `scripts/test-win-sound.sh` | not measured; no sanitizer yet (task 22.14) |
| `c/win/lgtk_wasapi_lean.c` | 195 | none given | `WinSoundLean.c`, by the same script, as glue and as refusals | the same; on Linux and macOS it only refuses |
| `c/win/lgtk_posix.c` | 197 | none given | `WinPosix.c`, by `scripts/test-win-posix.sh`; the font reader in the suite `font.directory` | not measured; no sanitizer yet (task 22.14) |

The functions of each file are in the table at the top of `scripts/sanitize.sh`.

## Budget excesses, for a decision

* `LeanGtk/Driver/Audio.lean`: within its 150 lines since 22.10 (136; `AudioSession.lean`, with the
  worker, has 58). `DeviceAudio.lean`, the driver of macOS and Windows, has 156, of which 94 are code.
* `c/win/lgtk_wasapi.c`: 319 lines against 300. The rest is the change to another device.
* `LeanGtk/Driver/`: 839 lines against 300; 401 without the five sound modules (438).
  It holds the wake-up pair, the nanosecond wait, shared memory, and the macOS and Wayland
  drivers. The plan does not say which files are "the IO loop".
* `c/lgtk_posix.c` is within its budget alone, but at 241 lines over it with the shared header.

## Review

All files were read by hand. No defect that the Lean drivers can reach was found, and no shim
was changed. Observations, none fixed:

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
  makes no input events.
* The callbacks that only an assistive client makes: hit testing, the focused element, increment and
  decrement, custom actions.
* The path of a file that was chosen in a panel. The test cancels every panel.
* Refusals by the system: no memory, a surface of another shape, a thread that does not start.

Covering the first three needs more test hooks in the shim (`LGTK_TEST`).

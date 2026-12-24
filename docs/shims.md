# The C shims: sanitizers, tests and review

Plan.md §3.4, §4.13 (task 21.2, unfinished: see the last section). The shims are trusted: they
are tested and reviewed, not proved.

`scripts/sanitize.sh` builds the shims from source with ASan and UBSan
(`-fsanitize=address,undefined,float-cast-overflow -fno-sanitize-recover=all`) and runs
`Tests/Backend/*.c`. Its table maps every file and exported function to a test, and it fails if
a file under `c/` or an exported function has no entry. On Linux it also checks with gcov
that each function that can run there was called, and finds leaked C memory. It prints what it
cannot run as SKIPPED and does not count it.

Lean's allocator hides its memory from ASan: with the real runtime a write one byte past a
`ByteArray` went unnoticed. The script therefore links `Tests/Backend/LeanRuntime.c`, a
stand-in where each object is a block of its own and an object left at the exit is a failure.
`scripts/test-{posix,shm,wayland-lean,macos-driver}.sh` use the real runtime.
`Tests/Backend/Faults.c` makes chosen system calls and allocations fail (Linux).

## Files

"Lines ran" was measured by gcov on Linux.

| File | Lines | Budget (Plan.md §3.4) | Tests in `Tests/Backend/` | Lines ran |
|---|---:|---|---|---|
| `c/lgtk_posix_common.h` | 113 | `lgtk_pair` about 15: has 20 | `Posix.c`, `ShimPaths.c` | all, but not the Darwin branch |
| `c/lgtk_posix.c` | 128 | 200; 241 with the shared header | `Posix.c`, `ShimPaths.c` | all |
| `c/lgtk_shm.c` | 106 | "small" | `Shm.c`, `ShimPaths.c` | all but `visit`; also the refusals for other systems |
| `c/lgtk_wl.c`, `.h` | 171, 48 | "small" | `WaylandTransport.c`, `ShimPaths.c` | all |
| `c/lgtk_wl_lean.c` | 221 | none given | `WaylandLean.c`, `ShimPaths.c` | all but `visit` |
| `c/lgtk_assets.c` | 20 | none given | `Assets.c` | all |
| `c/macos/lgtk_audio.c`, `.h` | 263, 77 | 300 for the `.c` | `MacAudio.c`, on a fake AudioToolbox | all; TSan in `scripts/test-macos-driver.sh` |
| `c/macos/lgtk_audio_lean.c` | 121 | none given | `MacAudioLean.c`, same fake | all but `visit` |
| `c/macos/lgtk_appkit_lean.c` | 184 | none given | `AppKitLean.c`, on stubs | all |
| `c/macos/lgtk_posix.c` | 68 | 200; 181 with the shared header | `Posix.c` | not run: needs macOS |
| `c/macos/lgtk_appkit.m`, `.h` | 799, 117 | 1500; 1114 with the header and `lgtk_ax.inc` | `AppKit.c`; surfaces in `scripts/macos-fixtures/Surfaces.c` | no sanitizer build |
| `c/macos/lgtk_ax.inc` | 198 | counted with the shim | `AppKit.c` | no sanitizer build |

The functions of each file are in the table at the top of `scripts/sanitize.sh`.

## Budget excesses, for a decision

* `LeanGtk/Driver/Audio.lean`: 181 lines against 150. 102 are code; most of the rest describes
  the threads and the shutdown. In the ledger since task 20.16.
* `LeanGtk/Driver/`: 727 lines against 300; 399 without the two sound drivers (181 and 147).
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

## To do

1. Native macOS part of `scripts/sanitize.sh`: let `scripts/macos-build.sh`, `macos-smoke.sh`
   and `macos-sound.sh` take `LGTK_SANITIZE=address,undefined,float-cast-overflow`. In that mode
   build only the C clients (`AppKit.c`, `Surfaces.c`, `Offline.c`), because `leanc` has no
   sanitizer runtime. Then call them from the script and remove the SKIPPED case for macOS.
2. More error paths in `Tests/Backend/AppKit.c`: EDEADLK on the main thread, the full event
   queue (ENOBUFS), malformed accessibility trees, invalid UTF-8, bad transfer arguments.
3. Add the script to the macOS job of `ci.yml`. The Darwin parts of `Posix.c` and `Shm.c`, and
   the script itself, have never run on macOS.
4. Leaks of C memory on macOS are not looked for.

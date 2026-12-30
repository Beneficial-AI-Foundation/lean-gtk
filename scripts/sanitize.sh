#!/usr/bin/env bash
# Every C and Objective-C file under c/ with the address and undefined-behaviour sanitizers
# (Plan.md §3.4, §4.13; docs/shims.md says what the tests cannot reach).
#   scripts/sanitize.sh [--table]    (--table: part 1 only, which works on every system)
# 1. Every file under c/ and every function that it exports must be in the table below, with a
#    test that names it. A new shim or function without an entry fails.
# 2. The tests of Tests/Backend run with the shims built from source. Those that use Lean objects
#    link Tests/Backend/LeanRuntime.c in place of Lean's runtime, whose allocator hides its
#    memory from the sanitizers; a Lean object that is never released is a failure too.
# 3. On macOS the C clients of scripts/macos-smoke.sh and macos-sound.sh run as well, with the shims
#    on the real AppKit and AudioToolbox. They open small windows for a few seconds and leave the
#    clipboard alone.
# 4. With gcov (GCC) or llvm-cov (macOS), every function of the table that can run here must have
#    been called.
# On Windows scripts/sanitize-win.sh does the same for c/win.
# Parts for the other platform are printed as SKIPPED and never count as passed. Needs no build
# by lake and no sound server, and a display only on macOS. Leaks of C memory are found on Linux
# only.
# The thread sanitizer for the sound shim is in scripts/test-macos-driver.sh.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
[ "${1:-}" = --table ] || case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*)
  exec scripts/sanitize-win.sh "$@" ;;
esac

# FILE | PLATFORM | EXPORTED FUNCTIONS | TESTS. Each function is called by at least one test of
# its row. PLATFORM is where the row can run: linux, macos, both of them, or windows. The tests of
# a windows row run with sanitizers in scripts/sanitize-win.sh, to which this script goes on Windows, and
# without them in scripts/test-win-*.sh.
table() {
  cat <<'TABLE'
c/lgtk_posix_common.h       | both  | lgtk_connect lgtk_connect_display lgtk_close lgtk_pair lgtk_recv lgtk_send lgtk_euid lgtk_poll lgtk_wait lgtk_wait3 lgtk_clock | Posix.c ShimPaths.c
c/lgtk_posix.c              | linux | lgtk_read_fonts | Posix.c ShimPaths.c
c/lgtk_seal.h               | linux | | Seal.c
c/lgtk_seal.c               | linux | lgtk_seal_display | Seal.c
c/lgtk_launch.c             | linux | main | Seal.c
c/lgtk_shm.c                | both  | lgtk_shm_create lgtk_shm_write lgtk_shm_send | Shm.c ShimPaths.c
c/lgtk_assets.c             | both  | lgtk_font_bytes | Assets.c
c/lgtk_wl.h                 | linux | | WaylandTransport.c
c/lgtk_wl.c                 | linux | lgtk_wl_discard lgtk_wl_send lgtk_wl_recv lgtk_wl_take_bytes lgtk_wl_pool_create lgtk_wl_pool_write lgtk_wl_pool_destroy lgtk_wl_pipe lgtk_wl_pipe_read lgtk_wl_sink_prepare lgtk_wl_sink_write | WaylandTransport.c ShimPaths.c
c/lgtk_wl_lean.c            | linux | lgtk_wl_lean_open lgtk_wl_lean_close lgtk_wl_lean_peer lgtk_wl_lean_poll lgtk_wl_lean_recv lgtk_wl_lean_take lgtk_wl_lean_alloc lgtk_wl_lean_write lgtk_wl_lean_dispose lgtk_wl_lean_send lgtk_wl_lean_pipe lgtk_wl_lean_pipe_read lgtk_wl_lean_pipe_drop lgtk_wl_lean_sink lgtk_wl_lean_sink_write lgtk_wl_lean_sink_close | WaylandLean.c ShimPaths.c
c/macos/lgtk_audio.h        | both  | | MacAudio.c
c/macos/lgtk_audio.c        | both  | lgtk_audio_open lgtk_audio_write lgtk_audio_status lgtk_audio_pause lgtk_audio_flush lgtk_audio_close lgtk_audio_render | MacAudio.c Offline.c
c/macos/lgtk_audio_lean.c   | both  | lgtk_audio_lean_open lgtk_audio_lean_write lgtk_audio_lean_status lgtk_audio_lean_pause lgtk_audio_lean_flush lgtk_audio_lean_close | MacAudioLean.c
c/macos/lgtk_appkit_lean.c  | both  | lgtk_mac_lean_open lgtk_mac_lean_close lgtk_mac_lean_configure lgtk_mac_lean_room lgtk_mac_lean_next lgtk_mac_lean_wake lgtk_mac_lean_present lgtk_mac_lean_readback lgtk_mac_lean_surface_busy lgtk_mac_lean_surface_create lgtk_mac_lean_surface_write lgtk_mac_lean_surface_show lgtk_mac_lean_surface_clear lgtk_mac_lean_service lgtk_mac_lean_now lgtk_mac_lean_transfer lgtk_mac_lean_ax lgtk_mac_lean_drag_answer lgtk_mac_lean_fullscreen lgtk_mac_lean_ime lgtk_mac_lean_pointer | AppKitLean.c
c/macos/lgtk_posix.c        | macos | lgtk_read_fonts | Posix.c
c/macos/lgtk_appkit.h       | macos | | AppKit.c
c/macos/lgtk_appkit.m       | macos | lgtk_mac_record lgtk_mac_next lgtk_mac_wake lgtk_mac_service lgtk_mac_now lgtk_mac_transfer lgtk_mac_open lgtk_mac_close lgtk_mac_configure lgtk_mac_room lgtk_mac_present lgtk_mac_readback main | AppKit.c
c/macos/lgtk_appkit.m       | macos | lgtk_mac_surface_busy lgtk_mac_surface_create lgtk_mac_surface_write lgtk_mac_surface_show lgtk_mac_surface_clear | Surfaces.c
c/macos/lgtk_ax.inc         | macos | lgtk_mac_ax | AppKit.c
c/macos/lgtk_menu.inc       | macos | | AppKit.c
c/macos/lgtk_drop.inc       | macos | lgtk_mac_drag_answer | AppKit.c
c/macos/lgtk_screen.inc     | macos | lgtk_mac_fullscreen | AppKit.c
c/macos/lgtk_ime.inc        | macos | lgtk_mac_ime | AppKit.c
c/macos/lgtk_pointer.inc    | macos | lgtk_mac_pointer | AppKit.c
c/macos/lgtk_pinch.inc      | macos | | AppKit.c
c/win/lgtk_win.h            | windows | | Win.c
c/win/lgtk_win.c            | windows | lgtk_win_open lgtk_win_configure lgtk_win_files lgtk_win_room lgtk_win_close lgtk_win_next lgtk_win_wake lgtk_win_present lgtk_win_readback lgtk_win_now | Win.c
c/win/lgtk_win.c            | windows | lgtk_win_copy lgtk_win_paste | WinClipboard.c
c/win/lgtk_win.c            | windows | lgtk_win_dialog lgtk_win_chosen | WinDialog.c
c/win/lgtk_win.c            | windows | lgtk_win_appearance | WinAppearance.c
c/win/lgtk_win.c            | windows | lgtk_win_ime | WinIme.c
c/win/lgtk_win.c            | windows | lgtk_win_pointer | WinPointer.c
c/win/lgtk_win.c            | windows | lgtk_win_publish lgtk_win_request | WinUia.c
c/win/lgtk_uia.h            | windows | | WinUia.c
c/win/lgtk_uia.c            | windows | lgtk_uia_start lgtk_uia_answer lgtk_uia_replace lgtk_uia_news lgtk_uia_end | WinUia.c WinUiaAlone.c
c/win/lgtk_win_lean.c       | windows | lgtk_win_lean_open lgtk_win_lean_configure lgtk_win_lean_copy lgtk_win_lean_paste lgtk_win_lean_files lgtk_win_lean_dialog lgtk_win_lean_chosen lgtk_win_lean_appearance lgtk_win_lean_ime lgtk_win_lean_pointer lgtk_win_lean_publish lgtk_win_lean_request lgtk_win_lean_room lgtk_win_lean_close lgtk_win_lean_next lgtk_win_lean_wake lgtk_win_lean_present lgtk_win_lean_readback lgtk_win_lean_now | WinLean.c
c/win/lgtk_wasapi.h         | windows | | WinSound.c
c/win/lgtk_wasapi.c         | windows | lgtk_wasapi_open lgtk_wasapi_write lgtk_wasapi_status lgtk_wasapi_pause lgtk_wasapi_flush lgtk_wasapi_close | WinSound.c
c/win/lgtk_wasapi_lean.c    | windows | lgtk_wasapi_lean_open lgtk_wasapi_lean_write lgtk_wasapi_lean_status lgtk_wasapi_lean_pause lgtk_wasapi_lean_flush lgtk_wasapi_lean_close lgtk_wasapi_lean_bell lgtk_wasapi_lean_ring lgtk_wasapi_lean_wait | WinSoundLean.c
c/win/lgtk_posix.c          | windows | lgtk_connect lgtk_connect_display lgtk_pair lgtk_close lgtk_recv lgtk_send lgtk_poll lgtk_wait lgtk_wait3 lgtk_euid lgtk_read_fonts lgtk_shm_create lgtk_shm_write lgtk_shm_send lgtk_clock | WinPosix.c
TABLE
}

tmp="$(mktemp -d /tmp/lgtk-sanitize.XXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
table > "$tmp/table"
system="$(uname -s)"
include="$(lean --print-prefix)/include"
mkdir "$tmp/objects" "$tmp/files"
export ASAN_OPTIONS=strict_string_checks=1:detect_stack_use_after_return=1
export UBSAN_OPTIONS=print_stacktrace=1
flags=(-std=c11 -g -O1 -U_FORTIFY_SOURCE -fno-omit-frame-pointer -pthread -Wall -Wextra -Werror
  -fsanitize=address,undefined,float-cast-overflow -fno-sanitize-recover=all
  -Ic -Ic/macos "-I$tmp" -isystem "$include")
coverage=0
if [[ "$system" == Linux ]]; then
  ASAN_OPTIONS+=:detect_leaks=1
  # GCC's own gcov only: that of another compiler does not read these files.
  if "${CC:-cc}" --version | grep -q 'Free Software Foundation' && command -v gcov >/dev/null; then
    coverage=1
    flags+=(--coverage -fprofile-abs-path)
  fi
elif xcrun --find llvm-cov >/dev/null 2>&1 && xcrun --find llvm-profdata >/dev/null 2>&1; then
  coverage=1
  flags+=(-fprofile-instr-generate -fcoverage-mapping -fprofile-update=atomic)
fi
# Where a program goes that is not counted. Without a name it would write into this directory.
export LLVM_PROFILE_FILE="$tmp/uncounted.profraw"

echo "== the table"
# PLATFORM of this machine, then each test that ran; with --symbols, `nm` output on stdin.
cat > "$tmp/check.py" <<'PY'
import json
import os
import re
import subprocess
import sys

here, table = sys.argv[2], []
for line in open(sys.argv[3], encoding="utf-8"):
    path, platform, functions, tests = (x.strip() for x in line.split("|"))
    table.append((path, platform, functions.split(), tests.split()))
bad = []


def source(name):
    for d in ("Tests/Backend", "scripts/macos-fixtures"):
        if os.path.exists(f"{d}/{name}"):
            return open(f"{d}/{name}", encoding="utf-8").read()
    bad.append(f"no test {name}")
    return ""


def exported(path):
    """Functions with external linkage that are defined at the left margin."""
    text = re.sub(r"/\*.*?\*/", "", open(path, encoding="utf-8").read(), flags=re.S)
    for m in re.finditer(r"^(?!static\b|extern\b|typedef\b|return\b|#)[A-Za-z_][\w \t*]*?\b(\w+)\s*\(", text, re.M):
        depth, i = 0, m.end() - 1
        while i < len(text):
            depth += {"(": 1, ")": -1}.get(text[i], 0)
            i += 1
            if not depth:
                break
        if text[i:].lstrip().startswith("{") and not m[1].startswith("lgtk_test_"):
            yield m[1]


def static():
    files = {os.path.join(d, f).replace(os.sep, "/") for d, _, names in os.walk("c") for f in names}
    listed = {row[0] for row in table}
    bad.extend(f"{f} is not in the table" for f in sorted(files - listed))
    bad.extend(f"{f} is in the table but does not exist" for f in sorted(listed - files))
    count = 0
    for path in sorted(files & listed):
        found = set(exported(path))
        want = {f for row in table if row[0] == path for f in row[2]}
        bad.extend(f"{path}: {f} has no entry" for f in sorted(found - want))
        bad.extend(f"{path}: {f} is in the table but is not defined there" for f in sorted(want - found))
        count += len(want)
    for path, _, functions, tests in table:
        texts = [source(t) for t in tests]
        for f in functions:
            if not any(re.search(rf"\b{f}\s*\(", t) for t in texts):
                bad.append(f"{path}: no test of its row calls {f}")
    print(f"  {len(files)} files, {count} exported functions, each with a test")


def symbols():
    """What the compiler exports, in case the reading of the source above misses one."""
    known = {f for row in table for f in row[2]}
    for line in sys.stdin:
        name = line.split()[-1].removeprefix("_") if line.split() else ""
        if name.startswith("lgtk_") and name not in known:
            bad.append(f"the object files export {name}, which has no entry")


def llvm(where, called, lines):
    """Counts of each program NAME that left NAME.profraw, as lcov records."""
    for raw in (os.path.join(d, f) for d, _, names in os.walk(where) for f in names if f.endswith(".profraw")):
        program = raw.removesuffix(".profraw")
        data = program + ".profdata"
        subprocess.run(["xcrun", "llvm-profdata", "merge", raw, "-o", data], check=True)
        out = subprocess.run(["xcrun", "llvm-cov", "export", "-format=lcov", program,
                              f"-instr-profile={data}"], check=True, capture_output=True).stdout
        path = ""
        for record in out.decode().splitlines():
            kind, _, rest = record.partition(":")
            if kind == "SF":
                path = os.path.relpath(os.path.realpath(rest))
            elif path.startswith("c/") and kind == "FNDA":
                count, name = rest.split(",", 1)
                called[path, name] = called.get((path, name), 0) + int(count)
            elif path.startswith("c/") and kind == "DA":
                line, count = map(int, rest.split(",")[:2])
                of = lines.setdefault(path, {})
                of[line] = of.get(line, 0) + count


def spans(numbers):
    """1 2 3 7 as 1-3 7."""
    out = []
    for n in numbers:
        if out and out[-1][1] == n - 1:
            out[-1][1] = n
        else:
            out.append([n, n])
    return " ".join(str(a) if a == b else f"{a}-{b}" for a, b in out)


def ran():
    tests, called, lines = set(sys.argv[5:]), {}, {}
    if sys.argv[4] != "-" and here == "macos":
        llvm(sys.argv[4], called, lines)
    elif sys.argv[4] != "-":
        data = [os.path.join(d, f) for d, _, names in os.walk(sys.argv[4]) for f in names if f.endswith(".gcda")]
        out = subprocess.run(["gcov", "--json-format", "--stdout", *data], check=True, capture_output=True).stdout
        for doc in out.decode().splitlines():
            for f in json.loads(doc)["files"]:
                path = os.path.relpath(f["file"])
                if not path.startswith("c/"):
                    continue
                for g in f["functions"]:
                    key = path, g["name"]
                    called[key] = called.get(key, 0) + g["execution_count"]
                for l in f["lines"]:
                    of = lines.setdefault(path, {})
                    of[l["line_number"]] = of.get(l["line_number"], 0) + l["count"]
    passed = skipped = 0
    for path, platform, functions, wanted in table:
        if platform not in (here, "both"):
            print(f"  SKIPPED {path}: needs {dict(macos='macOS', linux='Linux', windows='Windows')[platform]} ({len(functions)} functions)")
            skipped += len(functions)
            continue
        if not tests & set(wanted):
            bad.append(f"{path}: none of its tests ran here")
        if called:
            for f in functions:
                if not called.get((path, f)):
                    bad.append(f"{path}: {f} was never called")
        passed += len(functions)
        of = lines.pop(path, None)
        if of:
            missed = sorted(n for n, c in of.items() if not c)
            print(f"  {path}: {len(of) - len(missed)} of {len(of)} lines ran" +
                  (f", not {spans(missed)}" if missed else ""))
    print(f"  {passed} functions exercised here, {skipped} SKIPPED" +
          ("" if called else "; calls not counted: no coverage tool for this compiler"))


{"static": static, "symbols": symbols, "ran": ran}[sys.argv[1]]()
for b in bad:
    print(f"sanitize: {b}", file=sys.stderr)
sys.exit(bool(bad))
PY
here=linux
[[ "$system" == Linux ]] || here=macos
python3 -I "$tmp/check.py" static "$here" "$tmp/table"
[ "${1:-}" != --table ] || exit 0

ran=()
# build NAME [COMPILER ARGUMENT...]
build() {
  local name="$1"
  shift
  mkdir "$tmp/objects/$name"
  "${CC:-cc}" "${flags[@]}" "$@" -o "$tmp/objects/$name/test"
}
# A hang is a failure. macOS has no timeout(1); the tests there set their own alarm.
limited() {
  if command -v timeout >/dev/null; then timeout 60 "$@"; else "$@"; fi
}
# check TEST_FILE NAME [ARGUMENT...]
check() {
  local test="$1" name="$2"
  shift 2
  LLVM_PROFILE_FILE="$tmp/objects/$name/test.profraw" limited "$tmp/objects/$name/test" "$@"
  ran+=("$test")
}
runtime=Tests/Backend/LeanRuntime.c

echo "== planted faults are caught"
cat > "$tmp/planted.c" <<'C'
#include <lean/lean.h>
#include <stdlib.h>
/* The compiler may delete a malloc whose result is unused, and with it the leak. */
static void *volatile kept;
__attribute__((noinline)) static void lose(size_t size) {
    kept = malloc(size);
    kept = NULL;
}
int main(int argc, char **argv) {
    volatile int n = argc + 7;
    lean_object *b = lean_alloc_sarray(1, 8, 8);
    switch (argv[1][0]) {
    case 'w': lean_sarray_cptr(b)[n] = 1; break;               /* one byte past a ByteArray */
    case 'u': lean_dec(b); return (int)lean_sarray_size(b);     /* use after the last reference */
    case 'l': return 0;                                         /* a lost Lean object */
    case 'c': lose(100 + (size_t)n); break;                     /* lost C memory */
    case 's': n = 1 << (n + 24); break;                         /* undefined shift */
    }
    lean_dec(b);
    return 0;
}
C
build planted "$tmp/planted.c" "$runtime"
limited "$tmp/objects/planted/test" none
faults=("write:heap-buffer-overflow" "use:heap-use-after-free" "lost object:1 objects left"
  "shift:shift exponent")
[[ "$system" != Linux ]] || faults+=("c leak:LeakSanitizer: detected memory leaks")
for fault in "${faults[@]}"; do
  if limited "$tmp/objects/planted/test" "$fault" 2> "$tmp/planted.log" ||
      ! grep -q "${fault#*:}" "$tmp/planted.log"; then
    cat "$tmp/planted.log"
    echo "sanitize: a planted fault was not caught: $fault" >&2
    exit 1
  fi
  echo "  caught: $fault"
done
[[ "$system" == Linux ]] || echo "  SKIPPED: leaks of C memory; the sanitizer of Apple cannot see them"

echo "== shims"
posix=c/lgtk_posix.c
[[ "$system" == Linux ]] || posix=c/macos/lgtk_posix.c
build posix Tests/Backend/Posix.c "$posix" "$runtime"
check Posix.c posix "$tmp/files/listener"
build shm Tests/Backend/Shm.c c/lgtk_shm.c "$runtime"
check Shm.c shm
python3 -I scripts/embed-assets.py "$tmp/lgtk_assets.inc"
build assets Tests/Backend/Assets.c c/lgtk_assets.c "$runtime"
check Assets.c assets
build audio Tests/Backend/MacAudio.c -D_DEFAULT_SOURCE
check MacAudio.c audio
build offline Tests/Backend/MacAudio.c -D_DEFAULT_SOURCE -DLGTK_AUDIO_OFFLINE
check MacAudio.c offline
if [[ "$system" == Linux ]]; then
  # The refusals of the shared-memory shim for other systems, built here as well.
  build shm-refused -U__linux__ Tests/Backend/Shm.c c/lgtk_shm.c "$runtime"
  check Shm.c shm-refused
  build wayland c/lgtk_wl.c Tests/Backend/WaylandTransport.c
  check WaylandTransport.c wayland
  build wayland-lean c/lgtk_wl.c c/lgtk_wl_lean.c Tests/Backend/WaylandLean.c "$runtime"
  check WaylandLean.c wayland-lean "$tmp/files/wayland"
  # The sandbox without a display. The filters themselves run in an interpreter there, because the
  # calls of the sanitizers are not in them. The pins are only for the build: no program is started.
  printf 'static const struct { const char *path; unsigned char sha256[32]; } lgtk_pins[] = { { "/none", { 0 } } };\n' \
    > "$tmp/lgtk_pins.h"
  # Millions of steps in one thread: with atomic counters, the choice of GCC for -pthread, they take minutes on some machines.
  counters=()
  (( ! coverage )) || counters=(-fprofile-update=single)
  build seal Tests/Backend/Seal.c c/lgtk_seal.c "$runtime" -Wl,--wrap=getpeername ${counters[@]+"${counters[@]}"}
  check Seal.c seal
  build seal-refused -U__aarch64__ Tests/Backend/Seal.c c/lgtk_seal.c "$runtime"
  check Seal.c seal-refused
  # The launcher itself, up to a display that cannot exist.
  build launch c/lgtk_launch.c
  expected=69
  [[ "$(uname -m)" == aarch64 ]] || expected=82
  code=0
  limited "$tmp/objects/launch/test" 9999999999 /none 2> "$tmp/launch.log" || code=$?
  [[ $code == "$expected" ]] || { cat "$tmp/launch.log"; echo "sanitize: launcher: $code and not $expected" >&2; exit 1; }
  # Failures on demand, for the paths that nothing above can reach.
  faulty=(-DLGTK_FAULTS Tests/Backend/Faults.c "$runtime")
  for name in $(grep -o 'X([a-z_]*)' Tests/Backend/Faults.c | sort -u | tr -d 'X()'); do
    [[ "$name" == name || -z "$name" ]] || faulty+=("-Wl,--wrap=$name")
  done
  build paths Tests/Backend/ShimPaths.c c/lgtk_posix.c c/lgtk_shm.c c/lgtk_wl.c c/lgtk_wl_lean.c "${faulty[@]}" \
    -Wl,--wrap=pipe2 -Wl,--wrap=getsockopt -Wl,--wrap=write -Wl,--wrap=sigtimedwait -Wl,--wrap=pthread_sigmask
  check ShimPaths.c paths "$tmp/files"
else
  faulty=("$runtime")
fi
build audio-lean Tests/Backend/MacAudioLean.c c/macos/lgtk_audio_lean.c "${faulty[@]}" -D_DEFAULT_SOURCE
check MacAudioLean.c audio-lean
build appkit-lean Tests/Backend/AppKitLean.c c/macos/lgtk_appkit_lean.c "${faulty[@]}"
check AppKitLean.c appkit-lean

echo "== exported symbols"
objects=("$posix" c/lgtk_shm.c c/lgtk_assets.c c/macos/lgtk_audio_lean.c c/macos/lgtk_appkit_lean.c)
[[ "$system" != Linux ]] || objects+=(c/lgtk_seal.c c/lgtk_wl.c c/lgtk_wl_lean.c)
for file in "${objects[@]}"; do
  "${CC:-cc}" -std=c11 -Ic -Ic/macos "-I$tmp" -isystem "$include" -c "$file" -o "$tmp/symbols.o"
  nm "$tmp/symbols.o" | grep ' [A-TV-Z] ' || true
done > "$tmp/symbols"
if [[ "$system" != Linux ]]; then
  # The two that need Apple's frameworks.
  scripts/macos-build.sh "$tmp/appkit.o"
  "${CC:-cc}" -std=c11 -Ic/macos -c c/macos/lgtk_audio.c -o "$tmp/audio.o"
  nm "$tmp/appkit.o" "$tmp/audio.o" | grep ' [A-TV-Z] ' >> "$tmp/symbols"
  objects+=(c/macos/lgtk_appkit.m c/macos/lgtk_audio.c)
fi
python3 -I "$tmp/check.py" symbols "$here" "$tmp/table" < "$tmp/symbols"
echo "  all of ${#objects[@]} object files are in the table"

echo "== native macOS"
if [[ "$system" == Linux ]]; then
  echo "  SKIPPED: the AppKit shim and the real AudioToolbox need macOS"
else
  export LGTK_SANITIZE=address,undefined,float-cast-overflow
  if (( coverage )); then
    mkdir "$tmp/objects/native"
    export LGTK_COVERAGE="$tmp/objects/native"
  fi
  for script in smoke sound; do
    if ! "scripts/macos-$script.sh" > "$tmp/$script.log" 2>&1; then
      cat "$tmp/$script.log"
      echo "sanitize: scripts/macos-$script.sh failed with sanitizers" >&2
      exit 1
    fi
    grep -E "SKIPPED|OK$|cases failed$" "$tmp/$script.log" | sed "s/^ */  /"
  done
  ran+=(AppKit.c Surfaces.c Offline.c)
fi

echo "== coverage"
data=-
(( ! coverage )) || data="$tmp/objects"
python3 -I "$tmp/check.py" ran "$here" "$tmp/table" "$data" "${ran[@]}"
echo "sanitize: OK"

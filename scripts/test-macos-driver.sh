#!/usr/bin/env bash
# Portable ABI and generated worker checks. No WindowServer or Apple SDK.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# The sound shim against a fake of the AudioToolbox functions it uses, with the
# callback on a second thread (docs/sound-plan.md §8). The fake is part of the
# test; nothing here says that the shim compiles against the real framework.
audio=(cc -std=c11 -D_DEFAULT_SOURCE -Wall -Wextra -Werror -g -pthread Tests/Backend/MacAudio.c)
"${audio[@]}" -fsanitize=address,undefined -fno-sanitize-recover=all -o "$tmp/audio"
"$tmp/audio"
"${audio[@]}" -DLGTK_AUDIO_OFFLINE -fsanitize=address,undefined -fno-sanitize-recover=all \
    -o "$tmp/audio-offline"
"$tmp/audio-offline"
# The program that scripts/macos-sound.sh runs against the real framework.
cc -std=c11 -Wall -Wextra -Werror -g -pthread -DLGTK_FAKE -DLGTK_AUDIO_OFFLINE \
    -fsanitize=address,undefined -fno-sanitize-recover=all \
    scripts/macos-fixtures/Offline.c -o "$tmp/offline"
"$tmp/offline" > "$tmp/offline.log" || { cat "$tmp/offline.log"; exit 1; }
tail -n 1 "$tmp/offline.log"
# The thread sanitizer does not start under every kernel: try it on nothing first.
echo 'int main(void) { return 0; }' > "$tmp/nothing.c"
if cc -fsanitize=thread "$tmp/nothing.c" -o "$tmp/nothing" 2>/dev/null && "$tmp/nothing" 2>/dev/null; then
    "${audio[@]}" -fsanitize=thread -o "$tmp/audio-threads"
    TSAN_OPTIONS=halt_on_error=1 "$tmp/audio-threads"
    threads=1
else
    threads=0
    echo 'AudioToolbox shim: no thread sanitizer here, SKIPPED'
fi

# The sound driver, its bridge and the shim on the same fake, played at the real rate.
# With sanitizers on Linux only: there Lean's runtime comes as shared libraries that the system
# compiler can link. Lean keeps objects until the exit, and its allocator, which is not built for
# the thread sanitizer, is left out. The three run side by side: they mostly wait for the clock.
scripts/macos-lean.sh --sound-test "$tmp/sound"
runs=("$tmp/sound")
if [[ "$(uname -s)" == Linux ]]; then
    LGTK_SANITIZE=address,undefined scripts/macos-lean.sh --sound-test "$tmp/sound-address"
    runs+=("$tmp/sound-address")
    if (( threads )); then
        LGTK_SANITIZE=thread scripts/macos-lean.sh --sound-test "$tmp/sound-threads"
        runs+=("$tmp/sound-threads")
    fi
fi
echo 'race:libleanshared' > "$tmp/suppressions"
export ASAN_OPTIONS=detect_leaks=0 TSAN_OPTIONS="halt_on_error=1 suppressions=$tmp/suppressions"
python3 -I - "${runs[@]}" <<'PY'
import os.path
import subprocess
import sys

# A hang is a failure. Every run is heard before the verdict.
runs = [(exe, subprocess.Popen([exe], stdout=subprocess.PIPE, stderr=subprocess.STDOUT))
        for exe in sys.argv[1:]]
bad = False
for exe, run in runs:
    try:
        out, _ = run.communicate(timeout=60)
    except subprocess.TimeoutExpired:
        run.kill()
        out, _ = run.communicate()
        out += b"no end within 60 s\n"
    print(f"{os.path.basename(exe)}: exit code {run.returncode}")
    print(out.decode(errors="replace"), end="", flush=True)
    bad = bad or run.returncode != 0
sys.exit(bad)
PY

# The program that scripts/macos-smoke.sh runs against the real layer, here on
# a fake one. This checks the program, not the shim.
cc -std=c11 -Wall -Wextra -Werror -g -fsanitize=address,undefined -fno-sanitize-recover=all \
    -DLGTK_FAKE -Ic/macos scripts/macos-fixtures/Surfaces.c -o "$tmp/surfaces"
"$tmp/surfaces" > "$tmp/surfaces.log" || { cat "$tmp/surfaces.log"; exit 1; }
tail -n 1 "$tmp/surfaces.log"

scripts/macos-lean.sh --test "$tmp/abi"
"$tmp/abi"
scripts/macos-lean.sh --driver-test "$tmp/worker"
"$tmp/worker"

# scripts/macos-smoke.sh runs these programs on a Mac only.
lake env lean scripts/macos-fixtures/Opens.lean
lake env lean scripts/macos-fixtures/Late.lean

# Exercise both native links without an Apple SDK. Keep the path with a
# space to catch accidental splitting of xcrun's result or client archives.
(
    export BASH_ENV="$PWD/scripts/macos-fixtures/Link.bash"
    export SDK_FIXTURE="$tmp/Apple SDK" LINK_ARGS="$tmp/args"
    mkdir -p "$SDK_FIXTURE/System/Library/Frameworks" "$SDK_FIXTURE/usr/lib"
    expected=(--ld-path="$SDK_FIXTURE/usr/bin/ld" --sysroot="$SDK_FIXTURE" -F"$SDK_FIXTURE/System/Library/Frameworks"
        -L"$SDK_FIXTURE/usr/lib" -lobjc -framework AppKit -framework QuartzCore
        -framework CoreGraphics -framework Foundation -framework CoreFoundation
        -framework IOSurface -framework AudioToolbox)
    unset MACOSX_DEPLOYMENT_TARGET
    target() { [[ "$(cat "$LINK_ARGS.target")" == "$1" ]] || { echo "macos-lean: not for macOS $1" >&2; exit 1; }; }
    scripts/macos-lean.sh --driver scripts/macos-fixtures/Smoke.lean "$tmp/app"
    target 15.6
    printf '%s\n' 'Lean library.a' "${expected[@]}" -o "$tmp/app" | diff -u - "$LINK_ARGS"
    touch "$tmp/Root.c"
    scripts/macos-lean.sh "$tmp/Root.c" "$tmp/client" 'Client archive.a' -lm
    target 15.6
    printf '%s\n' 'Client archive.a' -lm "${expected[@]}" -o "$tmp/client" | diff -u - "$LINK_ARGS"
    MACOSX_DEPLOYMENT_TARGET=13.0 scripts/macos-lean.sh --sound scripts/macos-fixtures/Device.lean "$tmp/device"
    target 13.0
    printf '%s\n' 'Lean library.a' "${expected[@]:0:4}" -framework AudioToolbox -o "$tmp/device" |
        diff -u - "$LINK_ARGS"
    if SDK_FIXTURE="$tmp/missing" scripts/macos-lean.sh "$tmp/Root.c" "$tmp/test" 2>"$tmp/error"; then
        echo 'macos-lean: accepted missing SDK' >&2
        exit 1
    fi
    grep -q 'invalid macOS SDK path' "$tmp/error"
)
echo 'AppKit and AudioToolbox native link arguments and missing SDK check OK'

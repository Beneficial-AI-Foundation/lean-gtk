#!/usr/bin/env bash
# The sound driver against the real AudioToolbox (docs/sound-plan.md §8, Plan.md §4.15).
# macOS only; needs no sound device. Every part runs even if one before it failed, and has a
# time limit, so that one run in CI shows everything that is wrong.
#   scripts/macos-sound.sh
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
if [[ "$(uname -s)" != Darwin ]]; then
    echo "macos-sound: requires macOS and the Apple SDK" >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
status=0
fail() { echo "macos-sound: FAILED: $1"; status=1; }
# limited SECONDS COMMAND...: on a hang, say where the process stands (sample) and kill it.
limited() {
    python3 -I - "$@" <<'PY'
import subprocess
import sys

run = subprocess.Popen(sys.argv[2:])
try:
    code = run.wait(timeout=int(sys.argv[1]))
    if code:
        print(f"exit code {code}", flush=True)
    sys.exit(code != 0)
except subprocess.TimeoutExpired:
    print(f"no end within {sys.argv[1]} s; where it stands:", flush=True)
    try:
        subprocess.run(["sample", str(run.pid), "1", "-mayDie"], timeout=20)
    except (OSError, subprocess.TimeoutExpired) as e:
        print(e, flush=True)
    run.kill()
    run.wait()
    sys.exit(1)
PY
}

echo "== system"
sw_vers
xcrun --sdk macosx --show-sdk-version
echo "sound devices:"
limited 20 system_profiler SPAudioDataType || true

echo "== offline render through the real callback"
cc=(xcrun --sdk macosx clang -std=c11 -O1 -g -Wall -Wextra -Werror -ferror-limit=0 -Ic/macos
    -DLGTK_AUDIO_OFFLINE)
if "${cc[@]}" c/macos/lgtk_audio.c scripts/macos-fixtures/Offline.c \
        -framework AudioToolbox -o "$tmp/offline"; then
    limited 70 "$tmp/offline" || fail 'offline render'
else
    fail 'the shim or the offline test does not compile against AudioToolbox'
fi

echo "== a session of the Lean driver on this machine"
if scripts/macos-lean.sh --sound scripts/macos-fixtures/Device.lean "$tmp/device"; then
    limited 30 "$tmp/device" || fail 'session'
else
    fail 'the Lean driver does not build or link'
fi

(( status )) || echo "macos-sound: OK"
exit "$status"

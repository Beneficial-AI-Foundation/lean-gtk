#!/usr/bin/env bash
# Windows only (Git Bash and CLANG64 of MSYS2): sound through WASAPI (Plan.md §4.15, task 22.10).
# c/win/lgtk_wasapi.c and its Lean glue on a stand-in device, byte for byte; the glue's refusals;
# then the shim and the whole driver on the default device, with a sound that nobody hears.
# Without a device the driver has to go on in silence. Without CLANG64 only the refusals run, and
# `--require` makes that a failure. Needs an up-to-date `lake build`.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "$(uname -s)" in
  MINGW* | MSYS*) ;;
  *) echo "test-win-sound: SKIPPED, needs Windows"; exit 0 ;;
esac
clang="$(cygpath -u "${LGTK_CLANG64:-C:/msys64/clang64}")/bin"
mkdir -p .lake
dir="$(mktemp -d .lake/sound.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
warn=(-O2 -Wall -Wextra -Werror)
lake env leanc "${warn[@]}" -c Tests/Backend/WinSoundLean.c -o "$dir/refusals.o"
lake env leanc "${warn[@]}" -c c/win/lgtk_wasapi_lean.c -o "$dir/refuse.o"
lake env leanc "$dir/refusals.o" "$dir/refuse.o" -o "$dir/refusals.exe"
timeout 20 "$dir/refusals.exe"
if [ ! -x "$clang/clang.exe" ]; then
  echo "test-win-sound: the device is SKIPPED, no clang in CLANG64 of MSYS2 (docs/windows.md)"
  [ "${1:-}" != --require ] || exit 1
  exit 0
fi
native=(-std=c11 "${warn[@]}" -DLGTK_WIN_NATIVE -Ic/win -isystem "$(lean --print-prefix | tr -d '\r')/include")
"$clang/clang.exe" "${native[@]}" -c c/win/lgtk_wasapi_lean.c -o "$dir/glue.o"
"$clang/clang.exe" "${native[@]}" -c Tests/Backend/WinSoundLean.c -o "$dir/native.o"
lake env leanc "$dir/native.o" "$dir/glue.o" -lole32 -o "$dir/native.exe"
timeout 20 "$dir/native.exe"
"$clang/clang.exe" -std=c11 -g "${warn[@]}" Tests/Backend/WinSound.c -lole32 -o "$dir/test.exe"
export PATH="$clang:$PATH"
timeout 60 "$dir/test.exe"
timeout 20 "$dir/test.exe" device
timeout 60 python3 -I -X utf8 scripts/win-sound.py "$(cygpath -w "$PWD/.lake/build/bin/tests-sound-client.exe")"

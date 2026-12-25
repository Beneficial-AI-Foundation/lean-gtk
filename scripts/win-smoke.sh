#!/usr/bin/env bash
# Windows only (Git Bash and a desktop): Counter, a PDF reader and the RGB24 animation in real windows, with real
# input through SendInput (Plan.md §3.4, §4.10 B-9, task 22.7). Pictures are read back from the
# window and compared byte for byte.
#
# It takes the pointer and the keyboard for a few seconds. Before every click and key it checks
# that the test's own window gets it, and stops if not. The display settings are not changed:
# another scale is the message that Windows sends for it, given to the test's window.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "$(uname -s)" in
  MINGW* | MSYS*) ;;
  *) echo "win-smoke: SKIPPED, needs Windows"; exit 0 ;;
esac
lake build demo-counter demo-pdf demo-pixels demo-hello
# The clipboard, on a window station of its own: the user's is neither read nor changed.
cc="$(cygpath -u "${LGTK_CLANG64:-C:/msys64/clang64}")/bin/clang.exe"
dir="$(mktemp -d .lake/smoke.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -municode Tests/Backend/WinStation.c -luser32 -o "$dir/station.exe"
timeout 90 "$dir/station.exe" "$(python3 -I -c 'import sys; print(sys.executable)' | tr -d '\r')" -I -X utf8 \
  scripts/win-clipboard.py "$(cygpath -w "$PWD/.lake/build/bin/demo-counter.exe")"
# A program without a console, with an icon; and one that prints where nobody reads, linked with the
# window, whose object lets it.
cat > "$dir/prints.lean" <<'LEAN'
def main : IO UInt32 := do
  IO.println "printed"
  (← IO.getStdout).flush
  IO.eprintln "printed too"
  let line ← (← IO.getStdin).getLine
  IO.FS.writeFile "printed.txt" s!"went on {line.length}"
  return 7
LEAN
lake env lean -c "$dir/prints.c" "$dir/prints.lean"
lake env leanc "$dir/prints.c" .lake/build/c/lgtk_win.o .lake/build/c/lgtk_uia.o \
  -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -o "$dir/prints.exe"
timeout 90 python3 -I -X utf8 scripts/test-win-program.py "$dir/prints.exe"
python3 -I -X utf8 scripts/win-smoke.py

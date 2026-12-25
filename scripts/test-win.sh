#!/usr/bin/env bash
# Windows only (Git Bash, a desktop, and CLANG64 of MSYS2): c/win/lgtk_win.c and its Lean glue on
# real windows, and the glue's refusals (Plan.md §3.4, §4.10 B-9, task 22.6). Without CLANG64 only
# the refusals run, and `--require` makes that a failure. Windows appear for a few seconds. Nothing is typed and the
# pointer is not moved.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "$(uname -s)" in
  MINGW* | MSYS*) ;;
  *) echo "test-win: SKIPPED, needs Windows"; exit 0 ;;
esac
cc="$(cygpath -u "${LGTK_CLANG64:-C:/msys64/clang64}")/bin/clang.exe"
mkdir -p .lake
dir="$(mktemp -d .lake/win.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
warn=(-O2 -Wall -Wextra -Werror)
lake env leanc "${warn[@]}" -c Tests/Backend/WinLean.c -o "$dir/refusals.o"
lake env leanc "${warn[@]}" -c c/win/lgtk_win_lean.c -o "$dir/refuse.o"
lake env leanc "$dir/refusals.o" "$dir/refuse.o" -o "$dir/refusals.exe"
"$dir/refusals.exe"
if [ ! -x "$cc" ]; then
  echo "test-win: the window is SKIPPED, no clang in CLANG64 of MSYS2 (docs/windows.md)"
  [ "${1:-}" != --require ] || exit 1
  exit 0
fi
include="$(lean --print-prefix | tr -d '\r')/include"
native=(-std=c11 "${warn[@]}" -DLGTK_WIN_NATIVE -Ic/win -isystem "$include")
"$cc" "${native[@]}" -c c/win/lgtk_win.c -o "$dir/window.o"
"$cc" "${native[@]}" -c c/win/lgtk_uia.c -o "$dir/access.o"
"$cc" "${native[@]}" -c c/win/lgtk_win_lean.c -o "$dir/glue.o"
lake env leanc "${warn[@]}" -DLGTK_WIN_NATIVE -c Tests/Backend/WinLean.c -o "$dir/native.o"
lake env leanc "$dir/native.o" "$dir/glue.o" "$dir/window.o" "$dir/access.o" -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -o "$dir/native.exe"
timeout 60 "$dir/native.exe"
"$cc" -std=c11 -O2 -g -Wall -Wextra -Werror -Ic/win Tests/Backend/Win.c c/win/lgtk_win.c \
  c/win/lgtk_uia.c -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -o "$dir/test.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/test.exe"
# The clipboard, in a window station of its own, so that the user's stays as it is.
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -municode Tests/Backend/WinStation.c -luser32 -o "$dir/station.exe"
"$cc" -std=c11 -O2 -g -Wall -Wextra -Werror -Ic/win Tests/Backend/WinClipboard.c c/win/lgtk_win.c \
  c/win/lgtk_uia.c -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -o "$dir/clipboard.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/station.exe" "$(cygpath -w "$PWD/$dir/clipboard.exe")"
# Dead keys on a stand-in for the layouts. In CI also on real ones, which join the list of the user
# for a second; on your own machine `LGTK_WIN_LAYOUTS=1` does it.
"$cc" -std=c11 -O2 -g -Wall -Wextra -Werror -Ic/win Tests/Backend/WinDeadKeys.c \
  c/win/lgtk_uia.c -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -o "$dir/dead-keys.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/dead-keys.exe"
if [ -n "${CI:-}${LGTK_WIN_LAYOUTS:-}" ]; then
  PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/dead-keys.exe" real
fi
# Input methods, on a stand-in for IMM32 and then with the real one, which has nothing to type here.
"$cc" -std=c11 -O2 -g -Wall -Wextra -Werror -Ic/win Tests/Backend/WinIme.c \
  c/win/lgtk_uia.c -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -limm32 -o "$dir/ime.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/ime.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/ime.exe" real
# Real file dialogs. Windows shows them on the user's desktop only, so they appear there for a moment.
"$cc" -std=c11 -O2 -g -Wall -Wextra -Werror -Ic/win Tests/Backend/WinDialog.c c/win/lgtk_win.c \
  c/win/lgtk_uia.c -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -o "$dir/dialog.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/dialog.exe"
# The settings of the user, with stand-ins for the functions that read them.
"$cc" -std=c11 -O2 -g -Wall -Wextra -Werror -Ic/win Tests/Backend/WinAppearance.c \
  c/win/lgtk_uia.c -lgdi32 -luser32 -lshell32 -lole32 -ladvapi32 -o "$dir/appearance.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/appearance.exe"
# Screen readers: the test is a client of UI Automation, and Windows stands between it and the window.
"$cc" -std=c11 -O2 -g -Wall -Wextra -Werror -Ic/win Tests/Backend/WinUia.c c/win/lgtk_win.c \
  c/win/lgtk_uia.c -lgdi32 -luser32 -lshell32 -lole32 -loleaut32 -ladvapi32 -o "$dir/uia.exe"
PATH="$(dirname "$cc"):$PATH" timeout 60 "$dir/uia.exe"

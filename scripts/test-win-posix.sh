#!/usr/bin/env bash
# Windows only (Git Bash): the refusals and the clock of c/win/lgtk_posix.c, on the object that
# `lake build` made (Plan.md §3.4, task 22.1). Uses Lean's own clang.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "$(uname -s)" in
  MINGW* | MSYS*) ;;
  *) echo "test-win-posix: SKIPPED, needs Windows"; exit 0 ;;
esac
dir="$(mktemp -d .lake/win-posix.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
lake env leanc -Wall -Wextra -Werror -c Tests/Backend/WinPosix.c -o "$dir/test.o"
lake env leanc "$dir/test.o" .lake/build/c/lgtk_win_posix.o -o "$dir/test.exe"
"$dir/test.exe"

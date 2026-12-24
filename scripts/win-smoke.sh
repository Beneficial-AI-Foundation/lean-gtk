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
lake build demo-counter demo-pdf demo-pixels
exec python3 -I -X utf8 scripts/win-smoke.py

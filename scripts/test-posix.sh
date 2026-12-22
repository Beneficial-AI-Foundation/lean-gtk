#!/usr/bin/env bash
# Run on Linux or macOS. No display, bus, or external service needed.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lake build posixSocket
dir="$(mktemp -d /tmp/lgtk-posix.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
cc -std=c11 -Wall -Wextra -Werror -isystem "$(lean --print-prefix)/include" \
  -c Tests/Backend/Posix.c -o "$dir/test.o"
lake env leanc "$dir/test.o" .lake/build/c/lgtk_posix.o -o "$dir/test"
"$dir/test" "$dir/listener"

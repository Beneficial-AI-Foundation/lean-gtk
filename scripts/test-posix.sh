#!/usr/bin/env bash
# Run on Linux or macOS. No display, bus, or external service needed.
# LGTK_SANITIZE=1 repeats the test with the shim built from source under the address and
# undefined-behaviour sanitizers.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lake build posixSocket
dir="$(mktemp -d /tmp/lgtk-posix.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
cc -std=c11 -Wall -Wextra -Werror -isystem "$(lean --print-prefix)/include" \
  -c Tests/Backend/Posix.c -o "$dir/test.o"
lake env leanc "$dir/test.o" .lake/build/c/lgtk_posix.o -o "$dir/test"
"$dir/test" "$dir/listener"
if [[ "${LGTK_SANITIZE:-0}" == 1 ]]; then
  shim=c/lgtk_posix.c
  [[ "$(uname -s)" == Linux ]] || shim=c/macos/lgtk_posix.c
  prefix="$(lean --print-prefix)"
  cc -std=c11 -Wall -Wextra -Werror -g -fsanitize=address,undefined -fno-sanitize-recover=all \
    -isystem "$prefix/include" Tests/Backend/Posix.c "$shim" \
    -L "$prefix/lib/lean" -lleanshared -Wl,-rpath,"$prefix/lib/lean" -o "$dir/sanitized"
  rm -f "$dir/listener"
  "$dir/sanitized" "$dir/listener"
fi

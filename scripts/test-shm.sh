#!/usr/bin/env bash
# Memory shared with an X server (Plan.md §3.4, §8.4 "present", task 19.2a). Linux only.
# 1. The C shim alone, built with the address and undefined-behaviour sanitizers.
# 2. The pure pool, wire code and shim against a private Xvfb: attach, put, read back, events,
#    detach. Then a client that dies with attached segments, after which none may be left.
# 3. The same server without MIT-SHM.
# Never uses the caller's $DISPLAY.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "test-shm: needs Linux, skipping"
  exit 0
fi

case "${1:-}" in
  "") ;;
  --live) # inside a private display: $2 is the client
    timeout 20 "$2" present
    status=0
    timeout 20 "$2" crash || status=$?
    [[ $status == 9 ]] || { echo "test-shm: the crash client ended with $status" >&2; exit 1; }
    # The server notices the closed socket a moment later.
    pid="$(pgrep -f "Xvfb ${DISPLAY%%.*} ")"
    for _ in $(seq 50); do
      grep -q memfd:lgtk-shm "/proc/$pid/maps" || { echo "  ok nothing left after a crash"; exit 0; }
      sleep 0.1
    done
    echo "test-shm: a segment outlived its client" >&2
    exit 1 ;;
  *) echo "usage: $0" >&2; exit 2 ;;
esac

# The archive holds every toolkit module and C object. The linker takes what the client uses.
lake build LeanGtk:static +Tests.Backend.X11ShmLive:o
dir="$(mktemp -d /tmp/lgtk-shm.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
prefix="$(lean --print-prefix)"
cc -std=c11 -Wall -Wextra -Werror -g -fsanitize=address,undefined -fno-sanitize-recover=all \
  -isystem "$prefix/include" Tests/Backend/Shm.c c/lgtk_shm.c \
  -L "$prefix/lib/lean" -lleanshared -Wl,-rpath,"$prefix/lib/lean" -pthread -o "$dir/shim"
"$dir/shim"

lake env leanc .lake/build/ir/Tests/Backend/X11ShmLive.c.o.export -o "$dir/live" \
  .lake/build/ir/Tests/Kit/Gen.c.o.export .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
echo "live, MIT-SHM:"
scripts/with-xvfb.sh "$0" --live "$dir/live"
echo "live, server without MIT-SHM:"
env -u DISPLAY xvfb-run -a -s "-screen 0 640x480x24 -extension MIT-SHM" sh -c '
  export LGTK_XVFB="$DISPLAY:$XAUTHORITY"
  exec timeout 20 "$1" absent' sh "$dir/live"
echo "test-shm: ok"

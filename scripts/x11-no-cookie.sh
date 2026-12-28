#!/usr/bin/env bash
# Start against a private Xvfb that asks for no password (Plan.md §4.11 C-0). Without $XAUTHORITY
# the default file may be missing. A file that was named may not.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in Xvfb xdotool; do
  if ! command -v "$tool" >/dev/null; then
    echo "x11-no-cookie: missing $tool (install xvfb and xdotool)" >&2
    exit 127
  fi
done
lake build demo-counter

tmp="$(mktemp -d)"
pids=()
cleanup() {
  for pid in "${pids[@]}"; do kill "$pid" 2>/dev/null || true; done
  wait 2>/dev/null || true
  rm -rf "$tmp"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

# Without -noreset the server starts anew when its last client leaves, and refuses the next one meanwhile.
Xvfb -displayfd 3 -screen 0 640x480x24 -nolisten tcp -noreset 3>"$tmp/display" 2>"$tmp/server" &
pids+=("$!")
for _ in $(seq 100); do [ -s "$tmp/display" ] && break; sleep 0.05; done
[ -s "$tmp/display" ] || { cat "$tmp/server" >&2; echo "x11-no-cookie: no server" >&2; exit 1; }
DISPLAY=":$(cat "$tmp/display")"
export DISPLAY
mkdir "$tmp/home"

opens() { # NAME ENV-ARGS...
  local name="$1" pid
  shift
  env -u XAUTHORITY "$@" .lake/build/bin/demo-counter >"$tmp/log" 2>&1 &
  pid="$!"
  pids+=("$pid")
  if ! env -u XAUTHORITY HOME="$tmp/home" timeout 10 \
      xdotool search --sync --onlyvisible --name '^Counter$' >/dev/null || ! kill -0 "$pid"; then
    cat "$tmp/log" >&2
    echo "x11-no-cookie: $name: no window" >&2
    exit 1
  fi
  kill "$pid"
  wait "$pid" 2>/dev/null || true
  echo "x11-no-cookie: $name: OK"
}

refused() { # NAME ENV-ARGS...
  local name="$1" code=0
  shift
  env -u XAUTHORITY "$@" timeout 10 .lake/build/bin/demo-counter >"$tmp/log" 2>&1 || code="$?"
  if [ "$code" = 0 ] || [ "$code" = 124 ]; then
    cat "$tmp/log" >&2
    echo "x11-no-cookie: $name: expected an error, got $code" >&2
    exit 1
  fi
  echo "x11-no-cookie: $name: refused"
}

opens "no default file" HOME="$tmp/home"
opens "no home" -u HOME
refused "named file is missing" HOME="$tmp/home" XAUTHORITY="$tmp/none"
mkdir "$tmp/home/.Xauthority"
refused "default file cannot be read" HOME="$tmp/home"

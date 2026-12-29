#!/usr/bin/env bash
# Start against a private Xvfb that asks for no password (Plan.md §4.11 C-0). Without $XAUTHORITY
# the default file may be missing. A file that was named may not. Then against one that asks for a
# password, with a file whose records have no display number, as GNOME's compositor writes it.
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

serve() { # NAME XVFB-ARGS...   Sets DISPLAY.
  local name="$1"
  shift
  # Without -noreset the server starts anew when its last client leaves, and refuses the next one meanwhile.
  Xvfb -displayfd 3 -screen 0 640x480x24 -nolisten tcp -noreset "$@" 3>"$tmp/$name" 2>"$tmp/$name.log" &
  pids+=("$!")
  for _ in $(seq 100); do [ -s "$tmp/$name" ] && break; sleep 0.05; done
  [ -s "$tmp/$name" ] || { cat "$tmp/$name.log" >&2; echo "x11-no-cookie: no server" >&2; exit 1; }
  DISPLAY=":$(cat "$tmp/$name")"
  export DISPLAY
}

serve open
mkdir "$tmp/home"

opens() { # NAME ENV-ARGS...
  local name="$1" pid auth="${see:-}"
  shift
  env -u XAUTHORITY "$@" .lake/build/bin/demo-counter >"$tmp/log" 2>&1 &
  pid="$!"
  pids+=("$pid")
  if ! env -u XAUTHORITY HOME="$tmp/home" ${auth:+XAUTHORITY="$auth"} timeout 10 \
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

# The two records of GNOME's compositor: this host and any host, both for any display (an empty number).
python3 -I - "$tmp/any" "$tmp/wrong" <<'PY'
import os, socket, struct, sys
field = lambda b: struct.pack(">H", len(b)) + b
def write(path, number, key):
    records = [(256, socket.gethostname().encode()), (65535, b"")]
    data = b"".join(struct.pack(">H", family) + field(host) + field(number) + field(b"MIT-MAGIC-COOKIE-1") + field(key)
                    for family, host in records)
    with open(os.open(path, os.O_WRONLY | os.O_CREAT, 0o600), "wb") as out:
        out.write(data)
key = os.urandom(16)
write(sys.argv[1], b"", key)
write(sys.argv[2], b"99999", key)
PY
serve asks -auth "$tmp/any"
see="$tmp/any" opens "records for any display" HOME="$tmp/home" XAUTHORITY="$tmp/any"
refused "records for another display" HOME="$tmp/home" XAUTHORITY="$tmp/wrong"

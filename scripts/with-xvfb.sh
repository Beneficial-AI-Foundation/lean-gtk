#!/usr/bin/env bash
# Run a command on a private Xvfb display. Never uses the caller's $DISPLAY.
# Usage: scripts/with-xvfb.sh [--noreset] CMD [ARGS...]
set -euo pipefail
server_args="-screen 0 1280x800x24"
# A test with successive clients may need one continuous server generation.
if [[ ${1:-} == --noreset ]]; then
  server_args+=" -noreset"
  shift
fi
if [ "$#" -eq 0 ]; then
  echo "usage: with-xvfb.sh [--noreset] CMD [ARGS...]" >&2
  exit 2
fi
if ! command -v xvfb-run >/dev/null 2>&1; then
  echo "with-xvfb.sh: xvfb-run not found; install it (apt-get install xvfb xauth)" >&2
  exit 127
fi
# Let a standalone smoke test recognize the gate's private display. A
# changed display or authority path invalidates the marker.
exec env -u DISPLAY xvfb-run -a -s "$server_args" sh -c '
  export LGTK_XVFB="$DISPLAY:$XAUTHORITY"
  exec "$@"
' with-xvfb "$@"

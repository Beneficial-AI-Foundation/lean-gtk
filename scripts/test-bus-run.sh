#!/usr/bin/env bash
# Exercise the optional bus with a private server and an owned daemon.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
command -v dbus-daemon >/dev/null
lake build tests
out=$(mktemp)
trap 'rm -f "$out"' EXIT
scripts/with-xvfb.sh sh -c '
  export LGTK_TEST_RUN_DISPLAY="$DISPLAY" LGTK_TEST_RUN_AUTH="$XAUTHORITY"
  exec lake env timeout 300 .lake/build/bin/tests
' | tee "$out"
grep -Fq 'private bus run passed with 32 replies and disconnection' "$out"

#!/usr/bin/env bash
# Exercise the optional bus with a private server and an owned daemon.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
command -v dbus-daemon >/dev/null
# Every integration creates its own bus, and each success marker is required below.
unset DBUS_SESSION_BUS_ADDRESS DBUS_SYSTEM_BUS_ADDRESS DBUS_STARTER_ADDRESS AT_SPI_BUS_ADDRESS
unset LGTK_TEST_ATSPI_GALLERY LGTK_TEST_PORTAL LGTK_TEST_SETTINGS LGTK_TEST_IBUS
if [[ ${1:-} == --desktop ]]; then
  export LGTK_TEST_ATSPI_GALLERY=1 LGTK_TEST_PORTAL=1 LGTK_TEST_SETTINGS=1 LGTK_TEST_IBUS=1
elif (( $# )); then
  echo "usage: $0 [--desktop]" >&2
  exit 2
fi
lake build tests
# Three parts at once, each with a display of its own. Together they are all suites.
parts=3
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
out=$dir/all
pids=()
for ((i = 1; i <= parts; i++)); do
  PART=$i/$parts scripts/with-xvfb.sh sh -c '
    export LGTK_TEST_RUN_DISPLAY="$DISPLAY" LGTK_TEST_RUN_AUTH="$XAUTHORITY"
    exec lake env timeout -k 10 300 .lake/build/bin/tests --shard "$PART"
  ' > "$dir/$i" 2>&1 &
  pids+=($!)
done
failed=0
for ((i = 1; i <= parts; i++)); do
  code=0
  wait "${pids[i-1]}" || code=$?
  cat "$dir/$i"
  cat "$dir/$i" >> "$out"
  if (( code )); then
    echo "test-bus-run: part $i of $parts ended with $code (124: over 300 s)" >&2
    failed=1
  fi
done
(( ! failed ))
grep -Fq 'private bus run passed with 32 replies and disconnection' "$out"
if [[ ${1:-} == --desktop ]]; then
  grep -Fq 'AT-SPI Gallery parity passed with ' "$out"
  grep -Fq 'private portal passed with two handles, three expirations and fresh activation' "$out"
  grep -Fq 'private settings passed with portal override and exact XSETTINGS fallback' "$out"
  grep -Fq "private IBus passed with preedit, commit, secure focus, stale reply and native fallback" "$out"
fi

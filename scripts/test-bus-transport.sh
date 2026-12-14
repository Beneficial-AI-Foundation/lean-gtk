#!/usr/bin/env bash
# Two isolated Linux buses. Never consult the user's session bus or display.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
unset DBUS_SESSION_BUS_ADDRESS DBUS_SYSTEM_BUS_ADDRESS DISPLAY LGTK_TEST_DISPLAY
tmp="$(mktemp -d /tmp/lgtk-bus.XXXXXXXXXX)"
pids=()
cleanup() {
  for pid in "${pids[@]}"; do
    kill "$pid" 2>/dev/null || true
    wait "$pid" || true
  done
  rm -rf "$tmp"
}
trap cleanup EXIT
for key in path abstract; do
  dbus-daemon --session --nofork --nopidfile --print-address=1 \
    --address="unix:$key=$tmp/bus" >"$tmp/$key" &
  pids+=("$!")
  for _ in {1..100}; do
    if grep -q "^unix:$key=" "$tmp/$key"; then break; fi
    sleep 0.02
  done
  grep -q "^unix:$key=" "$tmp/$key" || { echo "missing private $key bus" >&2; exit 1; }
done
export LGTK_TEST_PATH_BUS LGTK_TEST_ABSTRACT_BUS LGTK_TEST_BUS_UID
LGTK_TEST_PATH_BUS="$(cat "$tmp/path")"
LGTK_TEST_ABSTRACT_BUS="$(cat "$tmp/abstract")"
LGTK_TEST_BUS_UID="$(id -u)"
lake build tests
lake env timeout 180 .lake/build/bin/tests | tee "$tmp/results"
grep -Fq 'private bus transport: both Hellos and paired polling passed' "$tmp/results"

#!/usr/bin/env bash
# Test-only tools: dbus-daemon and its libdbus-1.so.3, Xvfb, xauth, xdotool, import, libX11, Python 3.
set -euo pipefail
cd "$(dirname "$0")/.."
for tool in dbus-daemon xdotool import xvfb-run xauth python3; do
  if ! command -v "$tool" >/dev/null; then
    if [[ ${CI:-} == 1 || ${CI:-} == true ]]; then
      echo "test-settings: missing $tool" >&2
      exit 1
    fi
    echo "test-settings: skipped (missing $tool)"
    exit 0
  fi
done
lake build tests
out=$(mktemp)
trap 'rm -f "$out"' EXIT
scripts/with-xvfb.sh env -u DBUS_SESSION_BUS_ADDRESS -u DBUS_SYSTEM_BUS_ADDRESS \
  -u DBUS_STARTER_ADDRESS -u AT_SPI_BUS_ADDRESS LGTK_TEST_SETTINGS=1 \
  lake env timeout -k 10 300 .lake/build/bin/tests | tee "$out"
grep -Fq 'private settings passed with portal override and exact XSETTINGS fallback' "$out"

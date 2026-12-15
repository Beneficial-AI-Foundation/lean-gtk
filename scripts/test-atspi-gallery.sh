#!/usr/bin/env bash
# Prove the opt-in integration actually ran, including when the registry changes.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
command -v dbus-daemon >/dev/null
lake build tests
out=$(mktemp)
trap 'rm -f "$out"' EXIT
scripts/with-xvfb.sh env -u DBUS_SESSION_BUS_ADDRESS -u AT_SPI_BUS_ADDRESS \
  LGTK_TEST_ATSPI_GALLERY=1 lake env timeout 300 .lake/build/bin/tests | tee "$out"
grep -Fq 'AT-SPI Gallery parity passed with ' "$out"

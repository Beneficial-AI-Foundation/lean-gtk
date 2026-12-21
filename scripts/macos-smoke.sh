#!/usr/bin/env bash
# Native WindowServer check (Plan.md §3.4). Use test-macos-driver.sh for the portable ABI.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
scripts/macos-build.sh --test "$tmp/services"
scripts/macos-lean.sh --driver scripts/macos-fixtures/Smoke.lean "$tmp/smoke"
# Bound startup and teardown too, including a stalled AppKit main thread.
python3 -I - "$tmp/services" "$tmp/smoke" <<'PY'
import subprocess
import sys

for executable in sys.argv[1:]:
    subprocess.run([executable], check=True, timeout=30)
PY

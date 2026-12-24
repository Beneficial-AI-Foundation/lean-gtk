#!/usr/bin/env bash
# Native WindowServer check (Plan.md §3.4). Use test-macos-driver.sh for the portable ABI.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
scripts/macos-build.sh --test "$tmp/services"
# The surface primitives alone, as another client of the shim.
scripts/macos-build.sh "$tmp/appkit.o"
xcrun --sdk macosx clang -std=c11 -D_DARWIN_C_SOURCE -Wall -Wextra -Ic/macos \
    -Dmain=lgtk_appkit_client_main -c scripts/macos-fixtures/Surfaces.c -o "$tmp/surfaces.o"
xcrun --sdk macosx clang "$tmp/surfaces.o" "$tmp/appkit.o" -o "$tmp/surfaces" \
    -framework AppKit -framework QuartzCore -framework CoreGraphics \
    -framework Foundation -framework CoreFoundation -framework IOSurface -lobjc
scripts/macos-lean.sh --driver scripts/macos-fixtures/Smoke.lean "$tmp/smoke"
# Bound startup and teardown too, including a stalled AppKit main thread.
python3 -I - "$tmp/services" "$tmp/surfaces" "$tmp/smoke" <<'PY'
import subprocess
import sys

for executable in sys.argv[1:]:
    print(f"== {executable.rsplit('/', 1)[-1]}", flush=True)
    subprocess.run([executable], check=True, timeout=30)
PY

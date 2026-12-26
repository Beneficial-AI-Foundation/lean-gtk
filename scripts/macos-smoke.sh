#!/usr/bin/env bash
# Native WindowServer check (Plan.md §3.4). Use test-macos-driver.sh for the portable ABI.
# Opens small windows for a few seconds. The clipboard is not touched: the test build of the shim
# has a pasteboard of its own.
#   scripts/macos-smoke.sh
#   LGTK_SANITIZE=address,undefined,float-cast-overflow scripts/macos-smoke.sh   # C clients only
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
source scripts/macos-sanitize.sh
out="${LGTK_COVERAGE:-$tmp}"
# Not a suppression of a fault: with strict_string_checks the sanitizer reports every strndup(p, n)
# whose n bytes hold no NUL, which is legal, and CoreGraphics does it when a file panel draws an
# icon. The shim calls no function that the option checks. Reads past n are still found.
[[ -z "${ASAN_OPTIONS:-}" ]] || export ASAN_OPTIONS="$ASAN_OPTIONS:strict_string_checks=0"
scripts/macos-build.sh --test "$out/services"
# The surface primitives alone, as another client of the shim.
scripts/macos-build.sh "$tmp/appkit.o"
xcrun --sdk macosx clang -std=c11 -D_DARWIN_C_SOURCE -Wall -Wextra -Ic/macos \
    ${instrument[@]+"${instrument[@]}"} \
    -Dmain=lgtk_appkit_client_main -c scripts/macos-fixtures/Surfaces.c -o "$tmp/surfaces.o"
xcrun --sdk macosx clang "$tmp/surfaces.o" "$tmp/appkit.o" -o "$out/surfaces" \
    ${instrument[@]+"${instrument[@]}"} \
    -framework AppKit -framework QuartzCore -framework CoreGraphics \
    -framework Foundation -framework CoreFoundation -framework IOSurface -lobjc
# The same program in an app bundle, where macOS sets up the application differently.
bundle="$tmp/Smoke.app/Contents"
mkdir -p "$bundle/MacOS"
cp "$out/surfaces" "$bundle/MacOS/bundled"
cat > "$bundle/Info.plist" <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>CFBundleExecutable</key><string>bundled</string>
  <key>CFBundleIdentifier</key><string>org.leangtk.smoke</string>
  <key>CFBundleName</key><string>Smoke</string>
  <key>CFBundlePackageType</key><string>APPL</string>
</dict></plist>
PLIST
programs=("$out/services" "$out/surfaces" "$bundle/MacOS/bundled")
if [[ -n "${LGTK_SANITIZE:-}" ]]; then
    echo "macos-smoke: SKIPPED the Lean client: leanc has no sanitizer runtime"
else
    scripts/macos-lean.sh --driver scripts/macos-fixtures/Smoke.lean "$tmp/smoke"
    programs+=("$tmp/smoke")
fi
# Bound startup and teardown too, including a stalled AppKit main thread.
python3 -I - "${programs[@]}" <<'PY'
import os
import subprocess
import sys

for executable in sys.argv[1:]:
    print(f"== {executable.rsplit('/', 1)[-1]}", flush=True)
    # Only a program built with LGTK_COVERAGE writes this file.
    env = {**os.environ, "LLVM_PROFILE_FILE": executable + ".profraw"}
    subprocess.run([executable], check=True, timeout=30, env=env)
PY

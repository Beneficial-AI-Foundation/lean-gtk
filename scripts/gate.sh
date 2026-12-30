#!/usr/bin/env bash
# Full gate: build, tests, then every guard script that exists. Fails fast.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

ran=(); skipped=()
step() {
  local name="$1"; shift
  echo "== gate: $name"
  if ! "$@"; then
    echo "gate: FAILED at step: $name" >&2
    exit 1
  fi
  ran+=("$name")
}
guard() {
  local script="$1"
  if [ -f "$script" ]; then
    step "$script" bash "$script"
  else
    echo "== gate: $script skipped (not yet present)"
    skipped+=("$script")
  fi
}

step "lake build" lake build
# The library `Tests` too: live clients such as Tests/Backend/X11ShmLive.lean are not in `tests`.
step "lake build tests" lake build tests Tests
step "lake exe tests" lake exe tests
step "capability coverage" python3 -I scripts/test-capability-coverage.py
step "claim schema" python3 -I scripts/check-claims.py
step "claim controls" python3 -I scripts/test-claims.py
step "security report controls" python3 -I scripts/test-security-report.py
step "security report attacks" python3 -I scripts/test-security-report-attacks.py
step "payload stress" env LGTK_STRESS=1 LEAN_STACK_SIZE_KB=1024 lake exe tests --stress-probe
step "lake exe fuzz diff" lake exe fuzz diff
step "lake exe fuzz dbus" lake exe fuzz dbus 20000
step "lake exe fuzz wayland" lake exe fuzz wayland 20000
step "lake exe fuzz x11ext" lake exe fuzz x11ext 20000
step "lake exe fuzz desktop" lake exe fuzz desktop 20000
step "lake exe fuzz win" lake exe fuzz win 20000
step "lake exe fuzz macfiles" lake exe fuzz macfiles 20000
step "lake exe fuzz macime" lake exe fuzz macime 20000
step "lake exe fuzz macpinch" lake exe fuzz macpinch 20000
step "lake exe fuzz macwire" lake exe fuzz macwire 20000
step "lake exe fuzz pulse" lake exe fuzz pulse 20000
step "lake exe fuzz wav" lake exe fuzz wav 100000
step "lake exe fuzz png" lake exe fuzz png 20000
step "API pages" python3 -I scripts/gen-api-docs.py --check
guard scripts/check-hygiene.sh
guard scripts/test-hygiene.sh
guard scripts/check-specs.sh
guard scripts/check-launches.sh
step "property map" python3 -I scripts/check-property-map.py
# Fails for a claim that is refused and for a page that is out of date. A review that nobody has made yet is "unknown"
# and passes. Only the CI job on Linux runs this: the answers come from the sources, which are the same everywhere.
step "security report" python3 -I scripts/security-report.py --check
guard scripts/check-probes.sh
guard scripts/check-boundary.sh
guard scripts/check-tutorial.sh
guard scripts/check-consumer.sh
guard scripts/test-fuzz-campaign.sh
guard scripts/check-codegen.sh
guard scripts/test-posix.sh
guard scripts/test-macos-driver.sh
guard scripts/test-wayland-transport.sh
guard scripts/test-wayland-lean.sh
guard scripts/test-wayland-driver.sh
guard scripts/test-authentication.sh
guard scripts/wayland-clipboard.sh
guard scripts/test-audio.sh
guard scripts/test-shm.sh
step "scripts/pacing-test.sh --live" bash scripts/pacing-test.sh --live
if [ -f scripts/x11-smoke.sh ]; then
  step "scripts/x11-smoke.sh" scripts/with-xvfb.sh bash scripts/x11-smoke.sh
  step "scripts/x11-windows.sh" bash scripts/x11-windows.sh
  step "scripts/x11-clipboard.sh" bash scripts/x11-clipboard.sh
  step "scripts/x11-drop.sh" bash scripts/x11-drop.sh
  step "scripts/x11-notes.sh" bash scripts/x11-notes.sh
  guard scripts/x11-scale.sh
  guard scripts/x11-settings.sh
  guard scripts/x11-nes.sh
  guard scripts/x11-pdf.sh
  guard scripts/x11-no-cookie.sh
  guard scripts/x11-native-request.sh
  guard scripts/x11-driver-live.sh
  guard scripts/test-sealed-hello.sh
  guard scripts/test-restricted.sh
  guard scripts/test-profile-evidence.sh
  guard scripts/x11-late-effect.sh
  guard scripts/x11-task-exit.sh
  guard scripts/x11-pointer.sh
  guard scripts/x11-keys.sh
  guard scripts/x11-fields.sh
fi

echo "gate: PASS (ran ${#ran[@]}: ${ran[*]}; skipped ${#skipped[@]}: ${skipped[*]:-none})"

#!/usr/bin/env bash
# An application effect that another thread answers after 200 ms, with the real X11 driver on a
# private display (Plan.md §3.4, §4.11 C-2; docs/requests-plan.md §5.6). Linux only.
# Tests/Driver/LateLive.lean is the program and says what is checked. Here: clicks while the
# effect waits, and a bus that never answers. Never uses the caller's $DISPLAY.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "x11-late-effect: needs Linux, skipping"
  exit 0
fi
for tool in python3 xdotool; do
  if ! command -v "$tool" >/dev/null; then
    echo "x11-late-effect: missing $tool (install python3 and xdotool)" >&2
    exit 127
  fi
done

# As in scripts/test-shm.sh: the archive holds every toolkit module and C object.
lake build LeanGtk:static +Tests.Driver.LateLive:o
dir="$(mktemp -d /tmp/lgtk-late.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
lake env leanc .lake/build/ir/Tests/Driver/LateLive.c.o.export -o "$dir/live" \
  .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
scripts/with-xvfb.sh python3 -I - "$dir" <<'PY'
import socket
import subprocess
import sys
import time

folder = sys.argv[1]
live = folder + "/live"


def finish(proc, name):
    try:
        code = proc.wait(timeout=15)
    except subprocess.TimeoutExpired:
        proc.kill()
        proc.wait()
        raise SystemExit(f"x11-late-effect: {name} did not end")
    if code:
        raise SystemExit(f"x11-late-effect: {name} ended with {code}")


def xdo(*args):
    return subprocess.run(["xdotool", *args], capture_output=True, text=True, timeout=10)


# The pointer stays outside the window, except for the clicks.
xdo("mousemove", "1200", "700")
print("clicks and frames:", flush=True)
proc = subprocess.Popen([live, "busy"])
try:
    found = xdo("search", "--sync", "--onlyvisible", "--name", "^Late$").stdout.split()
    if len(found) != 1:
        raise SystemExit(f"x11-late-effect: expected one window, got {found}")
    xdo("mousemove", "--window", found[0], "80", "40")
    deadline = time.monotonic() + 10
    while proc.poll() is None and time.monotonic() < deadline:
        xdo("click", "1")
        time.sleep(0.02)
    finish(proc, "busy")
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()
xdo("mousemove", "1200", "700")

print("nothing else to do:", flush=True)
finish(subprocess.Popen([live, "quiet"]), "quiet")
print("quit while the effect waits:", flush=True)
finish(subprocess.Popen([live, "close"]), "close")
print("beside a bus that does not answer:", flush=True)
with socket.socket(socket.AF_UNIX) as bus:
    bus.bind(folder + "/bus")
    bus.listen(1)
    finish(subprocess.Popen([live, "portals", f"unix:path={folder}/bus"]), "portals")
PY
echo "x11-late-effect: ok"

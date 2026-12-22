#!/usr/bin/env bash
# Five seconds of idle X11 Counter uploads (Plan.md §7 phase 9).
# Measure complete client submissions, not screen refreshes or timer wakes.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

for tool in python3 xdotool import; do
  if ! command -v "$tool" >/dev/null; then
    echo "idle-test: missing $tool (install python3, xdotool and imagemagick)" >&2
    exit 127
  fi
done
lake build demo-counter

# Start a fresh authenticated display even when another test owns DISPLAY.
exec scripts/with-xvfb.sh python3 -I - <<'PY'
import pathlib
import runpy
import signal
import subprocess
import time


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)
png = runpy.run_path("scripts/png-check.py")
golden = pathlib.Path("Tests/golden/apps/counter-start.png")
_, _, expected, _ = png["decode"](golden.read_bytes())
proc = subprocess.Popen([".lake/build/bin/demo-counter", "--idle-test"])
try:
    # Mapping can precede the first PutImage. Exclude startup entirely from
    # the observation by waiting until Counter's actual pixels are visible.
    window = subprocess.check_output(
        ["xdotool", "search", "--sync", "--onlyvisible", "--name", "^Counter$"],
        timeout=10, text=True).strip()
    deadline = time.monotonic() + 10
    while True:
        if proc.poll() is not None:
            raise SystemExit(f"idle-test: Counter exited before painting (status {proc.returncode})")
        pixels = subprocess.check_output(
            ["import", "-silent", "-window", window, "-depth", "8", "rgba:-"], timeout=5)
        if pixels == expected:
            break
        if time.monotonic() >= deadline:
            raise SystemExit("idle-test: Counter never displayed the initial golden")
        time.sleep(0.05)

    # The driver checks that no flush occurred after the first second.
    # Independently require six seconds of life from visible paint onward,
    # so even a long startup cannot mask a premature exit.
    painted = time.monotonic_ns()
    time.sleep(6)
    observed = time.monotonic_ns() - painted
    if proc.poll() is not None or observed < 6_000_000_000:
        raise SystemExit(f"idle-test: observation ended early (status {proc.returncode})")

    code = proc.wait(timeout=5)
    errors = {
        2: "driver did not exit cleanly",
        3: "missing initial upload or invalid timestamps",
        4: "another frame was flushed more than one second after the first",
    }
    if code:
        raise SystemExit("idle-test: " + errors.get(code, f"Counter exited with status {code}"))
    print(f"idle-test: Counter flushed 0 frames in 5 s (observed_ns={observed}, startup allowance 1 s)")
except subprocess.TimeoutExpired as err:
    raise SystemExit(f"idle-test: timed out waiting for {err.cmd[0]}")
finally:
    if proc.poll() is None:
        proc.kill()
    proc.wait()
PY

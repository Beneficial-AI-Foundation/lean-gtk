#!/usr/bin/env bash
# Native Counter and RGB24 throughput against private Xvfb (Plan.md §7, phase 7).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

if [[ -z ${DISPLAY:-} || -z ${XAUTHORITY:-} || ${LGTK_XVFB:-} != "${DISPLAY:-}:${XAUTHORITY:-}" ]]; then
  exec scripts/with-xvfb.sh bash scripts/x11-smoke.sh
fi
for tool in python3 xdotool import; do
  if ! command -v "$tool" >/dev/null; then
    echo "x11-smoke: missing $tool (install python3, xdotool and imagemagick)" >&2
    exit 127
  fi
done
lake build demo-counter demo-pixels

exec python3 -I - <<'PY'
import contextlib
import pathlib
import re
import runpy
import signal
import subprocess
import time

png = runpy.run_path("scripts/png-check.py")


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], text=True, timeout=10).strip()


@contextlib.contextmanager
def demo(binary, title, width, height, *args):
    proc = subprocess.Popen([".lake/build/bin/" + binary, *args], stdout=subprocess.PIPE, text=True)
    try:
        window = xdo("search", "--sync", "--onlyvisible", "--name", f"^{title}$")
        geometry = xdo("getwindowgeometry", "--shell", window)
        dims = dict(row.split("=", 1) for row in geometry.splitlines())
        if (int(dims["WIDTH"]), int(dims["HEIGHT"])) != (width, height):
            raise SystemExit(f"{title}: expected {width}x{height}, got {geometry}")
        yield proc, window
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
        proc.stdout.close()


def expect_frame(proc, window, name):
    path = pathlib.Path("Tests/golden/apps") / (name + ".png")
    width, height, expected, _ = png["decode"](path.read_bytes())
    if (width, height) != (320, 198):
        raise SystemExit(f"{path}: expected 320x198")
    # Mapping and typing can both finish before the corresponding PutImage.
    # Read the whole client window until two consecutive captures agree.
    deadline = time.monotonic() + 10
    matched = False
    while True:
        if proc.poll() is not None:
            raise SystemExit(f"Counter exited early with status {proc.returncode}")
        pixels = subprocess.check_output(
            ["import", "-silent", "-window", window, "-depth", "8", "rgba:-"], timeout=5)
        if matched and pixels == expected:
            print(f"x11-smoke: {name} 320x198 exact RGBA match", flush=True)
            return
        matched = pixels == expected
        if time.monotonic() >= deadline:
            detail = "unstable frame" if matched else png["first_diff"](expected, pixels, width)
            raise SystemExit(f"{path}: {detail}")
        time.sleep(0.05)


with demo("demo-counter", "Counter", 320, 198) as (counter, window):
    xdo("windowfocus", "--sync", window)
    expect_frame(counter, window, "counter-start")
    xdo("mousemove", "--window", window, "213", "122", "click", "1")
    xdo("mousemove", "--window", window, "158", "76", "click", "1")
    xdo("type", "--delay", "100", "Ada")
    expect_frame(counter, window, "counter-ada")

with demo("demo-pixels", "Sunset", 256, 240, "--seconds", "5") as (pixels, window):
    report, _ = pixels.communicate(timeout=20)
    print(report, end="")
    match = re.fullmatch(r"256x240 RGB24: uploads=(\d+) elapsed_ns=(\d+) fps=\d+\.\d+", report.strip())
    if pixels.returncode != 0 or not match:
        raise SystemExit(f"demo-pixels: invalid result or exit status {pixels.returncode}")
    # Count completed client submissions. N uploads span N-1 intervals.
    uploads, elapsed = map(int, match.groups())
    if elapsed <= 0 or (uploads - 1) * 1_000_000_000 < 60 * elapsed:
        raise SystemExit("demo-pixels: expected at least 60 submissions/s")
PY

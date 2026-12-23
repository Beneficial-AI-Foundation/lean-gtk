#!/usr/bin/env bash
# Native Counter, two windows and RGB24 animation against private Xvfb (Plan.md §7, phase 7,
# and tasks 19.2a, 19.2b). Every picture is read back and compared byte for byte, first on the
# given server and then on one without MIT-SHM (--plain). The first pass also requires that
# the pixels went through shared memory and that no segment is left.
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

python3 -I - "${1:-shared}" <<'PY'
import contextlib
import os
import pathlib
import re
import runpy
import signal
import subprocess
import sys
import time

shared = sys.argv[1] != "--plain"
png = runpy.run_path("scripts/png-check.py")


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], text=True, timeout=10).strip()


def server():
    number = os.environ["DISPLAY"].split(".")[0]
    for entry in pathlib.Path("/proc").iterdir():
        if entry.name.isdecimal():
            with contextlib.suppress(OSError):
                args = (entry / "cmdline").read_bytes().split(b"\0")
                if args[0].endswith(b"Xvfb") and number.encode() in args:
                    return entry
    raise SystemExit("x11-smoke: no server process")


xvfb = server()


def segments(count, what):
    # The number of our segments that the server has mapped.
    count = count if shared else 0
    deadline = time.monotonic() + 5
    while (found := (xvfb / "maps").read_text().count("memfd:lgtk-shm")) != count:
        if time.monotonic() >= deadline:
            raise SystemExit(f"{what}: {found} segments, expected {count}")
        time.sleep(0.02)


def capture(window):
    return subprocess.check_output(
        ["import", "-silent", "-window", window, "-depth", "8", "rgba:-"], timeout=5)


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
    segments(2, "Counter")

segments(0, "after Counter")


def solid(window, width, height, rgb):
    expected = bytes((*rgb, 255)) * (width * height)
    deadline = time.monotonic() + 6
    while capture(window) != expected:
        if time.monotonic() >= deadline:
            raise SystemExit(f"window {window}: expected {width}x{height} of {rgb}")
        time.sleep(0.02)


blue, green, red, purple = (22, 83, 154), (15, 116, 101), (180, 64, 50), (112, 62, 151)
with demo("demo-counter", "Left-0-0-on", 320, 198, "--windows-test") as (pair, left):
    right = xdo("search", "--sync", "--onlyvisible", "--name", "^Right-0-0-on$")
    xdo("windowmove", "--sync", right, "400", "20")
    for turn in range(1, 7):
        for window, width, height, colours in ((left, 320, 198, (blue, green)),
                                               (right, 144, 96, (red, purple))):
            xdo("mousemove", "--window", window, "20", "20", "click", "1")
            solid(window, width, height, colours[turn % 2])
    segments(4, "two windows")
    xdo("windowfocus", "--sync", right, "key", "Escape")
    segments(2, "one window closed")
    solid(left, 320, 198, blue)
    xdo("windowfocus", "--sync", left, "key", "Escape")
    if pair.wait(timeout=5):
        raise SystemExit("windows test exited with an error")
segments(0, "after both windows")
print("x11-smoke: two windows, exact RGBA through 12 frames", flush=True)


# An independent model of apps/DemoPixels.lean, to name the animation step on the screen.
def wave(k, p):
    return abs(k % (2 * p) - p)


def colour(x, y):
    dx, dy = wave(x + 98, 256), wave(y + 185, 256)
    if y + wave(x, 128) // 4 + wave(x + 40, 32) // 2 > 140:
        return 34, 29, 73
    if y + (wave(x + 64, 64) + wave(x + 16, 16) // 2) // 2 > 121:
        return 81, 49, 114
    if y + wave(x + 39, 128) // 3 + wave(x, 16) // 2 > 117:
        return 154, 77, 133
    if dx * dx + dy * dy < 29 * 29 and (y < 79 or y % 5):
        return 255, 236, 160
    if y < 50 and (x * 811 + y * 173 + x * y) % 887 == 0:
        return 255, 222, 209
    return min(253, 39 + y * 2), 31 + y, 108 + wave(y, 54)


rows = []
for y in range(240):
    row = [colour(x, min(y, 239 - y)) for x in range(256)]
    if y >= 120:
        row = [((3 * r + 21) // 4, (3 * g + 25) // 4, (3 * b + 109) // 4) for r, g, b in row]
    rows.append([bytes((*c, 255)) for c in row + row])


def step(tick, scale):
    out = []
    for y, row in enumerate(rows):
        shift = 0 if y < 120 else (wave(y * y + tick, 12) * (y - 108) // 80
                                   + wave(y * 19 + tick // 2, 7))
        out.append(b"".join(c * scale for c in row[shift:shift + 256]) * scale)
    return b"".join(out)


def animated(window, scale):
    """The window shows one whole step of the animation, never a mixture of two."""
    picture = capture(window)
    # The waves repeat after 24 and 28 steps, so 168 steps are all there are.
    return any(picture == step(tick, scale) for tick in range(168))


with demo("demo-pixels", "Sunset", 256, 240, "--seconds", "4") as (pixels, window):
    report, _ = pixels.communicate(timeout=20)
    print(report, end="")
    match = re.fullmatch(r"256x240 RGB24: uploads=(\d+) elapsed_ns=(\d+) fps=\d+\.\d+", report.strip())
    if pixels.returncode != 0 or not match:
        raise SystemExit(f"demo-pixels: invalid result or exit status {pixels.returncode}")
    # Count completed client submissions. N uploads span N-1 intervals.
    uploads, elapsed = map(int, match.groups())
    if elapsed <= 0 or (uploads - 1) * 1_000_000_000 < 60 * elapsed:
        raise SystemExit("demo-pixels: expected at least 60 submissions/s")

with demo("demo-pixels", "Sunset", 256, 240, "--seconds", "60") as (pixels, window):
    segments(2, "demo-pixels")
    if not all(animated(window, 1) for _ in range(5)):
        raise SystemExit("demo-pixels: a capture is not a frame of the animation")
    # Resize without a pause between the sizes while frames are in flight.
    for size in range(260, 400, 10):
        xdo("windowsize", window, str(size), str(size - 7))
    xdo("windowsize", "--sync", window, "512", "480")
    deadline = time.monotonic() + 5
    while not animated(window, 2):
        if time.monotonic() >= deadline:
            raise SystemExit("demo-pixels: wrong picture after the resize")
    segments(2, "demo-pixels after a resize")
    if not all(animated(window, 2) for _ in range(5)):
        raise SystemExit("demo-pixels: a resized capture is not a frame of the animation")
    pixels.terminate()  # An animation that is killed leaves nothing either.
    pixels.wait(timeout=5)
segments(0, "after demo-pixels")
print("x11-smoke: 10 captures of demo-pixels equal whole animation steps, before and after a resize")
PY
if [[ ${1:-} != --plain ]]; then
  echo "x11-smoke: again without MIT-SHM"
  exec env -u DISPLAY xvfb-run -a -s "-screen 0 1280x800x24 -extension MIT-SHM" sh -c '
    export LGTK_XVFB="$DISPLAY:$XAUTHORITY"
    exec bash scripts/x11-smoke.sh --plain'
fi

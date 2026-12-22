#!/usr/bin/env bash
# Optional live RandR 1.5 integration check (Plan.md §4.10). Requires the
# standard Xvfb test tools and libXrandr.so.2 on the test host only.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in xvfb-run xauth python3 xdotool import; do
  if ! command -v "$tool" >/dev/null; then
    if [[ ${CI:-} == 1 || ${CI:-} == true ]]; then
      echo "x11-scale: missing $tool" >&2
      exit 1
    fi
    echo "x11-scale: skipped (missing $tool)"
    exit 0
  fi
done
lake build demo-counter
exec scripts/with-xvfb.sh python3 -I - <<'PY'
import ctypes as c
import os
import subprocess
import time

def unavailable(reason):
    if os.environ.get("CI") in ("1", "true"):
        raise SystemExit(f"x11-scale: {reason}")
    print(f"x11-scale: skipped ({reason})")
    raise SystemExit(0)


try:
    x = c.CDLL("libX11.so.6")
    rr = c.CDLL("libXrandr.so.2")
    rr.XRRSetMonitor.restype = rr.XRRDeleteMonitor.restype = None
except (OSError, AttributeError):
    unavailable("requires libXrandr with monitor support")


class Monitor(c.Structure):
    _fields_ = [("name", c.c_ulong)] + [
        (field, c.c_int) for field in
        "primary automatic count x y width height mm_width mm_height".split()
    ] + [("outputs", c.POINTER(c.c_ulong))]


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], text=True, timeout=6).strip()


def wait(description, matches):
    end = time.monotonic() + 8
    while time.monotonic() < end:
        if proc.poll() is not None:
            raise SystemExit(f"{description}: early exit {proc.returncode}")
        if matches():
            return
        time.sleep(.05)
    raise SystemExit(f"timeout waiting for {description}")


def strip(height, colour):
    # Geometry stays at 144x96 device pixels. The protected 32 logical
    # pixel strip and the hit-testable body must agree after reflow.
    row = bytes((*colour, 255)) * 144

    def matches():
        pixels = subprocess.check_output(
            ["import", "-silent", "-window", right, "-depth", "8", "rgba:-"], timeout=5)
        at = height * len(row)
        return (len(pixels) == 96 * len(row) and pixels[at:] == row * (96 - height)
                and (not height or pixels[at-len(row):at] != row))

    wait(f"{height}px protected strip", matches)


def notify(mm):
    # Xvfb does not announce SetMonitor by itself. Updating the physical
    # screen size emits actual change notifications without resizing pixels.
    rr.XRRSetScreenSize(display, root, 1280, 800, mm, 212)
    x.XSync(display, 0)


x.XOpenDisplay.restype = c.c_void_p
x.XDefaultRootWindow.restype = x.XInternAtom.restype = c.c_ulong
display = c.c_void_p(x.XOpenDisplay(None))
if not display:
    raise SystemExit("failed to open private Xvfb display")
major, minor = c.c_int(), c.c_int()
if (not rr.XRRQueryVersion(display, c.byref(major), c.byref(minor))
        or (major.value, minor.value) < (1, 5)):
    unavailable("Xvfb lacks RandR 1.5")
root = c.c_ulong(x.XDefaultRootWindow(display))
name = c.c_ulong(x.XInternAtom(display, b"LeanGtk-Dense", 0))
dense = Monitor(name.value, 1, 0, 0, 640, 0, 640, 800, 85, 106, None)
red, purple = (180, 64, 50), (112, 62, 151)
proc = subprocess.Popen([".lake/build/bin/demo-counter", "--windows-test"])
try:
    left = xdo("search", "--sync", "--onlyvisible", "--name", "^Left-0-0-on$")
    right = xdo("search", "--sync", "--onlyvisible", "--name", "^Right-0-0-on$")
    xdo("windowmove", "--sync", right, "740", "20")
    xdo("windowfocus", "--sync", left, "key", "F3")
    strip(32, red)
    rr.XRRSetMonitor(display, root, c.byref(dense))
    notify(310)
    strip(64, red)
    xdo("mousemove", "--window", right, "120", "45", "click", "1")
    xdo("mousemove", "--window", right, "120", "82", "click", "1")
    wait("one body click", lambda: xdo("getwindowname", right) == "Right-0-1-on")
    strip(64, purple)
    xdo("windowmove", "--sync", right, "380", "20")
    strip(32, purple)
    xdo("windowmove", "--sync", right, "740", "20")
    strip(64, purple)
    rr.XRRDeleteMonitor(display, root, name)
    notify(339)
    strip(32, purple)
    for wid in (right, left):
        xdo("windowfocus", "--sync", wid, "key", "Escape")
    if proc.wait(timeout=6):
        raise SystemExit("counter exited with an error")
    print("x11-scale: live RandR refresh, 1x/2x moves, pointer mapping and removal OK")
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()
    x.XCloseDisplay(display)
PY

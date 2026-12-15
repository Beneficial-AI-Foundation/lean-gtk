#!/usr/bin/env bash
# XSETTINGS acquisition, replacement and fallback on a private display.
# Test-only ctypes peer. No dependency in the toolkit (Plan.md §4.9–10).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in xvfb-run xauth python3 xdotool import; do command -v "$tool" >/dev/null; done
lake build demo-counter
exec scripts/with-xvfb.sh timeout 45 python3 -I - <<'PY'
import pathlib
import runpy
import subprocess
import time

manager = runpy.run_path("scripts/settings-x11.py")
x, d, settings = manager["x"], manager["d"], manager["settings"]
acquire, change = manager["acquire"], manager["change"]


def wait(label, predicate):
    deadline = time.monotonic() + 5
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            raise SystemExit(f"{label}: Counter exited early ({proc.returncode})")
        pixels = subprocess.check_output(
            ["import", "-silent", "-window", window, "-depth", "8", "rgba:-"], timeout=4)
        if len(pixels) == 320*198*4 and predicate(pixels):
            return pixels
        time.sleep(.03)
    raise SystemExit(f"timeout waiting for {label}")


golden = pathlib.Path("Tests/golden/apps/counter-start.png")
_, _, light, _ = runpy.run_path("scripts/png-check.py")["decode"](golden.read_bytes())
dark_field = bytes((30, 36, 48, 255)) * 30
proc = subprocess.Popen([".lake/build/bin/demo-counter"])
try:
    window = subprocess.check_output(["xdotool", "search", "--sync", "--onlyvisible",
                                      "--name", "^Counter$"], text=True, timeout=6).strip()
    wait("unmanaged display", lambda p: p == light)
    first = acquire(b"Adwaita-dark")
    dark = wait("dark palette", lambda p: dark_field in p)
    change(first, 2, b"Adwaita-dark", 144)
    wait("text scale only", lambda p: dark_field in p and p != dark)
    change(first, 3, b"Adwaita-dark")
    wait("reset text scale", lambda p: p == dark)
    x.XDeleteProperty(d, first, settings)
    x.XSync(d, 0)
    wait("deleted property", lambda p: p == light)
    change(first, 4, b"Adwaita-dark")
    wait("property restored", lambda p: p == dark)
    second = acquire(b"Adwaita")
    wait("owner replacement", lambda p: p == light)
    x.XDestroyWindow(d, first)
    change(second, 2, b"Adwaita-dark")
    wait("replacement update", lambda p: p == dark)
    x.XDestroyWindow(d, second)
    x.XSync(d, 0)
    wait("manager destroyed", lambda p: p == light)
    print("x11-settings: acquisition, DPI, property loss, replacement and exact fallback OK")
finally:
    if proc.poll() is None:
        proc.terminate()
    proc.wait(timeout=3)
    x.XCloseDisplay(d)
PY

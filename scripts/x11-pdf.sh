#!/usr/bin/env bash
# Plan §1.4 R-PDF. Drive the same mock document on headless and private X11.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lake build demo-pdf
.lake/build/bin/demo-pdf --headless
echo "Coast atlas headless placeholder and first page OK"
exec scripts/with-xvfb.sh python3 -I - <<'PY'
import subprocess
import time


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], timeout=10, text=True).strip()


def status(suffix):
    expected = "Coast atlas" + suffix
    deadline = time.monotonic() + 40
    while time.monotonic() < deadline:
        if client.poll() is not None:
            raise SystemExit("Coast atlas exited before " + expected)
        title = xdo("getwindowname", window)
        if title == expected:
            return
        time.sleep(.03)
    raise SystemExit(f"expected {expected}, got {title}")


client = subprocess.Popen([".lake/build/bin/demo-pdf"])
try:
    window = xdo("search", "--onlyvisible", "--sync", "--name", "^Coast atlas - Page 1$")
    if not window.isdecimal():
        raise SystemExit("expected a single Coast atlas window")
    xdo("windowfocus", "--sync", window)
    for key, suffix in [("ctrl+f", "Find"), ("Escape", "Page 1"), ("ctrl+o", "Open sample"),
                        ("Return", "Selected"), ("Return", "Opened"), ("Page_Down", "Page 2"),
                        ("ctrl+s", "Save sample"), ("Return", "Selected"), ("Return", "Saved"),
                        ("ctrl+w", "Confirm")]:
        xdo("key", key)
        status(" - " + suffix)
    xdo("key", "Escape")
    xdo("key", "ctrl+q")
    if client.wait(timeout=30) != 0:
        raise SystemExit("Coast atlas quit failed")
    print("x11-pdf: find, cancel, open, page turn, save, confirmation and quit OK")
finally:
    if client.poll() is None:
        client.kill()
    client.wait()
PY

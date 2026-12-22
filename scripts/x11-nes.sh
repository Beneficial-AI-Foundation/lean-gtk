#!/usr/bin/env bash
# Plan §1.4 R-NES-1, R-NES-5 and R-NES-8. Use the independent XDND peer.
# --mute: a test never plays on the sound server of whoever runs it.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lake build demo-nes
.lake/build/bin/demo-nes --headless
scripts/with-xvfb.sh .lake/build/bin/demo-nes --mute --measure
exec scripts/with-xvfb.sh python3 -I - <<'PY'
import subprocess
import time


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], timeout=10, text=True).strip()


def status(suffix):
    expected = "Lantern Bay" + suffix
    deadline = time.monotonic() + 12
    while time.monotonic() < deadline:
        if client.poll() is not None:
            raise SystemExit("Lantern Bay exited before " + expected)
        title = xdo("getwindowname", window)
        if title == expected:
            return
        time.sleep(.03)
    raise SystemExit(f"expected {expected}, got {title}")


client = subprocess.Popen([".lake/build/bin/demo-nes", "--mute"])
try:
    window = xdo("search", "--onlyvisible", "--sync", "--name", "^Lantern Bay$")
    if not window.isdecimal():
        raise SystemExit("expected a single Lantern Bay window")
    xdo("windowfocus", "--sync", window)
    for key, suffix in [("F2", " - Open"), ("Escape", ""), ("ctrl+o", " - Open"),
                        ("Return", " - Selected"), ("Return", " - Signal")]:
        xdo("key", key)
        status(suffix)
    subprocess.run(["python3", "-I", "scripts/xdnd-peer.py", "--window", window,
                    "--mode", "incr"], check=True, timeout=20)
    status(" - Dropped 2")
    xdo("key", "Escape")
    if client.wait(timeout=10) != 0:
        raise SystemExit("Lantern Bay quit failed")
    print("x11-nes: cancel, open, select, confirm, two INCR grants and quit OK")
finally:
    if client.poll() is None:
        client.kill()
    client.wait()
PY

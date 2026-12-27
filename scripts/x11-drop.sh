#!/usr/bin/env bash
# A real external v5 client supplies URI bytes and observes protocol replies.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in python3 xdotool; do
  command -v "$tool" >/dev/null || { echo "x11-drop needs $tool" >&2; exit 127; }
done
lake build demo-counter
exec scripts/with-xvfb.sh python3 -I - <<'PY'
import signal
import subprocess
import time


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], text=True, timeout=8).strip()


def check(expected):
    end = time.monotonic() + 6
    while time.monotonic() < end:
        if client.poll() is not None:
            raise SystemExit("file drop target exited early")
        title = xdo("getwindowname", wid)
        if title == expected:
            return
        if title == "Drop-failed":
            raise SystemExit("wrong file paths or drop position")
        time.sleep(0.02)
    raise SystemExit(f"expected {expected}, got {title}")


def key(name):
    xdo("windowfocus", "--sync", wid, "key", name)


def offer(mode, expected):
    subprocess.run(["python3", "-I", "scripts/xdnd-peer.py", "--window", wid,
                    "--mode", mode], check=True, timeout=15)
    check(expected)


client = subprocess.Popen([".lake/build/bin/demo-counter", "--drop-test"])
try:
    wid = xdo("search", "--sync", "--onlyvisible", "--name", "^Drop-0$")
    if not wid.isdecimal():
        raise SystemExit("expected a single drop target")
    xdo("windowmove", "--sync", wid, "119", "81")
    for mode in ("refused", "lost", "invalid", "cancel", "timeout"):
        offer(mode, "Drop-0")
    # Sources that close during the hover or right after the drop (issue #47).
    for mode in ["vanish"] * 10 + ["gone"] * 10:
        offer(mode, "Drop-0")
    # The last one may still hold the target, for 5 seconds at most.
    time.sleep(5.5)
    check("Drop-0")
    offer("direct", "Drop-1")
    key("F2")
    check("Drop-1-off")
    offer("disabled", "Drop-1-off")
    key("F2")
    check("Drop-1")
    offer("incr", "Drop-2")
    key("Escape")
    if client.wait(timeout=6) != 0:
        raise SystemExit("file drop target failed to close")
    print("x11-drop: two exact deliveries, refusal, cancellation, 20 vanished sources and registration OK")
finally:
    if client.poll() is None:
        client.kill()
    client.wait()
PY

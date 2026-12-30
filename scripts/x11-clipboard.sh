#!/usr/bin/env bash
# Two actual application processes, distinct authenticated X11 connections.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in python3 xdotool; do
  command -v "$tool" >/dev/null || { echo "x11-clipboard needs $tool" >&2; exit 127; }
done
lake build demo-counter
if [[ "$(uname -s)" == Linux ]]; then
  command -v import >/dev/null || { echo "restricted-hello needs ImageMagick" >&2; exit 127; }
  lake build demo-hello restricted-hello tests-restricted-clipboard
  scripts/with-xvfb.sh python3 -I scripts/test-restricted-hello.py
  scripts/with-xvfb.sh python3 -I scripts/test-restricted-clipboard.py
fi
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


def key(name, command):
    xdo("windowfocus", "--sync", ids[name], "key", command)


def check(name, count):
    expected = f"{name}-{count}"
    end = time.monotonic() + 8
    while time.monotonic() < end:
        if any(p.poll() is not None for p in clients):
            raise SystemExit("clipboard client exited early")
        title = xdo("getwindowname", ids[name])
        if title == expected:
            return
        if title.endswith("-failed"):
            raise SystemExit(f"{name} received incorrect clipboard text")
        time.sleep(0.03)
    raise SystemExit(f"expected {expected}, got {title}")


def vanish(mode):
    """Another program asks for the text and closes (issue #47)."""
    subprocess.run(["python3", "-I", "scripts/x11-requestor.py", mode], check=True, timeout=15)


clients = []
ids = {}
try:
    for name in ("Owner", "Reader"):
        clients.append(subprocess.Popen([".lake/build/bin/demo-counter",
                                         "--clipboard-" + name.lower()]))
        wid = xdo("search", "--sync", "--onlyvisible", "--name", f"^{name}-0$")
        if not wid.isdecimal():
            raise SystemExit(f"expected one {name} window")
        ids[name] = wid
    # No client owns CLIPBOARD yet. A refusal must release the slot, leave
    # the model untouched and allow the following copy to run.
    key("Owner", "F3")
    # The title changes only after an exact paste, including the owner's
    # self-read queued behind its claim. Finally reverse ownership.
    for n, (sender, receiver) in enumerate([("Owner", "Reader"), ("Owner", "Reader"),
                                            ("Reader", "Owner")], 1):
        key(sender, "F2")
        check(sender, n)
        # The second text is long, so it goes in parts.
        for _ in range(10):
            vanish("ask")
            if n == 2:
                vanish("part")
        key(receiver, "F3")
        check(receiver, n)
    for name, proc in zip(ids, clients):
        key(name, "Escape")
        if proc.wait(timeout=5) != 0:
            raise SystemExit(f"{name} failed to shut down")
    print("x11-clipboard: UTF-8, INCR (262123 bytes), reversed ownership, 40 vanished requestors OK")
finally:
    for proc in clients:
        if proc.poll() is None:
            proc.kill()
        proc.wait()
PY

#!/usr/bin/env bash
# Plan.md §4.6, §4.10, §4.11. Both clients use the shipped Lean X11 driver.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in python3 xdotool; do
  command -v "$tool" >/dev/null || { echo "x11-notes needs $tool" >&2; exit 127; }
done
lake build demo-notes
exec scripts/with-xvfb.sh python3 -I - <<'PY'
import ctypes as c
import signal
import subprocess
import time


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)
clients = []


def start(mode):
    proc = subprocess.Popen([".lake/build/bin/demo-notes", mode])
    clients.append(proc)
    return proc


def xdo(*args):
    return subprocess.check_output(["xdotool", *map(str, args)], text=True, timeout=20).strip()


def position(title, x, y, width, height):
    wid = xdo("search", "--sync", "--onlyvisible", "--name", "^" + title + "$")
    if not wid.isdecimal():
        raise SystemExit("expected one visible " + title)
    xdo("windowmove", "--sync", wid, x, y)
    geometry = dict(line.split("=", 1) for line in xdo("getwindowgeometry", "--shell", wid).splitlines())
    if [int(geometry[k]) for k in ("X", "Y", "WIDTH", "HEIGHT")] != [x, y, width, height]:
        raise SystemExit(f"wrong {title} geometry {geometry}")
    return wid


def wait(wid, expected):
    end = time.monotonic() + 30
    while time.monotonic() < end:
        if any(proc.poll() is not None for proc in clients):
            raise SystemExit("Notes client exited early")
        title = xdo("getwindowname", wid)
        if title == expected:
            return
        if title.endswith(" - Failed"):
            raise SystemExit("incorrect result for " + expected)
        time.sleep(0.05)
    raise SystemExit(f"expected {expected}, got {title}")


def check(index, status):
    wait(editor, f"Field Notes - {index} - {status}")


def click(wid, x, y):
    xdo("windowfocus", "--sync", wid, "mousemove", "--window", wid, x, y, "click", 1)


def key(wid, name):
    xdo("windowfocus", "--sync", wid, "key", name)


def claimed(wid):
    # Copy requested acknowledges the gesture. Wait for the X server to
    # record the owner before asking the independent Lean reader for data.
    x = c.CDLL("libX11.so.6")
    x.XOpenDisplay.argtypes = [c.c_char_p]
    x.XOpenDisplay.restype = c.c_void_p
    x.XInternAtom.argtypes = [c.c_void_p, c.c_char_p, c.c_int]
    x.XInternAtom.restype = c.c_ulong
    x.XGetSelectionOwner.argtypes = [c.c_void_p, c.c_ulong]
    x.XGetSelectionOwner.restype = c.c_ulong
    x.XCloseDisplay.argtypes = [c.c_void_p]
    d = x.XOpenDisplay(None)
    if not d:
        raise SystemExit("cannot query private display")
    try:
        atom = x.XInternAtom(d, b"CLIPBOARD", 0)
        end = time.monotonic() + 12
        while time.monotonic() < end:
            if x.XGetSelectionOwner(d, atom) == int(wid):
                return
            time.sleep(0.05)
        raise SystemExit("Notes did not claim the clipboard")
    finally:
        x.XCloseDisplay(d)


def close(proc, wid, chord):
    key(wid, chord)
    if proc.wait(timeout=20) != 0:
        raise SystemExit("Notes client failed on shutdown")
    clients.remove(proc)


try:
    # Centers recorded by Tests.Apps.Notes.inspect at scale one.
    notes = start("--scripted")
    editor = position("Field Notes - 1 - Ready", 340, 60, 608, 496)
    library = position("Field Notes - Library", 20, 60, 288, 420)
    click(editor, 229, 32)
    check(1, "Edit menu")
    click(editor, 302, 109)
    check(1, "Copy requested")
    claimed(editor)

    # The reader knows the expected bytes but shares no model or X11 connection.
    reader = start("--clipboard-reader")
    peer = position("Notes reader - Ready", 980, 60, 220, 100)
    key(peer, "F3")
    wait(peer, "Notes reader - Exact")
    close(reader, peer, "Escape")
    print("x11-notes: independent Lean clipboard reader matched all 165 bytes", flush=True)

    key(editor, "ctrl+n")
    check(4, "New")
    click(editor, 458, 32)
    check(4, "Pasted")
    click(library, 67, 154)
    check(2, "Selected")
    click(editor, 185, 32)
    check(2, "File menu")
    click(editor, 241, 109)
    check(2, "Choosing")
    click(editor, 215, 191)
    click(editor, 240, 335)
    check(5, "Opened")

    key(editor, "ctrl+r")
    check(5, "Renaming")
    # A modal must survive input to both background windows. The final
    # acknowledgement requires this same note and the new name.
    click(library, 67, 154)
    click(editor, 539, 32)
    click(editor, 241, 227)
    key(editor, "ctrl+a")
    xdo("type", "sunrise")
    click(editor, 262, 267)
    check(5, "Renamed")
    print("x11-notes: paste, shared library, menus, shortcuts, chooser and modal rename OK", flush=True)

    subprocess.run(["python3", "-I", "scripts/xdnd-peer.py", "--window", editor,
                    "--mode", "incr", "--x", "89", "--y", "463",
                    "--uri", "file:///tmp/sea%20glass.txt", "--uri", "file:///tmp/cove.txt"],
                   check=True, timeout=20)
    check(5, "Attached")
    close(notes, editor, "ctrl+q")
    print("x11-notes: external file grants and shutdown OK")
finally:
    for proc in clients:
        if proc.poll() is None:
            proc.kill()
        proc.wait()
PY

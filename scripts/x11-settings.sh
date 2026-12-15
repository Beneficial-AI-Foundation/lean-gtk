#!/usr/bin/env bash
# XSETTINGS acquisition, replacement and fallback on a private display.
# Test-only ctypes peer. No dependency in the toolkit (Plan.md §4.9–10).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in xvfb-run xauth python3 xdotool import; do command -v "$tool" >/dev/null; done
lake build demo-counter
exec scripts/with-xvfb.sh timeout 45 python3 -I - <<'PY'
import ctypes as c
import pathlib
import runpy
import struct
import subprocess
import time

x = c.CDLL("libX11.so.6")
word = c.c_ulong
display = c.c_void_p
x.XOpenDisplay.restype = display
x.XDefaultRootWindow.restype = x.XInternAtom.restype = word
x.XCreateSimpleWindow.restype = x.XGetSelectionOwner.restype = word
d = display(x.XOpenDisplay(None))
if not d:
    raise SystemExit("cannot open test server")
root = word(x.XDefaultRootWindow(d))
manager, selection, settings = [word(x.XInternAtom(d, name, 0)) for name in
                                (b"MANAGER", b"_XSETTINGS_S0", b"_XSETTINGS_SETTINGS")]


class Message(c.Structure):
    _fields_ = [("type", c.c_int), ("serial", word), ("sent", c.c_int),
                ("display", display), ("window", word), ("atom", word),
                ("format", c.c_int), ("data", c.c_long * 5)]


class Property(c.Structure):
    _fields_ = Message._fields_[:6] + [("time", word), ("state", c.c_int)]


class Event(c.Union):
    _fields_ = [("msg", Message), ("property", Property), ("pad", c.c_long * 24)]


def change(w, serial, theme, dpi=96):
    def padded(b):
        return b + bytes(-len(b) % 4)

    def entry(tag, name, value):
        return (struct.pack("<BxH", tag, len(name)) + padded(name) +
                struct.pack("<I", serial) + value)

    b = (struct.pack("<B3xII", 0, serial, 2) +
         entry(1, b"Net/ThemeName", struct.pack("<I", len(theme)) + padded(theme)) +
         entry(0, b"Xft/DPI", struct.pack("<i", dpi * 1024)))
    x.XChangeProperty(d, w, settings, settings, 8, 0, b, len(b))
    x.XSync(d, 0)


def acquire(theme):
    w = word(x.XCreateSimpleWindow(d, root, 0, 0, 1, 1, 0, 0, 0))
    x.XSelectInput(d, w, 1 << 22)
    change(w, 1, theme)
    ev = Event()
    x.XWindowEvent(d, w, 1 << 22, c.byref(ev))
    stamp = ev.property.time
    x.XSetSelectionOwner(d, selection, w, word(stamp))
    if x.XGetSelectionOwner(d, selection) != w.value:
        raise SystemExit("could not acquire XSETTINGS selection")
    ev.msg = Message(33, 0, 0, d, root, manager, 32, (stamp, selection.value, w.value, 0, 0))
    if not x.XSendEvent(d, root, 0, 1 << 17, c.byref(ev)):
        raise SystemExit("MANAGER announcement failed")
    x.XSync(d, 0)
    return w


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

"""Observe Hello's real frames and both X11 text selections on private Xvfb.

Hold both selections from before startup through process exit. A conversion
reaches the owner as SelectionRequest. Another accepted claim (or release)
causes SelectionClear, even if the claimant immediately closes. This peer
observes server-delivered events, not requests rejected inside the X server.
"""
import ctypes as c
import os
import signal
import subprocess
import sys
import time


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)
display = os.environ.get("DISPLAY")
authority = os.environ.get("XAUTHORITY")
if not display or not authority or os.environ.get("LGTK_XVFB") != f"{display}:{authority}":
    raise SystemExit("restricted-hello: requires scripts/with-xvfb.sh")

I, U, L, D = c.c_int, c.c_ulong, c.c_long, c.c_void_p
x = c.CDLL("libX11.so.6")


def bind(name, result, *args):
    fn = getattr(x, "X" + name)
    fn.restype, fn.argtypes = result, args
    return fn


class Message(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("sent", I), ("display", D), ("window", U),
                ("atom", U), ("format", I), ("data", L * 5)]


class Event(c.Union):
    _fields_ = [("type", I), ("message", Message), ("pad", L * 24)]


opened = bind("OpenDisplay", D, c.c_char_p)
close = bind("CloseDisplay", I, D)
root = bind("DefaultRootWindow", U, D)
create = bind("CreateSimpleWindow", U, D, U, I, I, c.c_uint, c.c_uint, c.c_uint, U, U)
atom = bind("InternAtom", U, D, c.c_char_p, I)
owner = bind("GetSelectionOwner", U, D, U)
claim = bind("SetSelectionOwner", I, D, U, U, U)
convert = bind("ConvertSelection", I, D, U, U, U, U, U)
sync = bind("Sync", I, D, I)
pending = bind("Pending", I, D)
take = bind("NextEvent", I, D, c.POINTER(Event))
send = bind("SendEvent", I, D, U, I, L, c.POINTER(Event))
CLEAR, REQUEST = 29, 30


def window(d):
    return create(d, root(d), 0, 0, 1, 1, 0, 0, 0)


def events():
    sync(peer, 0)
    seen = []
    event = Event()
    while pending(peer):
        take(peer, event)
        if event.type in (CLEAR, REQUEST):
            seen.append(event.type)
    return seen


def watch():
    for selection in selections:
        claim(peer, selection, holder, 0)
        if owner(peer, selection) != holder:
            raise SystemExit("restricted-hello: could not own selection")


def control():
    """Force each monitored event through a different authenticated connection."""
    other = opened(None)
    if not other:
        raise SystemExit("restricted-hello: cannot open control connection")
    try:
        client = window(other)
        for selection in selections:
            convert(other, selection, atom(other, b"UTF8_STRING", 0),
                    atom(other, b"LGTK_TEST_ANSWER", 0), client, 0)
            sync(other, 0)
            if events() != [REQUEST]:
                raise SystemExit("restricted-hello: conversion control missed")
            claim(other, selection, client, 0)
            sync(other, 0)
            if events() != [CLEAR] or owner(peer, selection) != client:
                raise SystemExit("restricted-hello: ownership control missed")
    finally:
        close(other)


def quiet():
    seen = events()
    if seen or any(owner(peer, selection) != holder for selection in selections):
        raise SystemExit(f"restricted-hello: unexpected selection activity {seen}")


def wm_delete(wid):
    # Xvfb has no window manager. Ask the program to close its own window.
    event = Event()
    msg = event.message
    msg.type, msg.display, msg.window, msg.format = 33, peer, int(wid), 32
    msg.atom = atom(peer, b"WM_PROTOCOLS", 1)
    msg.data[0] = atom(peer, b"WM_DELETE_WINDOW", 1)
    if not msg.atom or not msg.data[0] or not send(peer, int(wid), 0, 0, event):
        raise SystemExit("restricted-hello: could not send WM_DELETE_WINDOW")
    sync(peer, 0)


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], timeout=10, text=True).strip()


def frame(proc, wid, color, expected):
    # A mapped window may still be blank. Require two identical full images,
    # including the greeting's ink and the expected sun or moon.
    previous = None
    end = time.monotonic() + 10
    while time.monotonic() < end:
        quiet()
        if proc.poll() is not None:
            raise SystemExit("restricted-hello: early exit")
        rgb = subprocess.check_output(
            ["import", "-silent", "-window", wid, "-depth", "8", "rgb:-"], timeout=5)
        if rgb == previous and (expected is None or rgb == expected):
            pixels = list(zip(rgb[::3], rgb[1::3], rgb[2::3]))
            if pixels.count(color) >= 20 and pixels.count((27, 44, 78)) >= 100:
                return rgb
        previous = rgb
        time.sleep(0.06)
    raise SystemExit(f"restricted-hello: no matching frame for icon {color}")


def run(command, expected=(None, None)):
    xdo("mousemove", "900", "400")
    proc = subprocess.Popen(command)
    try:
        wid = xdo("search", "--sync", "--onlyvisible", "--name", "^Hello$")
        if not wid.isdecimal():
            raise SystemExit("restricted-hello: expected one window")
        dims = dict(line.split("=", 1) for line in
                    xdo("getwindowgeometry", "--shell", wid).splitlines())
        if (dims["WIDTH"], dims["HEIGHT"]) != ("300", "196"):
            raise SystemExit("restricted-hello: wrong geometry")
        xdo("windowfocus", "--sync", wid)
        day = frame(proc, wid, (191, 86, 9), expected[0])
        xdo("mousemove", "--window", wid, "150", "129", "click", "1", "mousemove", "900", "400")
        night = frame(proc, wid, (98, 72, 178), expected[1])
        if day == night:
            raise SystemExit("restricted-hello: no change after button press")
        wm_delete(wid)
        if proc.wait(timeout=8) != 0:
            raise SystemExit("restricted-hello: close failed")
        quiet()
        return day, night
    finally:
        if proc.poll() is None:
            proc.kill()
        proc.wait()


peer = opened(None)
if not peer:
    raise SystemExit("restricted-hello: cannot open private display")
try:
    holder = window(peer)
    selections = [atom(peer, name, 0) for name in (b"CLIPBOARD", b"PRIMARY")]
    watch()
    control()
    watch()
    reference = run([".lake/build/bin/demo-hello"])
    # Another way to start the same greeting, as scripts/test-sealed-hello.sh gives it.
    run(sys.argv[1:] or [".lake/build/bin/restricted-hello"], reference)
    control()
    print("restricted-hello: two exact 300x196 frames, clean close, no CLIPBOARD or PRIMARY "
          "conversion or claim, positive controls OK")
finally:
    close(peer)

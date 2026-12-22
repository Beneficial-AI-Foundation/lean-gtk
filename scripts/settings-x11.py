"""Test-only XSETTINGS manager for a script-owned Xvfb (Plan §4.10)."""

import ctypes as c
import os
import struct

if not (os.environ.get("DISPLAY") and os.environ.get("XAUTHORITY") and
        os.environ.get("LGTK_XVFB") == os.environ["DISPLAY"] + ":" + os.environ["XAUTHORITY"]):
    raise SystemExit("expected scripts/with-xvfb.sh")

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

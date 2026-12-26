#!/usr/bin/env bash
# Native multi-window contract on a fresh, authenticated Xvfb (Plan.md §4.10).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in python3 xdotool import; do
  if ! command -v "$tool" >/dev/null; then
    echo "x11-windows: missing $tool (install python3, xdotool and imagemagick)" >&2
    exit 127
  fi
done
lake build demo-counter
exec scripts/with-xvfb.sh python3 -I - <<'PY'
import ctypes as c
import signal
import subprocess
import time


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], text=True, timeout=5).strip()


def window(title):
    wid = xdo("search", "--sync", "--onlyvisible", "--name", f"^{title}$")
    if not wid.isdecimal():
        raise SystemExit(f"expected one mapped {title}, got {wid!r}")
    return wid


def wait(description, check):
    deadline = time.monotonic() + 6
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            raise SystemExit(f"{description}: early exit {proc.returncode}")
        if check():
            return
        time.sleep(0.05)
    raise SystemExit(f"timed out waiting for {description}")


def pixels(wid, width, height, rgb):
    expected = bytes((*rgb, 255)) * (width * height)

    def matches():
        geom = dict(line.split("=", 1) for line in
                    xdo("getwindowgeometry", "--shell", wid).splitlines())
        if (int(geom["WIDTH"]), int(geom["HEIGHT"])) != (width, height):
            return False
        return subprocess.check_output(
            ["import", "-silent", "-window", wid, "-depth", "8", "rgba:-"],
            timeout=5) == expected

    wait(f"{wid} {width}x{height} exact RGBA {rgb}", matches)


def protected(wid, width, height, rgb):
    body = bytes((*rgb, 255))
    def matches():
        raw = subprocess.check_output(
            ["import", "-silent", "-window", wid, "-depth", "8", "rgba:-"],
            timeout=5)
        band = raw[:32 * width * 4]
        colors = {band[i:i+4] for i in range(0, len(band), 4)}
        return (body not in colors and len(colors) > 1 and
                raw[len(band):] == body * (width * (height - 32)))
    wait("identity strip over unchanged content", matches)


def title(wid, name):
    wait(name, lambda: xdo("getwindowname", wid) == name)


def click(wid):
    xdo("mousemove", "--window", wid, "20", "20", "click", "1")


def key(wid, name):
    xdo("windowfocus", "--sync", wid, "key", name)


def gone(wid):
    def destroyed():
        r = subprocess.run(["xdotool", "getwindowname", wid], capture_output=True, timeout=5)
        return r.returncode != 0
    wait(f"destruction of {wid}", destroyed)


def wm_delete(wid):
    # Xvfb has no WM. Ask for close using the advertised ICCCM protocol.
    # xdotool windowclose would instead destroy the client's resource.
    class Message(c.Structure):
        _fields_ = [("type", c.c_int), ("serial", c.c_ulong), ("synthetic", c.c_int),
                    ("display", c.c_void_p), ("window", c.c_ulong), ("atom", c.c_ulong),
                    ("format", c.c_int), ("data", c.c_long * 5)]

    class Event(c.Union):
        _fields_ = [("message", Message), ("pad", c.c_long * 24)]

    lib = c.CDLL("libX11.so.6")
    lib.XOpenDisplay.argtypes = [c.c_char_p]
    lib.XOpenDisplay.restype = c.c_void_p
    lib.XInternAtom.argtypes = [c.c_void_p, c.c_char_p, c.c_int]
    lib.XInternAtom.restype = c.c_ulong
    lib.XSendEvent.argtypes = [c.c_void_p, c.c_ulong, c.c_int, c.c_long, c.POINTER(Event)]
    lib.XCloseDisplay.argtypes = [c.c_void_p]
    d = lib.XOpenDisplay(None)
    if not d:
        raise SystemExit("cannot connect test peer to private Xvfb")
    try:
        msg = Event()
        msg.message.type = 33
        msg.message.display = d
        msg.message.window = int(wid)
        msg.message.format = 32
        msg.message.atom = lib.XInternAtom(d, b"WM_PROTOCOLS", 1)
        msg.message.data[0] = lib.XInternAtom(d, b"WM_DELETE_WINDOW", 1)
        if not msg.message.atom or not msg.message.data[0]:
            raise SystemExit("missing WM atoms")
        if not lib.XSendEvent(d, int(wid), 0, 0, c.byref(msg)):
            raise SystemExit("could not send WM_DELETE_WINDOW")
    finally:
        lib.XCloseDisplay(d)


def words(wid, name, kind=6):
    """The property `name` of a window: 32-bit words, or bytes for a string."""
    lib = c.CDLL("libX11.so.6")
    lib.XOpenDisplay.argtypes = [c.c_char_p]
    lib.XOpenDisplay.restype = c.c_void_p
    lib.XInternAtom.argtypes = [c.c_void_p, c.c_char_p, c.c_int]
    lib.XInternAtom.restype = c.c_ulong
    lib.XCloseDisplay.argtypes = [c.c_void_p]
    lib.XGetWindowProperty.argtypes = [
        c.c_void_p, c.c_ulong, c.c_ulong, c.c_long, c.c_long, c.c_int, c.c_ulong,
        c.POINTER(c.c_ulong), c.POINTER(c.c_int), c.POINTER(c.c_ulong), c.POINTER(c.c_ulong),
        c.POINTER(c.c_void_p)]
    lib.XFree.argtypes = [c.c_void_p]
    d = lib.XOpenDisplay(None)
    if not d:
        raise SystemExit("cannot connect test peer to private Xvfb")
    try:
        found, count, left = c.c_ulong(), c.c_ulong(), c.c_ulong()
        width, data = c.c_int(), c.c_void_p()
        lib.XGetWindowProperty(d, int(wid), lib.XInternAtom(d, name, 1), 0, 1 << 20, 0, kind,
                               c.byref(found), c.byref(width), c.byref(count), c.byref(left),
                               c.byref(data))
        if not data or found.value != kind or left.value:
            raise SystemExit(f"window {wid}: no {name.decode()}")
        cell = c.c_ulong if width.value == 32 else c.c_ubyte  # Xlib widens 32-bit words.
        result = [n & 0xffffffff for n in c.cast(data, c.POINTER(cell))[:count.value]]
        lib.XFree(data)
        return result
    finally:
        lib.XCloseDisplay(d)


def identity(wid):
    # apps/DemoCounter.lean: one half transparent picture and one that needs several requests.
    icon = words(wid, b"_NET_WM_ICON")
    small = [2, 1, 0xff16539a, 0x80ff0000]
    if icon[:4] != small or icon[4:6] != [300, 300]:
        raise SystemExit(f"window {wid}: wrong icon {icon[:6]}")
    if icon[6:] != [0xff000000 | (x % 256) << 16 | (y % 256) << 8 for y in range(300) for x in range(300)]:
        raise SystemExit(f"window {wid}: wrong large icon")
    if bytes(words(wid, b"WM_CLASS", 31)) != b"lean-gtk\0Two windows\0":
        raise SystemExit(f"window {wid}: wrong class")


def hold():
    # Xvfb resets with its last client, which would put the pointer back in the middle.
    lib = c.CDLL("libX11.so.6")
    lib.XOpenDisplay.argtypes = [c.c_char_p]
    lib.XOpenDisplay.restype = c.c_void_p
    d = lib.XOpenDisplay(None)
    if not d:
        raise SystemExit("cannot hold the private Xvfb")
    return d


def rest(x, y):
    global resting
    resting = f"x:{x} y:{y} "
    xdo("mousemove", "--sync", str(x), str(y))
    still()


def still():
    if not (xdo("getmouselocation") + " ").startswith(resting):
        raise SystemExit("the resting pointer moved")


def area(wid, box):
    return subprocess.check_output(
        ["import", "-silent", "-window", wid, "-crop", box, "-depth", "8", "rgba:-"], timeout=5)


def settled(wid, box):
    last, since = None, time.monotonic()
    limit = since + 6
    while time.monotonic() < limit:
        now = area(wid, box)
        if now != last:
            last, since = now, time.monotonic()
        elif len(set(now[i:i+4] for i in range(0, len(now), 4))) > 8 and time.monotonic() - since > 0.4:
            return now
        time.sleep(0.02)
    raise SystemExit(f"{wid} never settled at {box}")


def stop_client():
    if proc.poll() is None:
        proc.terminate()
        try:
            proc.wait(timeout=2)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()


# The pointer rests where the windows open and never moves (task 19.8).
held = hold()
plus, count = "34x28+196+108", "56x36+130+104"
rest(213, 122)
proc = subprocess.Popen([".lake/build/bin/demo-counter"])
try:
    only = window("Counter")
    settled(only, plus)
    zero = settled(only, count)
    xdo("click", "1")
    wait("a click under the resting pointer", lambda: area(only, count) != zero)
    one = settled(only, count)
    xdo("windowfocus", "--sync", only)
    settled(only, plus)
    xdo("click", "1")
    wait("a click after a focus change", lambda: area(only, count) not in (zero, one))
    still()
    # The focus change ended the stream. Real motion inside the window has to resume it,
    # although the server reports no new EnterNotify. The clicked button has a focus ring.
    lit = settled(only, plus)
    xdo("mousemove", "300", "12")
    wait("the button to lose its hover", lambda: area(only, plus) != lit)
    xdo("mousemove", "213", "122")
    wait("the button to regain its hover", lambda: area(only, plus) == lit)
    print("x11-windows: one window under a resting pointer", flush=True)
finally:
    stop_client()

rest(30, 30)
proc = subprocess.Popen([".lake/build/bin/demo-counter", "--windows-test"])
try:
    left, right = window("Left-0-0-on"), window("Right-0-0-on")
    pixels(right, 144, 96, (180, 64, 50))
    xdo("click", "1")
    title(left, "Left-0-1-on")
    xdo("windowmove", "--sync", right, "400", "20")
    xdo("click", "1")
    title(left, "Left-1-1-on")
    xdo("windowmove", "--sync", right, "0", "0")
    xdo("click", "1")
    title(left, "Left-1-2-on")
    key(left, "F2")
    gone(right)
    xdo("click", "1")
    title(left, "Left-2-2-off")
    key(left, "F2")
    again = window("Right-2-2-on")
    pixels(again, 144, 96, (180, 64, 50))
    identity(left)
    identity(again)
    print("x11-windows: icon and class of both windows, also after reopening", flush=True)
    xdo("click", "1")
    title(left, "Left-2-3-on")
    still()
    print("x11-windows: two windows opened, moved, closed and reopened under a resting pointer",
          flush=True)
finally:
    stop_client()

blue, green = (22, 83, 154), (15, 116, 101)
red, purple = (180, 64, 50), (112, 62, 151)
proc = subprocess.Popen([".lake/build/bin/demo-counter", "--windows-test"])
try:
    left = window("Left-0-0-on")
    right = window("Right-0-0-on")
    xdo("windowmove", "--sync", right, "400", "20")
    pixels(left, 320, 198, blue)
    pixels(right, 144, 96, red)
    click(left)
    title(left, "Left-1-0-on")
    title(right, "Right-1-0-on")
    pixels(left, 320, 198, green)
    pixels(right, 144, 96, red)
    click(right)
    title(left, "Left-1-1-on")
    title(right, "Right-1-1-on")
    xdo("windowsize", "--sync", right, "180", "110")
    pixels(right, 180, 110, purple)
    pixels(left, 320, 198, green)
    print("x11-windows: independent RGBAs, shared titles, task reply and resize", flush=True)

    # Xvfb leaves geometry unchanged. The host protects the requested
    # full-screen strip immediately, including while awaiting a WM.
    key(left, "F3")
    protected(right, 180, 110, purple)
    click(right)
    key(left, "F3")
    pixels(right, 180, 110, purple)
    title(right, "Right-1-1-on")
    print("x11-windows: full-screen identity strip and click isolation", flush=True)

    wm_delete(right)
    gone(right)
    click(left)
    title(left, "Left-2-1-on")
    pixels(left, 320, 198, blue)
    key(left, "F2")
    title(left, "Left-2-1-off")
    key(left, "F2")
    fresh = window("Right-2-1-on")
    xdo("windowmove", "--sync", fresh, "400", "20")
    pixels(fresh, 144, 96, purple)
    click(fresh)
    title(left, "Left-2-2-on")
    pixels(fresh, 144, 96, red)
    key(left, "Escape")
    gone(left)
    click(fresh)
    title(fresh, "Right-2-3-on")
    pixels(fresh, 144, 96, purple)
    wm_delete(fresh)
    if proc.wait(timeout=5) != 0:
        raise SystemExit(f"last close exited with {proc.returncode}")
    print("x11-windows: WM close, same-key reopen, primary close and clean last exit")
finally:
    stop_client()

# Subscriptions for one window (task 23.2). F4 starts the reports in the titles. Both clicks have
# the same place in their window, so only the owner tells them apart.
proc = subprocess.Popen([".lake/build/bin/demo-counter", "--windows-test"])
try:
    left, right = window("Left-0-0-on"), window("Right-0-0-on")
    xdo("windowmove", "--sync", right, "400", "20")
    pixels(right, 144, 96, red)
    key(left, "F4")
    click(right)
    title(left, "Left-0-1-on-Rclick")
    click(left)
    title(left, "Left-1-1-on-Rclick-Lclick")
    key(right, "a")
    title(left, "Left-1-1-on-Rclick-Lclick-Rkey")
    key(left, "a")
    title(left, "Left-1-1-on-Rclick-Lclick-Rkey-Lkey")
    wm_delete(right)
    title(right, "Right-1-1-on-Rclick-Lclick-Rkey-Lkey-Rclose")
    wm_delete(left)  # Nobody hears the close requests of the left window, so it closes.
    gone(left)
    title(right, "Right-1-1-on-Rclick-Lclick-Rkey-Lkey-Rclose")
    key(right, "F4")
    title(right, "Right-1-1-on")
    wm_delete(right)
    if proc.wait(timeout=5) != 0:
        raise SystemExit(f"close after the reports exited with {proc.returncode}")
    print("x11-windows: a click, a key and a close request reach only their window's subscription")
finally:
    stop_client()
PY

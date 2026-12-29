"""Own the clipboard on a private display and count what a restricted program asks for.

After every denied read the program copies. The copy uses the same one slot, so a request that the denied
read had caused would reach the owner before the loss of the clipboard. This needs no waiting time. Then
the program pastes, which has to be seen as exactly one request. Run by scripts/x11-clipboard.sh, with python3 -I inside scripts/with-xvfb.sh.
"""
import ctypes as c
import os
import signal
import subprocess
import time


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)
display = os.environ.get("DISPLAY")
if not display or os.environ.get("LGTK_XVFB") != f"{display}:{os.environ.get('XAUTHORITY')}":
    raise SystemExit("restricted-clipboard: requires scripts/with-xvfb.sh")

I, U, L, D = c.c_int, c.c_ulong, c.c_long, c.c_void_p
x = c.CDLL("libX11.so.6")


def bind(name, result, *args):
    fn = getattr(x, "X" + name)
    fn.restype, fn.argtypes = result, args
    return fn


class Request(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("sent", I), ("display", D), ("owner", U),
                ("requestor", U), ("selection", U), ("target", U), ("property", U), ("time", U)]


class Notify(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("sent", I), ("display", D), ("requestor", U),
                ("selection", U), ("target", U), ("property", U), ("time", U)]


class Key(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("sent", I), ("display", D), ("window", U), ("root", U),
                ("subwindow", U), ("time", U), ("x", I), ("y", I), ("x_root", I), ("y_root", I),
                ("state", c.c_uint), ("keycode", c.c_uint), ("same_screen", I)]


class Event(c.Union):
    _fields_ = [("type", I), ("request", Request), ("notify", Notify), ("key", Key), ("pad", L * 24)]


opened = bind("OpenDisplay", D, c.c_char_p)
root = bind("DefaultRootWindow", U, D)
create = bind("CreateSimpleWindow", U, D, U, I, I, c.c_uint, c.c_uint, c.c_uint, U, U)
atom = bind("InternAtom", U, D, c.c_char_p, I)
owner = bind("GetSelectionOwner", U, D, U)
claim = bind("SetSelectionOwner", I, D, U, U, U)
change = bind("ChangeProperty", I, D, U, U, U, I, I, c.c_char_p, I)
sync = bind("Sync", I, D, I)
pending = bind("Pending", I, D)
take = bind("NextEvent", I, D, c.POINTER(Event))
send = bind("SendEvent", I, D, U, I, L, c.POINTER(Event))
code = bind("KeysymToKeycode", c.c_ubyte, D, U)
PRESS, RELEASE, CLEAR, REQUEST, NOTIFY = 2, 3, 29, 30, 31
TEXT = "text"

peer = opened(None)
if not peer:
    raise SystemExit("restricted-clipboard: cannot open the private display")
holder = create(peer, root(peer), 0, 0, 1, 1, 0, 0, 0)
clipboard, primary, utf8 = (atom(peer, n, 0) for n in (b"CLIPBOARD", b"PRIMARY", b"UTF8_STRING"))
seen = []


def serve():
    """Answer every request, and note each one and each loss of a selection."""
    sync(peer, 0)
    event = Event()
    while pending(peer):
        take(peer, event)
        if event.type == CLEAR:
            seen.append("clear")
        elif event.type == REQUEST:
            r = event.request
            seen.append("read" if (r.selection, r.target) == (clipboard, utf8) else "other")
            change(peer, r.requestor, r.property, r.target, 8, 0, TEXT.encode(), len(TEXT))
            answer = Event()
            n = answer.notify
            n.type, n.display, n.requestor, n.selection = NOTIFY, peer, r.requestor, r.selection
            n.target, n.property, n.time = r.target, r.property, r.time
            send(peer, r.requestor, 0, 0, answer)
            sync(peer, 0)


def watch():
    for selection in (clipboard, primary):
        claim(peer, selection, holder, 0)
        if owner(peer, selection) != holder:
            raise SystemExit("restricted-clipboard: could not own a selection")
    saw("a new owner", [])


def xdo(*args):
    return subprocess.check_output(["xdotool", *args], text=True, timeout=10).strip()


def until(what, done):
    end = time.monotonic() + 10
    while not done():
        if proc.poll() is not None:
            raise SystemExit("restricted-clipboard: the program ended early")
        if time.monotonic() > end:
            raise SystemExit(f"restricted-clipboard: {what}: title {title()!r}, seen {seen}")
        serve()
        time.sleep(0.01)


def title():
    return xdo("getwindowname", wid)


def saw(what, expected):
    serve()
    if seen != expected:
        raise SystemExit(f"restricted-clipboard: {what}: the owner saw {seen}, expected {expected}")
    seen.clear()


def key(*names):
    xdo("key", *names)


def forged(window):
    """Control+V as an event that another program sends."""
    for kind in (PRESS, RELEASE):
        event = Event()
        k = event.key
        k.type, k.display, k.window, k.root = kind, peer, window, root(peer)
        k.state, k.keycode, k.same_screen = 4, code(peer, 0x76), 1
        if not send(peer, window, 0, 0, event):
            raise SystemExit("restricted-clipboard: could not send a key")
    sync(peer, 0)


def start(*args):
    global proc, wid
    proc = subprocess.Popen([".lake/build/bin/tests-restricted-clipboard", *args])
    wid = xdo("search", "--sync", "--onlyvisible", "--name", "^Reads-")
    if not wid.isdecimal():
        raise SystemExit("restricted-clipboard: expected one window")
    xdo("windowfocus", "--sync", wid)


def finish():
    key("Escape")
    if proc.wait(timeout=8) != 0:
        raise SystemExit("restricted-clipboard: the program failed")
    serve()
    if seen:
        raise SystemExit(f"restricted-clipboard: the owner saw {seen} at the end")


def paste():
    """The control: a paste key in the field gets the text, with one request."""
    before = title()
    key("ctrl+v")
    until("a permitted paste", lambda: title() == before[:-1] + TEXT + "-")
    saw("a permitted paste", ["read"])


def denied(what):
    """Nothing since the last check was a request."""
    before = title()
    key("F4")
    until(f"a copy after {what}", lambda: "clear" in seen)
    saw(what, ["clear"])
    if title() != before:
        raise SystemExit(f"restricted-clipboard: {what}: the program got {title()!r}")
    watch()


proc = None
try:
    watch()
    # The forged key is one that a program can see: this one gets it, marked as sent.
    forged(holder)
    event, kinds = Event(), []
    while pending(peer):
        take(peer, event)
        kinds.append((event.type, event.key.sent, event.key.state))
    if kinds != [(PRESS, 1, 4), (RELEASE, 1, 4)]:
        raise SystemExit(f"restricted-clipboard: forged keys arrived as {kinds}")

    start()
    denied("the command at the start")
    key("F3")
    denied("the command after a key")
    key("ctrl+v")
    denied("the paste key without a field")
    key("Tab")
    paste()
    forged(int(wid))
    denied("a forged paste key in the field")
    paste()
    # The grant of the last paste is used up.
    key("F3")
    denied("the command after a paste")
    paste()
    finish()

    start("--no-field-paste")
    key("Tab")
    key("ctrl+v")
    denied("a paste without its class")
    finish()

    # The same program and classes, and the launch that lets a command read. The owner sees the commands.
    start("--class-only")
    until("the command at the start", lambda: title() == f"Reads--{TEXT}")
    key("F3")
    until("the command after a key", lambda: title() == f"Reads--{TEXT * 2}")
    saw("two commands in the class-only launch", ["read", "read"])
    finish()
    print("restricted-clipboard: 6 denied reads (start, key, no field, forged key, after a paste, no class) "
          "made no request; 3 pastes, 6 copies and 2 class-only commands as controls OK")
finally:
    if proc is not None:
        if proc.poll() is None:
            proc.kill()
        proc.wait()

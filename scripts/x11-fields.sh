#!/usr/bin/env bash
# Copy, cut and paste between the text fields of two programs with the real X11 driver on a private
# display (Plan.md §4.6 H-10, §4.10 B-7; docs/requests-plan-2.md §4.3, issue #49). Linux only.
# Tests/Driver/FieldsLive.lean is the program; its titles are the texts of the fields.
# Then other owners of the clipboard misbehave: every end of a read must leave the field usable.
# Keys are pressed by keycode through XTest. Never uses the caller's $DISPLAY.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "x11-fields: needs Linux, skipping"
  exit 0
fi
for tool in python3 xdotool; do
  if ! command -v "$tool" >/dev/null; then
    echo "x11-fields: missing $tool (install python3 and xdotool)" >&2
    exit 127
  fi
done

# As in scripts/x11-keys.sh: the archive holds every toolkit module and C object.
lake build LeanGtk:static +Tests.Driver.FieldsLive:o
dir="$(mktemp -d /tmp/lgtk-fields.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
lake env leanc .lake/build/ir/Tests/Driver/FieldsLive.c.o.export -o "$dir/live" \
  .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
scripts/with-xvfb.sh python3 -I - "$dir/live" <<'PY'
import ctypes as c
import signal
import subprocess
import sys
import time

I, U, L, D, P = c.c_int, c.c_ulong, c.c_long, c.c_void_p, c.POINTER
xlib, xtest = c.CDLL("libX11.so.6"), c.CDLL("libXtst.so.6")


def bind(lib, name, result, *args):
    f = getattr(lib, name)
    f.argtypes, f.restype = args, result
    return f


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)


class Request(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("sent", I), ("display", D), ("owner", U),
                ("requestor", U), ("selection", U), ("target", U), ("property", U), ("time", U)]


class Notify(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("sent", I), ("display", D), ("requestor", U),
                ("selection", U), ("target", U), ("property", U), ("time", U)]


class Property(c.Structure):
    _fields_ = [("type", I), ("serial", U), ("sent", I), ("display", D), ("window", U),
                ("atom", U), ("time", U), ("state", I)]


class Event(c.Union):
    _fields_ = [("type", I), ("request", Request), ("notify", Notify), ("property", Property),
                ("pad", L * 24)]


fake = bind(xtest, "XTestFakeKeyEvent", I, D, c.c_uint, I, U)
sync = bind(xlib, "XSync", I, D, I)
opened = bind(xlib, "XOpenDisplay", D, c.c_char_p)
closed = bind(xlib, "XCloseDisplay", I, D)
rooted = bind(xlib, "XDefaultRootWindow", U, D)
create = bind(xlib, "XCreateSimpleWindow", U, D, U, I, I, c.c_uint, c.c_uint, c.c_uint, U, U)
atom = bind(xlib, "XInternAtom", U, D, c.c_char_p, I)
own = bind(xlib, "XSetSelectionOwner", I, D, U, U, U)
owner_of = bind(xlib, "XGetSelectionOwner", U, D, U)
pending = bind(xlib, "XPending", I, D)
following = bind(xlib, "XNextEvent", I, D, P(Event))
select = bind(xlib, "XSelectInput", I, D, U, L)
change = bind(xlib, "XChangeProperty", I, D, U, U, U, I, I, c.c_char_p, I)
send = bind(xlib, "XSendEvent", I, D, U, I, L, P(Event))
keycode = bind(xlib, "XKeysymToKeycode", c.c_ubyte, D, U)
# A window of the program can be gone before our request for it arrives. That is no failure here.
handler = c.CFUNCTYPE(I, D, D)(lambda display, error: 0)
bind(xlib, "XSetErrorHandler", D, type(handler))(handler)

peer = opened(None)
if not peer:
    raise SystemExit("x11-fields: cannot open the private display")
CLIPBOARD = atom(peer, b"CLIPBOARD", 0)
CODES = {name: keycode(peer, sym) for name, sym in {
    "Escape": 0xFF1B, "Control": 0xFFE3, "Shift": 0xFFE1, "Left": 0xFF51, "Home": 0xFF50,
    "End": 0xFF57, " ": 0x20, **{x: ord(x) for x in "abcdefghijklmnopqrstuvwxyz"}}.items()}
if not all(CODES.values()):
    raise SystemExit("x11-fields: the keyboard of the server lacks a key")


def press(*names):
    codes = [CODES[n] for n in names]
    for code in codes:
        fake(peer, code, 1, 0)
    for code in reversed(codes):
        fake(peer, code, 0, 0)
    sync(peer, 0)


def write(text):
    for x in text:
        press(x)


def xdo(*args):
    return subprocess.run(["xdotool", *args], check=True, capture_output=True, text=True,
                          timeout=10).stdout.rstrip("\n")


class Program:
    ROWS = {"line": 20, "secret": 60, "area": 100}

    def __init__(self, name, refusals):
        """The program fails at its end unless the driver counted this many refused requests."""
        self.name = name
        self.proc = subprocess.Popen([sys.argv[1], name, str(refusals)])
        programs.append(self)
        self.text = {"line": "", "secret": "", "area": "", "other": ""}
        self.windows = [xdo("search", "--sync", "--onlyvisible", "--name", f"^{name} {n} ")
                        for n in (1, 2)]
        if not all(w.isdecimal() for w in self.windows):
            raise SystemExit(f"x11-fields: expected two windows, got {self.windows!r}")

    def focus(self, field):
        """The keyboard goes to this field, with the caret at the end."""
        window = self.windows[field == "other"]
        # The windows lie over each other. The click must reach this one. A short field is a small
        # box in the middle of its row.
        xdo("windowraise", window, "windowfocus", "--sync", window, "mousemove",
            "--window", window, "150" if field == "other" else "200", str(self.ROWS.get(field, 20)),
            "click", "1")
        press("End")

    def title(self, field):
        if field == "other":
            return f"{self.name} 2 line={self.text['other']}"
        t = self.text
        return f"{self.name} 1 line={t['line']} secret={t['secret']} area={t['area']}"

    def check(self, what, field, text, limit=8):
        """Wait until the program was told this text, and the other fields are as before."""
        self.text[field] = text
        window, want = self.windows[field == "other"], self.title(field)
        deadline = time.monotonic() + limit
        while (title := xdo("getwindowname", window)) != want:
            if self.proc.poll() is not None:
                raise SystemExit(f"FAIL {what}: {self.name} ended with {self.proc.returncode}")
            if time.monotonic() >= deadline:
                raise SystemExit(f"FAIL {what}: expected {want!r}, the title is {title!r}")
            time.sleep(0.02)
        print(f"  ok {what}", flush=True)

    def owns(self, what):
        """Wait until the last copy has the clipboard. Before that, others still get the old text."""
        deadline = time.monotonic() + 8
        while str(owner_of(peer, CLIPBOARD)) not in self.windows:
            if time.monotonic() >= deadline:
                raise SystemExit(f"FAIL {what}: {self.name} did not take the clipboard")
            time.sleep(0.005)

    def close(self):
        press("Escape")
        if self.proc.wait(timeout=10) != 0:
            raise SystemExit(f"x11-fields: {self.name} failed on shutdown")


class Owner:
    """Another program that has the clipboard."""

    def __init__(self):
        self.d = opened(None)
        self.w = create(self.d, rooted(self.d), 0, 0, 1, 1, 0, 0, 0)
        self.utf8, self.incr = atom(self.d, b"UTF8_STRING", 0), atom(self.d, b"INCR", 0)
        own(self.d, CLIPBOARD, self.w, 0)
        sync(self.d, 0)
        if owner_of(self.d, CLIPBOARD) != self.w:
            raise SystemExit("x11-fields: cannot own the clipboard")

    def next(self, what, accept):
        event, deadline = Event(), time.monotonic() + 8
        while True:
            while not pending(self.d):
                if time.monotonic() >= deadline:
                    raise SystemExit(f"FAIL {what}: the program did not ask")
                time.sleep(0.002)
            following(self.d, c.byref(event))
            if accept(event):
                return event

    def asked(self, what):
        event = self.next(what, lambda e: e.type == 30)
        r = Request.from_buffer_copy(event.request)
        if r.target != self.utf8:
            raise SystemExit(f"FAIL {what}: another target")
        return r

    def put(self, r, kind, bits, data):
        change(self.d, r.requestor, r.property, kind, bits, 0, data, len(data) * 8 // bits)

    def answer(self, r, success=True):
        event = Event()
        event.notify = Notify(31, 0, 1, self.d, r.requestor, r.selection, r.target,
                              r.property if success else 0, r.time)
        send(self.d, r.requestor, 0, 0, c.byref(event))
        sync(self.d, 0)

    def give(self, r, data):
        self.put(r, self.utf8, 8, data)
        self.answer(r)

    def announce(self, r, size):
        select(self.d, r.requestor, 1 << 22)
        # Xlib takes 32-bit data as an array of long.
        change(self.d, r.requestor, r.property, self.incr, 32, 0, bytes(U(size)), 1)
        self.answer(r)

    def part(self, what, r, data):
        self.next(what, lambda e: e.type == 28 and e.property.window == r.requestor and
                  e.property.atom == r.property and e.property.state == 1)
        self.put(r, self.utf8, 8, data)
        sync(self.d, 0)

    def close(self):
        closed(self.d)


def paste():
    press("Control", "v")


programs = []
try:
    a, b = Program("A", 7), Program("B", 0)

    # Nobody has the clipboard yet. The refusal must free the slot.
    a.focus("line")
    paste()
    write("one two")
    a.check("no clipboard at all, then typed", "line", "one two")
    press("Control", "Shift", "Left")
    press("Control", "c")
    # The same program reads its own clipboard. The copy goes first.
    press("End")
    paste()
    a.check("copy and paste in one field", "line", "one twotwo")
    a.owns("copy")
    b.focus("line")
    paste()
    b.check("a word copied in A, pasted in B", "line", "two")
    a.focus("other")
    paste()
    a.check("pasted in the second window of A", "other", "two")

    b.focus("area")
    write("red blue")
    b.check("typed into the editor of B", "area", "red blue")
    press("Control", "Shift", "Left")
    press("Control", "x")
    b.check("cut in the editor of B", "area", "red ")
    b.owns("cut")
    a.focus("line")
    paste()
    a.check("pasted in A", "line", "one twotwoblue")
    press("Control", "z")
    a.check("one undo in A", "line", "one twotwo")
    b.focus("area")
    press("Control", "z")
    b.check("one undo of the cut in B", "area", "red blue")

    # Copy and cut in a password field write nothing, so "blue" is still there.
    a.focus("secret")
    write("key")
    a.check("typed a password", "secret", "key")
    owner = owner_of(peer, CLIPBOARD)
    for letter in "cx":
        press("Control", "a")
        press("Control", letter)
    press("End")
    paste()
    a.check("a password is not copied, and a paste works", "secret", "keyblue")
    if owner_of(peer, CLIPBOARD) != owner:
        raise SystemExit("FAIL a password field took the clipboard")

    # Line breaks. The editor keeps them, a field of one line does not.
    o = Owner()
    b.focus("area")
    paste()
    o.give(o.asked("lines"), "\nx\ny 東京".encode())
    b.check("lines pasted into the editor", "area", "red blue⏎x⏎y 東京")
    press("Control", "a")
    press("Control", "c")
    b.owns("copy of the whole text")
    a.focus("other")
    paste()
    a.check("the same lines in a field of one line", "other", "twored blue x y 東京")

    # In parts from another program, then from B to A. Not longer, because a field lays out its text
    # anew for every change. scripts/x11-clipboard.sh sends a text that needs parts from our side.
    o.close()
    o = Owner()
    text = "ab💡" * 500 + "end"
    data = text.encode()
    b.focus("line")
    press("Control", "a")
    paste()
    r = o.asked("INCR")
    o.announce(r, len(data))
    # The parts cut characters in two.
    for i in range(0, len(data), 499):
        o.part("INCR", r, data[i:i + 499])
    o.part("INCR", r, b"")
    b.check(f"{len(data)} bytes in parts", "line", f"#{len(text)}:{text[-4:]}", 20)
    press("Control", "a")
    press("Control", "c")
    b.owns("copy of the whole text")
    a.focus("line")
    press("Control", "a")
    paste()
    a.check("the same from B to A", "line", f"#{len(text)}:{text[-4:]}", 20)
    press("Control", "a")
    write("s")
    a.check("replaced by a letter", "line", "s")
    o.close()

    # Ends without a text. Each leaves the field as it is, and the next paste works.
    def refuse(o, r):
        o.answer(r, False)

    def invalid(o, r):
        o.give(r, b"bad \xff\xfe")

    def huge(o, r):
        o.announce(r, 16 * 1024 * 1024 + 1)

    def vanish(o, r):
        o.close()

    def broken(o, r):
        o.announce(r, 3000)
        o.part("short INCR", r, b"x" * 1000)
        o.part("short INCR", r, b"")

    for what, end in (("refused", refuse), ("invalid UTF-8", invalid), ("too large", huge),
                      ("short transfer", broken), ("vanished owner", vanish)):
        o = Owner()
        paste()
        start = time.monotonic()
        end(o, o.asked(what))
        if end is vanish:
            o = Owner()
        # The second paste waits in the program until the first one has ended.
        paste()
        o.give(o.asked(what), b"n")
        # Xlib cannot say that the owner is gone. The first read ends at its deadline.
        a.check(f"{what}, then a paste", "line", a.text["line"] + "n")
        if end is not vanish and time.monotonic() - start > 4:
            raise SystemExit(f"FAIL {what}: only the deadline ended the read")
        o.close()

    # The window that asked loses the keyboard before the answer. Then its field has no focus any
    # more and drops the text (field_paste_stale). The window with the keyboard must not get it.
    o = Owner()
    a.focus("other")
    press("Control", "a")
    paste()
    r = o.asked("focus")
    a.focus("line")
    write("k")
    a.check("typed while a paste of the other window waits", "line", a.text["line"] + "k")
    o.give(r, b"late")
    paste()
    o.give(o.asked("focus"), b"n")
    a.check("a late answer does not reach the window with the keyboard", "line", a.text["line"] + "n")
    a.check("nor the field that lost the focus", "other", a.text["other"])

    # A window that closes while it waits.
    a.focus("other")
    paste()
    o.asked("closing")
    start = time.monotonic()
    press("Escape")
    a.focus("line")
    paste()
    o.give(o.asked("closing"), b"z")
    a.check("the window that asked closed, then a paste in the other", "line", a.text["line"] + "z")
    if time.monotonic() - start > 4:
        raise SystemExit("FAIL closed window: only the deadline ended the read")
    o.close()

    b.focus("line")
    b.close()
    a.focus("line")
    a.close()
    print("x11-fields: copy, cut and paste between two programs, a password field, INCR,",
          "7 ends without a text OK")
finally:
    for p in programs:
        if p.proc.poll() is None:
            p.proc.kill()
        p.proc.wait()
PY

"""The world of Client.lean for scripts/test-authentication.sh (Plan §4.11 C-1, review/PLAN.md §5, row 5c).

usage: peer.py ROOT

This one process is the compositor and the owner of org.gnome.Shell, as GNOME Shell is both. It is also a MOCK of
polkit: nobody is authenticated here, and nothing says that the real polkit behaves like this. ROOT is a fresh
private directory with the program `client`. The two message buses are real and private. Its answers have the form that
polkit 126 gave to scripts/test-auth.sh (real.py), except where a case says that they are wrong.
"""

import ctypes as c
import importlib.util
import os
import re
import socket
import struct
import subprocess
import sys
import time

sys.dont_write_bytecode = True


def load(name, *parts):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), *parts)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


db = load("portal_peer", "..", "portal-peer.py")
wl = load("wayland_peer", "..", "wayland-fixtures", "peer.py")
set_serial = db.bind("message_set_reply_serial", c.c_int, c.c_void_p, c.c_uint32)
get_serial = db.bind("message_get_serial", c.c_uint32, c.c_void_p)

POLKIT = b"org.freedesktop.PolicyKit1"
SHELL = b"org.gnome.Shell"
AUTHORITY = b"/org/freedesktop/PolicyKit1/Authority"
FACE = b"org.freedesktop.PolicyKit1.Authority"
ACTION = "org.example.app.pay"
CONFIG = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bus.conf")


class Bus:
    """A private bus daemon."""

    def __init__(self, root, name):
        self.address = f"unix:path={root}/{name}"
        self.proc = subprocess.Popen(
            ["dbus-daemon", "--config-file=" + CONFIG, "--address=" + self.address, "--nofork", "--print-address=1"],
            stdout=subprocess.PIPE)
        assert self.proc.stdout.readline().startswith(self.address.encode())

    def connect(self):
        conn = db.connect(self.address.encode(), None)
        db.check(conn, "private connection")
        db.exit_on_disconnect(conn, False)
        db.check(db.register(conn, None), "private registration")
        return conn


def put(it, tag, value, inner=None):
    """`write` of the portal peer, and booleans."""
    if tag == "b":
        return db.check(db.append(it, ord("b"), c.byref(c.c_uint32(value))), "append")
    if tag in "sou":
        return db.write(it, tag, value)
    box = db.Iter()
    db.check(db.start_array(it, ord(tag), inner, box), "container")
    for kind, content, sub in value:
        put(box, kind, content, sub)
    db.check(db.end_array(it, box), "container end")


def verdict(authorized, challenge, *details):
    entries = [("e", [("s", key, None), ("s", "true", None)], None) for key in details]
    return ("r", [("b", authorized, None), ("b", challenge, None), ("a", entries, b"{ss}")], None)


class Polkit:
    """The mock. `call` waits for the next question and checks all of it."""

    def __init__(self, bus):
        self.bus, self.conn, self.stranger = bus, bus.connect(), bus.connect()
        self.claim()
        self.number, self.client = None, None

    def claim(self):
        db.check(db.claim(self.conn, POLKIT, 4, None) == 1, "name of polkit")

    def message(self, seconds=6):
        deadline = time.monotonic() + seconds
        while time.monotonic() < deadline:
            msg = db.pop(self.conn)
            if msg and db.kind(msg) == 1:
                return msg
            if msg:
                db.drop(msg)
            else:
                db.check(db.poll(self.conn, 20), "private bus closed")
        return None

    def quiet(self, seconds):
        msg = self.message(seconds)
        assert not msg, ("unexpected call", db.member(msg))

    def arguments(self, msg, member, signature):
        actual = db.path(msg), db.interface(msg), db.member(msg), db.signature(msg)
        assert actual == (AUTHORITY, FACE, member, signature), actual
        it, values = db.Iter(), []
        assert db.begin(msg, it)
        values.append(db.read(it))
        while db.next_arg(it):
            values.append(db.read(it))
        return values

    def call(self, interactive):
        msg = self.message()
        assert msg, "no question"
        self.client = db.sender(msg)
        subject, action, details, flags, cancel = self.arguments(msg, b"CheckAuthorization", b"(sa{sv})sa{ss}us")
        # The program itself, by the address that the bus gave it. No text of ours for the prompt.
        assert subject == ("system-bus-name", (("name", self.client.decode()),)), subject
        assert action == ACTION and details == () and flags == int(interactive), (action, details, flags)
        assert bool(cancel) == interactive, cancel
        if interactive:
            assert self.number is None or int(cancel) > self.number, "a number used again"
            self.number = int(cancel)
        return msg

    def reply(self, msg, *values, conn=None, shift=0):
        out = db.reply(msg)
        if shift:
            db.check(set_serial(out, get_serial(msg) + shift), "serial")
        it = db.Iter()
        db.writing(out, it)
        for value in values:
            put(it, *value)
        db.emit(conn or self.conn, out)

    def challenge(self):
        """The first question. Gives the second one."""
        first = self.call(False)
        self.reply(first, verdict(False, True))
        db.drop(first)
        return self.call(True)

    def cancelled(self):
        msg = self.message()
        assert msg, "no cancellation"
        assert self.arguments(msg, b"CancelCheckAuthorization", b"s") == [str(self.number)] and db.no_reply(msg)
        db.drop(msg)


def sleeps(pid):
    """How often the threads of the program have waited so far."""
    count = 0
    for thread in os.listdir(f"/proc/{pid}/task"):
        with open(f"/proc/{pid}/task/{thread}/status") as status:
            count += int(re.search(r"^voluntary_ctxt_switches:\s+(\d+)", status.read(), re.M).group(1))
    return count


def end(c_, conn):
    """Close the window, and wait until the program has closed the connection."""
    c_.event("xdg_toplevel", 1)
    while c_.request()[:2] != ("xdg_wm_base", 0):
        pass
    assert conn.recv(1) == b""


class Window(wl.Clipboard):
    """The compositor, with a pointer too."""

    def start(self, keymap):
        super().start(keymap)
        self.event("wl_seat", 0, wl.words(3))
        while self.request()[:2] != ("wl_seat", 0):
            pass

    def id(self, name):
        # The client asks for the pointer last, so its number is the one that `start` saw in the request.
        return self.pointer if name == "wl_pointer" else super().id(name)

    def request(self):
        found = super().request()
        if found[:2] == ("wl_seat", 0):
            self.pointer = struct.unpack("<I", found[2])[0]
            self.serial += 2
            self.event("wl_pointer", 0, wl.words(self.serial, self.id("wl_surface"), 16 * 256, 16 * 256))
            self.event("wl_pointer", 5)
        return found

    def click(self):
        for down in (1, 0):
            self.serial += 2
            self.event("wl_pointer", 3, wl.words(self.serial, 9, 0x110, down))
            self.event("wl_pointer", 5)

    def focus(self, on):
        self.serial += 2
        surface = self.id("wl_surface")
        self.event("wl_keyboard", 1 if on else 2, wl.words(self.serial, surface, *([0] if on else [])))

    def free(self):
        """The program gets no keys after a question. This press ends that, and the program hears of the press and of the release."""
        self.click()
        assert [self.line(), self.line()] == ["key", "key"]


def settled(p):
    """The program is on the system bus and knows who polkit is."""
    deadline = time.monotonic() + 6
    while time.monotonic() < deadline:
        if names(p) > p.alone:
            break
        time.sleep(0.02)
    time.sleep(0.3)


def names(p):
    # Private daemon, two connections of ours: every further one is the program.
    with open("/proc/net/unix") as sockets:
        path = p.bus.address.split("=", 1)[1]
        return sum(line.rstrip().endswith(" " + path) for line in sockets)


# What the host of the program learns, in the order of the requests. The program itself prints `unavailable` for each.
WHY = {"service": ["already authorized", "no agent", "malformed", "error org.freedesktop.PolicyKit1.Error.Failed",
                   "interrupted", "service: no polkit"],
       "another shell": ["service: other compositor"], "no shell": ["service: other compositor"],
       "no session bus": ["service: no session bus"], "no system bus": ["service: no system bus"], "no grant": [],
       "lost": ["disconnected", "service: system bus lost"]}


def closing(kind):
    return "end, refused 0, code 0; " + "; ".join(WHY[kind])


def service(conn, proc, p):
    """All outcomes, and every fault beside a success."""
    c_ = Window(conn, proc)
    c_.start(wl.NUMBERS)
    settled(p)

    def case(what, act, outcome, cancelled=False):
        c_.key(47)
        act()
        line = c_.line()
        assert line == outcome, (what, line)
        if cancelled:
            p.cancelled()
        p.quiet(0.05)
        c_.key(48)  # After every outcome. `free` is the control.
        c_.silent(0.05)
        c_.free()
        c_.key(48)
        assert c_.line() == "key", what

    def answer(*values, **how):
        def act():
            msg = p.challenge()
            p.reply(msg, *values, **how)
            db.drop(msg)
        return act

    def first(*values):
        def act():
            msg = p.call(False)
            p.reply(msg, *values)
            db.drop(msg)
        return act

    case("success", answer(verdict(True, False)), "success")
    case("already authorized", first(verdict(True, False)), "unavailable")
    case("refused at once", first(verdict(False, False)), "refused")
    case("refused", answer(verdict(False, False)), "refused")
    case("dismissed", answer(verdict(False, False, "polkit.dismissed")), "cancelled")
    case("no agent", answer(verdict(False, True)), "unavailable")
    case("another form", answer(("b", True, None)), "unavailable", cancelled=True)

    # Each of these comes before the true answer. If it counted, the outcome would be `success`.
    def beside(**how):
        def act():
            msg = p.challenge()
            p.reply(msg, verdict(True, False), **how)
            c_.silent(0.2)
            db.check(db.poll(p.stranger, 0), "private bus closed")
            # The control: the bus has delivered it. Otherwise it would complain to the sender.
            while late := db.pop(p.stranger):
                assert db.kind(late) != 3, "the bus kept the reply back"
                db.drop(late)
            p.reply(msg, verdict(False, False))
            db.drop(msg)
        return act

    case("wrong sender", beside(conn=p.stranger), "refused")
    case("wrong serial", beside(shift=100), "refused")

    def error():
        msg = p.call(False)
        db.emit(p.conn, db.fail(msg, b"org.freedesktop.PolicyKit1.Error.Failed", b"a text for nobody"))
        db.drop(msg)
    case("error", error, "unavailable")

    def leaves():
        msg = p.challenge()
        db.check(db.release_name(p.conn, POLKIT, None) == 1, "release")
        db.check(db.poll(p.conn, 0), "bus")
        db.drop(msg)
    case("polkit ends", leaves, "unavailable", cancelled=True)
    case("no polkit", lambda: None, "unavailable")
    p.claim()
    time.sleep(0.3)
    case("polkit is back", answer(verdict(True, False)), "success")

    # The user takes time. Nothing polls meanwhile: the count is that of all threads.
    begin = time.monotonic()
    c_.key(47)
    msg = p.challenge()
    time.sleep(0.3)
    before = sleeps(proc.pid)
    time.sleep(1)
    waits = sleeps(proc.pid) - before
    assert waits <= 3, ("the program does not sleep while the prompt is open", waits)
    assert c_.line() == "expired"
    took = time.monotonic() - begin
    assert 1.9 < took < 4, took
    p.cancelled()
    p.reply(msg, verdict(True, False))  # Too late.
    db.drop(msg)
    held = keys(c_)

    # Without a pointer the program takes nothing back while the prompt is open, because it gets no key.
    c_.key(47)
    msg = p.challenge()
    c_.key(48)
    c_.silent(0.3)
    c_.click()
    assert sorted((c_.line(), c_.line(), c_.line())) == ["cancelled", "key", "key"]
    c_.key(48)
    c_.silent(0.2)
    c_.free()
    p.cancelled()
    p.reply(msg, verdict(False, False))  # So does the real one.
    db.drop(msg)
    case("after that", answer(verdict(True, False)), "success")

    # The window closes while the prompt is open.
    c_.key(47)
    msg = p.challenge()
    end(c_, conn)
    p.cancelled()
    p.reply(msg, verdict(True, False))
    db.drop(msg)
    line = c_.line()
    assert line == closing("service"), line  # The next run, `again`, begins without keys.
    return took, waits, held


def keys(c_):
    """After the end of a question. Each silence stands beside the same key later, which the program hears."""
    # The rest of a password, for longer than the quiet time. The program hears nothing, and also not later.
    for _ in range(12):
        c_.key(48)
        c_.silent(0.25)
    c_.silent(1.2)  # Not yet: two seconds.
    c_.key(48)
    c_.silent(0.2)
    # Another window has the keyboard. That time does not count.
    c_.focus(False)
    c_.silent(2.5)
    c_.focus(True)
    begin = time.monotonic()
    c_.key(48)
    c_.silent(0.2)
    # A user without a pointer waits. Then the first key is heard, and there is one line for it.
    before = sleeps(c_.proc.pid)
    c_.silent(1.9 - (time.monotonic() - begin))
    time.sleep(0.4)
    waits = sleeps(c_.proc.pid) - before
    assert waits <= 6, ("the program does not sleep while it waits", waits)
    c_.key(48)
    assert c_.line() == "key"
    c_.silent(0.1)
    return time.monotonic() - begin


def again(conn, proc, p, how):
    """A run after one that closed its window while the prompt was open, or that failed then. No key of it is heard."""
    c_ = Window(conn, proc)
    c_.start(wl.NUMBERS)
    # This has to be shorter than the quiet time. Without the service nobody comes to the bus.
    if how != "held":
        begin = time.monotonic()
        settled(p)
        assert time.monotonic() - begin < 1.5, "too slow to say anything"
    for _ in range(8):  # The rest of the password, for longer than the quiet time. A key that asks is dropped too.
        c_.key(48)
        c_.key(47)
        c_.silent(0.3)
    p.quiet(0.1)
    if how == "waits":
        c_.silent(2.3)
    elif how == "clicks":
        c_.free()
    else:
        end(c_, conn)  # Still held, so the run after this one is too.
        assert c_.line() == "end, refused 0, code 0; "
        return
    c_.key(48)
    assert c_.line() == "key"
    if how == "waits":  # The program closes it this time, with an open question.
        c_.key(47)
        db.drop(p.challenge())
        end(c_, conn)
        p.cancelled()
    else:
        end(c_, conn)
    assert c_.line() == "end, refused 0, code 0; "


def fails(conn, proc, p):
    """The compositor breaks the protocol while the prompt is open. The run ends with an error."""
    c_ = Window(conn, proc)
    c_.start(wl.NUMBERS)
    settled(p)
    c_.key(47)
    db.drop(p.challenge())
    conn.sendall(wl.packet(0, 0))
    while conn.recv(4096):
        pass
    p.cancelled()
    assert c_.line() == "failed"


def together(listener, conn, proc, p):
    """Runs in two threads. The first one is open all the time, and none that ends beside it may forget what it left."""
    first = Window(conn, proc)
    first.start(wl.NUMBERS)
    settled(p)

    def beside(act):
        other, _ = listener.accept()
        with other:
            p.number = None
            c_ = Window(other, proc)
            c_.start(wl.NUMBERS)
            time.sleep(0.7)
            act(c_)
            end(c_, other)
            assert c_.line() == "end, refused 0, code 0; "

    def held(c_):
        c_.key(48)
        c_.silent(0.2)

    def done(c_):
        held(c_)
        c_.free()

    first.key(47)
    msg = p.challenge()
    first.click()  # Withdrawn. It says so, and then the program starts the next run.
    assert sorted((first.line(), first.line(), first.line())) == ["cancelled", "key", "key"]
    p.cancelled()
    db.drop(msg)
    beside(done)  # The user is done with this one, and not with the first.
    beside(held)
    first.free()
    first.key(48)
    assert first.line() == "key"
    end(first, conn)
    assert first.line() == "end, refused 0, code 0; "


def apart(listener, conn, proc, p):
    """The first run has nothing to do with the question of the second. It ends later, and in order."""
    first = Window(conn, proc)
    first.start(wl.NUMBERS)
    settled(p)
    first.key(48)  # The mark of the run before is gone, or this would be silent.
    assert first.line() == "key"
    other, _ = listener.accept()
    with other:
        p.number = None
        c_ = Window(other, proc)
        c_.start(wl.NUMBERS)
        time.sleep(0.7)
        c_.key(47)
        db.drop(p.challenge())
        end(c_, other)
        p.cancelled()
        assert c_.line() == "end, refused 0, code 0; "
    end(first, conn)
    assert first.line() == "end, refused 0, code 0; "


def nobody(conn, proc, p, what):
    """There is a polkit, and it must not hear anything. The run before ended in order, so this one begins with keys."""
    c_ = Window(conn, proc)
    deadline = time.monotonic() + 6
    while names(p) != p.alone:  # The connection of the run before may still be open.
        assert time.monotonic() < deadline, (what, "the run before keeps its connection", names(p), p.alone)
        time.sleep(0.01)
    c_.start(wl.NUMBERS)
    until = time.monotonic() + 0.5
    while time.monotonic() < until:
        assert names(p) == p.alone, (what, "the system bus was opened", names(p), p.alone)
        time.sleep(0.01)
    c_.key(47)
    line = c_.line()
    assert line == "unavailable", (what, line)
    p.quiet(0.2)
    c_.free()  # Otherwise the next run begins without keys.
    end(c_, conn)
    line = c_.line()
    assert line == closing(what), line


def lost(conn, proc, p):
    """The bus itself goes away while the prompt is open. The window stays."""
    c_ = Window(conn, proc)
    c_.start(wl.NUMBERS)
    settled(p)
    c_.key(47)
    db.drop(p.challenge())
    p.bus.proc.kill()
    assert c_.line() == "unavailable"
    c_.key(47)
    c_.silent(0.2)
    c_.free()
    c_.key(47)
    assert c_.line() == "unavailable"
    end(c_, conn)
    assert c_.line() == closing("lost")


def main(root):
    path = os.path.join(root, "display")
    system, session, other, bare = (Bus(root, name) for name in ("system", "session", "other", "bare"))
    buses = [system, session, other, bare]
    helper = None
    try:
        p = Polkit(system)
        shell = session.connect()
        db.check(db.claim(shell, SHELL, 4, None) == 1, "name of the shell")
        # On this bus the shell is another process than the compositor of the window.
        helper = subprocess.Popen(
            [sys.executable, "-I", os.path.abspath(__file__), "--shell", other.address], stdout=subprocess.PIPE)
        assert helper.stdout.readline() == b"ready\n"
        missing = f"unix:path={root}/missing"
        # Each run: the two buses, how, and what the compositor does.
        ours = system.address, session.address
        runs = [(*ours, "plain", "service"), (*ours, "none", "held"), (*ours, "plain", "waits"), (*ours, "plain", "clicks"),
                (*ours, "late", "service"), (*ours, "plain", "clicks"),
                (*ours, "failing", "fails"), (*ours, "plain", "clicks"),
                (*ours, "beside", "together"), (*ours, "plain", None), (*ours, "plain", None), (*ours, "plain", "clicks"),
                (*ours, "beside", "apart"), (*ours, "plain", None), (*ours, "plain", "clicks"),
                (system.address, other.address, "plain", "another shell"),
                (system.address, bare.address, "plain", "no shell"),
                (system.address, missing, "plain", "no session bus"),
                (missing, session.address, "plain", "no system bus"),
                (system.address, session.address, "none", "no grant"),
                (system.address, session.address, "plain", "lost")]
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
            listener.bind(path)
            listener.listen(1)
            listener.settimeout(6)
            p.alone = names(p)
            arguments = [a for run in runs for a in run[:3]]
            with subprocess.Popen([os.path.join(root, "client"), path, *arguments], stdout=subprocess.PIPE) as proc:
                try:
                    for *_, kind in runs:
                        if kind is None:  # `together` and `apart` take it.
                            continue
                        conn, _ = listener.accept()
                        with conn:
                            p.number = None  # Numbers start again with each run.
                            if kind == "service":
                                took, waits, held = service(conn, proc, p)
                            elif kind in ("held", "waits", "clicks"):
                                again(conn, proc, p, kind)
                            elif kind in ("together", "apart"):
                                (together if kind == "together" else apart)(listener, conn, proc, p)
                            elif kind == "fails":
                                fails(conn, proc, p)
                            elif kind == "lost":
                                lost(conn, proc, p)
                            else:
                                nobody(conn, proc, p, kind)
                    assert proc.wait(timeout=6) == 0
                finally:
                    if proc.poll() is None:
                        proc.kill()
        print("authentication against a mock of polkit: success, refusals, dismissal, no agent, wrong sender, serial and "
              f"form, error, loss and return of the service, withdrawal and closing OK (time-out of 2 s after {took:.2f} s, "
              f"{waits} waits in a second of an open prompt)")
        print(f"authentication: after each question the program gets no key until a press of the pointer, or {held:.2f} s after "
              "the last key OK")
        print("authentication: a run after one that closed its window or failed in that time begins without keys, also the second "
              "one after it, until a wait or a press of the pointer. "
              "The same beside a run that is open in another thread OK")
        print("authentication: another shell, no shell, no session bus, no system bus and no grant give `unavailable`, and "
              "polkit hears nothing OK")
        print("authentication: the host learns the reason for each `unavailable`, and the program does not OK")
    finally:
        if helper:
            helper.kill()
            helper.wait()
        for bus in buses:
            bus.proc.kill()
            bus.proc.wait()


if __name__ == "__main__":
    if sys.argv[1] == "--shell":
        conn = db.connect(sys.argv[2].encode(), None)
        db.check(conn and db.register(conn, None) and db.claim(conn, SHELL, 4, None) == 1, "name of the shell")
        print("ready", flush=True)
        while db.poll(conn, 1000):
            while msg := db.pop(conn):
                db.drop(msg)
    else:
        main(sys.argv[1])

"""Private IBus transcript, driven by real XTEST events (Plan §3.7, §4.9–11)."""

from contextlib import contextmanager
import ctypes as c
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import time
from types import SimpleNamespace

# Share the private libdbus ABI declarations. No system bus resolution.
db = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("portal-peer.py"))))
check = db.check
no_reply = db.bind("message_get_no_reply", db.I, db.P)
SERVICE = b"org.freedesktop.IBus"
ROOT = b"/org/freedesktop/IBus"
INTERFACE = SERVICE + b".InputContext"
CONTEXT = ROOT + b"/InputContext_1"


def arguments(msg):
    it, value = db.Iter(), db.U()
    check(db.begin(msg, it), "missing arguments")
    result = []
    while True:
        check(db.arg_type(it) == ord("u"), "expected uint32")
        db.basic(it, c.byref(value))
        result.append(value.value)
        if not db.next_arg(it):
            return result


def append(it, kind, value):
    check(db.append(it, ord(kind), c.byref(value)), "append failed")


def emit(conn, msg, *values):
    out = db.Iter()
    db.writing(msg, out)
    for kind, value in values:
        append(out, kind, value)
    db.emit(conn, msg)


@contextmanager
def container(parent, kind, signature=None):
    child = db.Iter()
    check(db.start_array(parent, ord(kind), signature, child), "open container")
    yield child
    check(db.end_array(parent, child), "close container")


@contextmanager
def serializable(parent, name, signature):
    with container(parent, "v", signature) as variant, container(variant, "r") as record:
        append(record, "s", db.S(name))
        with container(record, "a", b"{sv}"):
            pass  # No attachments.
        yield record


def text_signal(conn, context, text, preedit=False):
    """IBusSerializable text with one underline covering all Unicode scalars."""
    member = b"UpdatePreeditText" if preedit else b"CommitText"
    msg, args = db.signal(context, INTERFACE, member), db.Iter()
    db.writing(msg, args)
    with serializable(args, b"IBusText", b"(sa{sv}sv)") as body:
        append(body, "s", db.S(text.encode()))
        with serializable(body, b"IBusAttrList", b"(sa{sv}av)") as attrs:
            with container(attrs, "a", b"v") as items:
                with serializable(items, b"IBusAttribute", b"(sa{sv}uuuu)") as attr:
                    for value in (1, 1, 0, len(text)):
                        append(attr, "u", db.U(value))
    if preedit:
        append(args, "u", db.U(len(text)))
        append(args, "b", db.U(1))
    db.emit(conn, msg)


def xtest(*args):
    subprocess.run(["xdotool", *args], check=True, timeout=3)


class Transcript:
    """One authenticated connection. Every call must match in exact order."""

    def __init__(self, conn):
        self.conn = conn
        self.caller = None
        self.deadline = time.monotonic() + 16

    @contextmanager
    def call(self, path, member, signature=b"", interface=INTERFACE, one_way=False):
        while time.monotonic() < self.deadline:
            msg = db.pop(self.conn)
            if not msg:
                check(db.poll(self.conn, 20), "bus disconnected")
                continue
            try:
                if db.kind(msg) != 1:
                    continue
                self.caller = self.caller or db.sender(msg)
                check(db.sender(msg) == self.caller, "changed caller")
                check(db.destination(msg) == db.unique(self.conn), "expected pinned owner")
                actual = (db.path(msg), db.interface(msg), db.member(msg), db.signature(msg))
                check(actual == (path, interface, member, signature), (actual, member))
                check(bool(no_reply(msg)) == one_way, "unexpected reply policy")
                yield msg
                return
            finally:
                db.drop(msg)
        raise TimeoutError(member)

    def focus(self, context):
        with self.call(ROOT, b"CreateInputContext", b"s", SERVICE) as msg:
            it = db.Iter()
            check(db.begin(msg, it) and db.string(it) == "LeanGtk", "client name")
            emit(self.conn, db.reply(msg), ("o", db.S(context)))
        with self.call(context, b"SetCapabilities", b"u") as msg:
            check(arguments(msg) == [9], "capabilities")
            emit(self.conn, db.reply(msg))
        with self.call(context, b"FocusIn") as msg:
            emit(self.conn, db.reply(msg))

    @contextmanager
    def key(self, context, symbol, code, release=False):
        with self.call(context, b"ProcessKeyEvent", b"uuu") as msg:
            check(arguments(msg) == [symbol, code, int(release) << 30],
                  "unexpected key symbol, physical keycode or release flag")
            yield msg

    def answer(self, msg, handled):
        emit(self.conn, db.reply(msg), ("b", db.U(handled)))

    def retired(self):
        while time.monotonic() < self.deadline:
            if not db.has_owner(self.conn, self.caller, None):
                return
            check(db.poll(self.conn, 20), "bus disconnected")
        raise TimeoutError("input socket still open")


def serve(conn):
    check(db.register(conn, None), "private EXTERNAL registration")
    check(db.claim(conn, SERVICE, 4, None) == 1, "name claim")
    print("ready", flush=True)
    window = subprocess.check_output(
        ["xdotool", "search", "--sync", "--onlyvisible", "--name", "^LeanGtk IBus$"],
        text=True, timeout=10).splitlines()
    check(len(window) == 1, window)
    xtest("windowfocus", "--sync", window[0], "key", "Tab")
    peer = Transcript(conn)
    peer.focus(CONTEXT)
    xtest("key", "a", "BackSpace", "BackSpace")
    with peer.key(CONTEXT, 97, 30) as msg:
        emit(conn, db.signal(CONTEXT, INTERFACE, b"ForwardKeyEvent"),
             ("u", db.U(122)), ("u", db.U(44)), ("u", db.U(0)))
        peer.answer(msg, True)
    with peer.key(CONTEXT, 97, 30, release=True) as msg:
        text_signal(conn, CONTEXT, "にほ", preedit=True)
        peer.answer(msg, True)
    # The first decline must leave the committed text intact. The second
    # must delete the character committed between the two physical presses.
    for value in ("λ", "é"):
        with peer.key(CONTEXT, 0xff08, 14) as msg:
            peer.answer(msg, False)
        with peer.key(CONTEXT, 0xff08, 14, release=True) as msg:
            text_signal(conn, CONTEXT, value)
            peer.answer(msg, True)

    # Hold x unanswered across a pointer focus change. No key (including
    # release and Tab) may reach the peer during the protected edit.
    xtest("keydown", "x")
    with peer.key(CONTEXT, 120, 45) as stale:
        # Center of the lower 40 px frame. Only move the pointer relative
        # to the window. The click and all keys use the real server focus.
        xtest("mousemove", "--window", window[0], "100", "60", "click", "1", "keyup", "x")
        with peer.call(CONTEXT, b"FocusOut", one_way=True):
            pass
        with peer.call(CONTEXT, b"Destroy", interface=SERVICE + b".Service", one_way=True):
            pass
        text_signal(conn, CONTEXT, "stale")
        xtest("key", "q", "Tab")
        fresh = ROOT + b"/InputContext_2"
        peer.focus(fresh)
        xtest("key", "b", "c")
        with peer.key(fresh, 98, 48) as msg:
            # An obsolete true reply must not swallow the new declined b.
            peer.answer(stale, True)
            text_signal(conn, CONTEXT, "stale")
            peer.answer(msg, False)
    with peer.key(fresh, 98, 48, release=True) as msg:
        peer.answer(msg, False)
    with peer.key(fresh, 99, 46):
        peer.retired()  # No reply. The key deadline must release c.
    xtest("key", "d")  # The same editor still receives local X11 input.


if __name__ == "__main__":
    check(os.environ.get("LGTK_XVFB") == os.environ["DISPLAY"] + ":" + os.environ["XAUTHORITY"],
          "expected private Xvfb")
    address = sys.argv[1]
    check(re.fullmatch(r"unix:path=/[^;,]+/bus,guid=[a-f0-9]{32}", address), "expected test socket")
    connection = db.connect(address.encode(), None)
    check(connection, "private connection")
    db.exit_on_disconnect(connection, False)
    try:
        serve(connection)
    finally:
        db.close(connection)
        db.release(connection)

"""Private IBus transcript, driven by real XTEST events (Plan §3.7, §4.9–11)."""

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


def emit(conn, msg, *values):
    out = db.Iter()
    db.writing(msg, out)
    for kind, value in values:
        check(db.append(out, ord(kind), c.byref(value)), "append failed")
    db.emit(conn, msg)


def serve(conn):
    check(db.register(conn, None), "private EXTERNAL registration")
    check(db.claim(conn, SERVICE, 4, None) == 1, "name claim")
    print("ready", flush=True)
    window = subprocess.check_output(
        ["xdotool", "search", "--sync", "--onlyvisible", "--name", "^LeanGtk IBus$"],
        text=True, timeout=10).splitlines()
    check(len(window) == 1, window)
    subprocess.run(["xdotool", "windowfocus", "--sync", window[0], "key", "Tab"],
                   check=True, timeout=3)
    caller = None
    expected = [(b"CreateInputContext", b"s"), (b"SetCapabilities", b"u"), (b"FocusIn", b"")]
    keys = [(97, 30, 0), (97, 30, 1 << 30), (98, 48, 0), (98, 48, 1 << 30), (99, 46, 0)]
    deadline = time.monotonic() + 16
    while time.monotonic() < deadline:
        msg = db.pop(conn)
        if not msg:
            if not keys and not db.has_owner(conn, caller, None):
                # Only the input socket should have closed. The same editor must
                # receive this key from X11, without another IBus round trip.
                subprocess.run(["xdotool", "key", "d"], check=True, timeout=3)
                return
            check(db.poll(conn, 20), "bus disconnected")
            continue
        try:
            if db.kind(msg) != 1:
                continue
            caller = caller or db.sender(msg)
            check(caller == db.sender(msg), "changed caller")
            member = db.member(msg)
            wanted = expected.pop(0) if expected else (b"ProcessKeyEvent", b"uuu")
            check((member, db.signature(msg)) == wanted, (member, db.signature(msg), wanted))
            if member == b"CreateInputContext":
                check(db.path(msg) == ROOT and db.interface(msg) == SERVICE, "service")
                it = db.Iter()
                check(db.begin(msg, it) and db.string(it) == "LeanGtk", "client name")
                emit(conn, db.reply(msg), ("o", db.S(CONTEXT)))
                continue
            check(db.path(msg) == CONTEXT and db.interface(msg) == INTERFACE, "context")
            if member == b"SetCapabilities":
                check(arguments(msg) == [9], "capabilities")
                emit(conn, db.reply(msg))
            elif member == b"FocusIn":
                emit(conn, db.reply(msg))
                subprocess.run(["xdotool", "key", "a", "b", "c"], check=True, timeout=3)
            else:
                key = tuple(arguments(msg))
                check(keys and key == keys.pop(0), key)
                if key[0] == 99:
                    continue  # No reply. The client's deadline must retire the peer.
                if key == (97, 30, 0):
                    emit(conn, db.signal(CONTEXT, INTERFACE, b"ForwardKeyEvent"),
                         ("u", db.U(122)), ("u", db.U(44)), ("u", db.U(0)))
                emit(conn, db.reply(msg), ("b", db.U(key[0] == 97)))
        finally:
            db.drop(msg)
    raise TimeoutError((expected, keys))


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

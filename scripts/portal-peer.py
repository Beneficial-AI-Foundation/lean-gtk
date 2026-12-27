"""Independent private portal peer for scripts/test-portal.sh (Plan §4.9–11).

usage: portal-peer.py ADDRESS            notifications and links (Tests/Portal/Live.lean)
       portal-peer.py ADDRESS dialogs    file dialogs (Tests/Portal/DialogLive.lean)
"""

import ctypes as c
import os
import re
import subprocess
import sys
import time

# Use libdbus from the test daemon installation. No default bus lookup.
db = c.CDLL("libdbus-1.so.3")
P, S, I, U = c.c_void_p, c.c_char_p, c.c_int, c.c_uint32
# Pointer-aligned storage for DBusMessageIter (opaque ABI in dbus-message.h).
Iter = P * 16


def bind(name, result, *args):
    fn = getattr(db, "dbus_" + name)
    fn.restype, fn.argtypes = result, args
    return fn


connect = bind("connection_open_private", P, S, P)
register = bind("bus_register", I, P, P)
claim = bind("bus_request_name", I, P, S, U, P)
unique = bind("bus_get_unique_name", S, P)
has_owner = bind("bus_name_has_owner", I, P, S, P)
exit_on_disconnect = bind("connection_set_exit_on_disconnect", None, P, I)
close = bind("connection_close", None, P)
release = bind("connection_unref", None, P)
poll = bind("connection_read_write", I, P, I)
pop = bind("connection_pop_message", P, P)
send = bind("connection_send", I, P, P, P)
flush = bind("connection_flush", None, P)
drop = bind("message_unref", None, P)
kind = bind("message_get_type", I, P)
sender = bind("message_get_sender", S, P)
destination = bind("message_get_destination", S, P)
path = bind("message_get_path", S, P)
interface = bind("message_get_interface", S, P)
member = bind("message_get_member", S, P)
signature = bind("message_get_signature", S, P)
reply = bind("message_new_method_return", P, P)
signal = bind("message_new_signal", P, S, S, S)
begin = bind("message_iter_init", I, P, P)
next_arg = bind("message_iter_next", I, P)
arg_type = bind("message_iter_get_arg_type", I, P)
basic = bind("message_iter_get_basic", None, P, P)
recurse = bind("message_iter_recurse", None, P, P)
writing = bind("message_iter_init_append", None, P, P)
append = bind("message_iter_append_basic", I, P, I, P)
start_array = bind("message_iter_open_container", I, P, I, S, P)
end_array = bind("message_iter_close_container", I, P, P)
release_name = bind("bus_release_name", I, P, S, P)
fail = bind("message_new_error", P, P, S, S)
no_reply = bind("message_get_no_reply", I, P)

DESKTOP = b"/org/freedesktop/portal/desktop"
NOTIFICATION = b"org.freedesktop.portal.Notification"
OPEN = b"org.freedesktop.portal.OpenURI"
CHOOSER = b"org.freedesktop.portal.FileChooser"
REQUEST = b"org.freedesktop.portal.Request"
NAME = b"org.freedesktop.portal.Desktop"


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def string(it):
    check(arg_type(it) == ord("s"), "expected a string")
    value = S()
    basic(it, c.byref(value))
    return value.value.decode()


def options(it):
    check(next_arg(it) and arg_type(it) == ord("a"), "missing options")
    entries = Iter()
    recurse(it, entries)
    result = {}
    while arg_type(entries):
        check(arg_type(entries) == ord("e"), "expected dict entry")
        entry, value = Iter(), Iter()
        recurse(entries, entry)
        key = string(entry)
        check(key not in result and next_arg(entry) and arg_type(entry) == ord("v"), key)
        recurse(entry, value)
        result[key] = string(value)
        next_arg(entries)
    return result


def emit(conn, msg):
    try:
        check(send(conn, msg, None), "failed to send")
        flush(conn)
    finally:
        drop(msg)


def response(conn, handle, code):
    # Broadcast so receipt of this signal depends on the client's match.
    msg = signal(handle, b"org.freedesktop.portal.Request", b"Response")
    it, array = Iter(), Iter()
    writing(msg, it)
    check(append(it, ord("u"), c.byref(U(code))), "response code")
    check(start_array(it, ord("a"), b"{sv}", array) and end_array(it, array), "results")
    emit(conn, msg)


def gesture(stage, program="portal", key="a"):
    # No --window on the key command. XTEST sends an actual server event.
    win = subprocess.check_output(
        ["xdotool", "search", "--sync", "--onlyvisible", "--name", f"^LeanGtk {program} {stage}$"],
        text=True, timeout=15).splitlines()
    check(len(win) == 1, win)
    subprocess.run(["xdotool", "windowfocus", "--sync", win[0], "key", key],
                   check=True, timeout=5)
    return int(win[0])


def read(it):
    """Any value of the types that a file chooser call has."""
    tag = arg_type(it)
    if tag in b"sog":
        value = S()
        basic(it, c.byref(value))
        return value.value.decode()
    if tag in b"ub":
        value = U()
        basic(it, c.byref(value))
        return bool(value.value) if tag == ord("b") else value.value
    check(tag in b"arev", f"unexpected type {tag}")
    inner, values = Iter(), []
    recurse(it, inner)
    while arg_type(inner):
        values.append(read(inner))
        next_arg(inner)
    return values[0] if tag == ord("v") else tuple(values)


def write(it, tag, value, inner=None):
    """One value. `inner` is the signature inside a variant or an array."""
    if tag in "sou":
        value = S(value.encode()) if tag in "so" else U(value)
        return check(append(it, ord(tag), c.byref(value)), "append")
    box = Iter()
    check(start_array(it, ord(tag), inner, box), "container")
    for kind_, content, sub in value:
        write(box, kind_, content, sub)
    check(end_array(it, box), "container end")


def answer(conn, handle, code, uris=()):
    # As real portals do, with a key that the program has to ignore.
    entries = [("uris", b"as", ("a", [("s", u, None) for u in uris], b"s")),
               ("choices", b"a(ss)", ("a", [], b"(ss)"))]
    msg, it = signal(handle, REQUEST, b"Response"), Iter()
    writing(msg, it)
    write(it, "u", code)
    write(it, "a", [("e", [("s", key, None), ("v", [value], sig)], None)
                    for key, sig, value in entries], b"{sv}")
    emit(conn, msg)


class Dialogs:
    """The portal and its user, for the cases of Tests/Portal/DialogLive.lean in order."""

    def __init__(self, conn):
        self.conn, self.caller, self.tokens = conn, None, set()

    def next(self, *expected, noreply=False):
        """The next call must be exactly this one. Returns its message, path and arguments."""
        deadline = time.monotonic() + 15
        while time.monotonic() < deadline:
            msg = pop(self.conn)
            if not msg:
                check(poll(self.conn, 50), "private bus closed")
                continue
            if kind(msg) == 4:
                drop(msg)
                continue
            actual = interface(msg), member(msg), signature(msg)
            check(kind(msg) == 1 and actual == expected, (expected, actual))
            self.caller = self.caller or sender(msg)
            check(self.caller == sender(msg), "another caller")
            check(bool(no_reply(msg)) == noreply, "reply flag")
            it, values = Iter(), []
            if begin(msg, it):
                values.append(read(it))
                while next_arg(it):
                    values.append(read(it))
            return msg, path(msg), values
        raise TimeoutError(f"no call {expected}")

    def quiet(self, seconds):
        end = time.monotonic() + seconds
        while time.monotonic() < end:
            msg = pop(self.conn)
            if msg:
                check(kind(msg) == 4, ("unexpected call", member(msg)))
                drop(msg)
            else:
                check(poll(self.conn, 20), "private bus closed")

    def finish(self, msg, out):
        drop(msg)
        emit(self.conn, out)

    def dialog(self, stage, win, name=b"OpenFile", rest=None):
        msg, at, args = self.next(CHOOSER, name, b"ssa{sv}")
        parent, title, fields = args
        fields = dict(fields)
        token = fields.pop("handle_token")
        check(at == DESKTOP and parent == f"x11:{win:x}" and title == f"Case {stage} \u03bb",
              (stage, at, args))
        check(fields == (rest or {}), (stage, fields))
        check(re.fullmatch(r"[A-Za-z0-9_]{16,255}", token) and token not in self.tokens, "token")
        self.tokens.add(token)
        return msg, DESKTOP + b"/request/" + self.caller[1:].replace(b".", b"_") + b"/" + token.encode()

    def confirm(self, msg, handle):
        out, it = reply(msg), Iter()
        writing(out, it)
        write(it, "o", handle.decode())
        self.finish(msg, out)

    def version(self, number):
        msg, at, args = self.next(b"org.freedesktop.DBus.Properties", b"Get", b"ss")
        check(at == DESKTOP and args == [CHOOSER.decode(), "version"], args)
        out, it = reply(msg), Iter()
        writing(out, it)
        write(it, "v", [("u", number, None)], b"u")
        self.finish(msg, out)

    def closed(self, handle):
        msg, at, args = self.next(REQUEST, b"Close", b"", noreply=True)
        check(at == handle and args == [], ("Close", at))
        drop(msg)

    def user(self, stage, **more):
        return gesture(stage, "dialogs", **more)


def switches():
    # The loop runs on the main thread of the program that started this peer.
    pid = os.getppid()
    with open(f"/proc/{pid}/task/{pid}/status") as status:
        return int(re.search(r"^voluntary_ctxt_switches:\s+(\d+)", status.read(), re.M).group(1))


def dialogs(conn):
    check(register(conn, None), "private EXTERNAL registration")
    check(claim(conn, NAME, 4, None) == 1, "name claim")
    print("ready", flush=True)
    p = Dialogs(conn)

    def simple(stage, code, uris=(), early=False, name=b"OpenFile", rest=None):
        msg, handle = p.dialog(stage, p.user(stage), name, rest)
        if early:
            answer(conn, handle, code, uris)
        p.confirm(msg, handle)
        if not early:
            answer(conn, handle, code, uris)

    globs = tuple((0, g) for g in ("*.[nN][eE][sS]", "*.[zZ][iI][pP]"))
    simple(0, 0, ["file:///home/a/Ein%20Spiel%20%CE%BB.NES"],
           rest={"filters": (("*.nes *.ZIP", globs),)})
    win = p.user(1)
    p.version(3)
    msg, handle = p.dialog(1, win, rest={"directory": True})
    p.confirm(msg, handle)
    answer(conn, handle, 0, ["file:///home/a"])
    p.user(2)
    p.version(2)  # Too old for a folder. No dialog may follow.
    new = ["file:///home/a/new%20file"]
    simple(3, 0, new, name=b"SaveFile")

    # The user takes time. The program sleeps, and other requests are served.
    msg, handle = p.dialog(4, p.user(4))
    p.confirm(msg, handle)
    p.quiet(0.5)
    before = switches()
    p.quiet(1)
    check(switches() - before <= 1, ("woken while a dialog waits", switches() - before))
    p.user(4, key="n")
    msg, _, args = p.next(NOTIFICATION, b"AddNotification", b"sa{sv}")
    check(args[0] == "beside", args)
    p.finish(msg, reply(msg))
    p.quiet(0.3)
    answer(conn, handle, 1)

    msg, _ = p.dialog(5, p.user(5))
    p.finish(msg, fail(msg, b"org.freedesktop.portal.Error.NotAllowed", b"denied"))
    simple(6, 0, ["file:///home/a/1", "file:///home/a/2"])
    simple(7, 0, ["sftp://example.invalid/home/a/1"])
    simple(8, 0, new, early=True)

    # The window of the dialog closes. The other window goes on, and a late answer changes nothing.
    msg, handle = p.dialog(9, p.user("aux"))
    p.confirm(msg, handle)
    p.quiet(0.2)
    p.user("aux", key="c")
    p.closed(handle)
    answer(conn, handle, 0, new)
    p.quiet(0.3)
    p.user(9)

    check(release_name(conn, NAME, None) == 1, "name release")
    p.user(10)  # There is no portal.
    subprocess.check_output(["xdotool", "search", "--sync", "--onlyvisible", "--name",
                             "^LeanGtk dialogs 11$"], timeout=15)
    check(claim(conn, NAME, 4, None) == 1, "second name claim")

    # The program ends while its dialog is on the screen.
    msg, handle = p.dialog(11, p.user(11))
    p.confirm(msg, handle)
    p.quiet(0.2)
    p.user(11, key="q")
    p.closed(handle)
    deadline = time.monotonic() + 2
    while has_owner(conn, p.caller, None):
        check(time.monotonic() < deadline, "the program did not end")
        p.quiet(0.05)


def serve(conn):
    check(register(conn, None), "private EXTERNAL registration")
    check(claim(conn, b"org.freedesktop.portal.Desktop", 4, None) == 1, "name claim")
    print("ready", flush=True)
    gesture(0)
    expected = [(NOTIFICATION, b"AddNotification", b"sa{sv}"),
                (OPEN, b"OpenURI", b"ssa{sv}"), (OPEN, b"OpenURI", b"ssa{sv}"),
                (NOTIFICATION, b"RemoveNotification", b"s"),
                (NOTIFICATION, b"AddNotification", b"sa{sv}")]
    caller, tokens, index = None, set(), 0
    deadline = time.monotonic() + 35
    while time.monotonic() < deadline:
        msg = pop(conn)
        if not msg:
            if index == len(expected) and not has_owner(conn, caller, None):
                return
            check(poll(conn, 100), "private bus closed")
            continue
        try:
            if kind(msg) == 4:
                continue  # Bus name acquired.
            check(kind(msg) == 1 and index < len(expected), "unexpected portal call")
            caller = caller or sender(msg)
            check(caller == sender(msg) and destination(msg) == unique(conn), "wrong peer")
            actual = interface(msg), member(msg), signature(msg)
            check(path(msg) == DESKTOP and actual == expected[index], (index, actual))
            it = Iter()
            check(begin(msg, it), "empty call")
            first = string(it)
            if index in (0, 4):
                fields = options(it)
                wanted = (("demo", {"title": "Private λ", "body": "line 1\nline 2",
                                    "priority": "high"}) if index == 0 else
                          ("fresh", {"title": "Recovered", "body": "", "priority": "normal"}))
                check((first, fields) == wanted, (index, first, fields))
                emit(conn, reply(msg))
            elif index in (1, 2):
                check(first == "" and next_arg(it), "wrong parent or missing URI")
                uri = "https://example.invalid/" + ("one" if index == 1 else "two")
                check(string(it) == uri, "wrong URI")
                fields = options(it)
                token = fields.get("handle_token", "")
                check(len(fields) == 1 and re.fullmatch(r"[A-Za-z0-9_]{16,255}", token)
                      and token not in tokens, "missing, malformed or reused token")
                tokens.add(token)
                handle = DESKTOP + b"/request/" + caller[1:].replace(b".", b"_") + b"/" + token.encode()
                result, out = reply(msg), Iter()
                writing(result, out)
                check(append(out, ord("o"), c.byref(S(handle))), "request handle")
                if index == 1:
                    response(conn, handle, 0)  # Before the method return.
                emit(conn, result)
                if index == 2:
                    response(conn, handle, 1)  # After the method return.
            else:
                check(first == "demo", "wrong withdrawal")
                time.sleep(5.5)  # Activation expires after five seconds.
                emit(conn, reply(msg))
                gesture(8)  # Requires all three denials to have arrived.
            index += 1
        finally:
            drop(msg)
    raise TimeoutError(f"peer timed out after {index} methods")


if __name__ == "__main__":
    check(os.environ.get("LGTK_XVFB") == os.environ["DISPLAY"] + ":" + os.environ["XAUTHORITY"],
          "expected private Xvfb")
    address = sys.argv[1]
    check(re.fullmatch(r"unix:path=/[^;,]+/bus,guid=[a-f0-9]{32}", address), "expected test socket")
    connection = connect(address.encode(), None)
    check(connection, "private connection")
    exit_on_disconnect(connection, False)
    try:
        {(): serve, ("dialogs",): dialogs}[tuple(sys.argv[2:])](connection)
    finally:
        close(connection)
        release(connection)

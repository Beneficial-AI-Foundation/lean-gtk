"""Independent private portal peer for scripts/test-portal.sh (Plan §4.9–11)."""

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

DESKTOP = b"/org/freedesktop/portal/desktop"
NOTIFICATION = b"org.freedesktop.portal.Notification"
OPEN = b"org.freedesktop.portal.OpenURI"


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


def gesture(stage):
    # No --window on the key command. XTEST sends an actual server event.
    win = subprocess.check_output(
        ["xdotool", "search", "--sync", "--onlyvisible", "--name", f"^LeanGtk portal {stage}$"],
        text=True, timeout=15).splitlines()
    check(len(win) == 1, win)
    subprocess.run(["xdotool", "windowfocus", "--sync", win[0], "key", "a"],
                   check=True, timeout=5)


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
        serve(connection)
    finally:
        close(connection)
        release(connection)

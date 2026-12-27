"""Independent XDND v5 source for scripts/with-xvfb.sh.

Run with python3 -I. Specify the decimal destination window and local x,y.
Repeat --uri to send an ordered list of already escaped ASCII file URIs.
No path is opened. Only the test process uses Xlib.
"""
import argparse
import ctypes as c
import os
import time


def require(condition, message):
    if not condition:
        raise SystemExit(f"xdnd-peer: {message}")


display = os.environ.get("DISPLAY")
authority = os.environ.get("XAUTHORITY")
require(display and authority and os.environ.get("LGTK_XVFB") == f"{display}:{authority}",
        "requires scripts/with-xvfb.sh")

# Xlib stores 32-bit properties and format-32 ClientMessage words as native longs.
I, U, L, D = c.c_int, c.c_ulong, c.c_long, c.c_void_p
header = [("type", I), ("serial", U), ("synthetic", I), ("display", D)]


class Message(c.Structure):
    _fields_ = header + [("window", U), ("atom", U), ("format", I), ("data", L * 5)]


class Request(c.Structure):
    _fields_ = header + [(name, U) for name in
                         ("owner", "requestor", "selection", "target", "property", "time")]


class Notify(c.Structure):
    _fields_ = header + Request._fields_[5:]


class Property(c.Structure):
    _fields_ = header + [("window", U), ("atom", U), ("time", U), ("state", I)]


class Destroy(c.Structure):
    _fields_ = header + [("recipient", U), ("window", U)]


class Event(c.Union):
    _fields_ = [("type", I), ("message", Message), ("request", Request), ("notify", Notify),
                ("prop", Property), ("destroy", Destroy), ("pad", L * 24)]


x = c.CDLL("libX11.so.6")
P = c.POINTER


def bind(name, result, *args):
    func = getattr(x, "X" + name)
    func.argtypes = args
    func.restype = result
    return func


open_display = bind("OpenDisplay", D, c.c_char_p)
close = bind("CloseDisplay", I, D)
root_window = bind("DefaultRootWindow", U, D)
create = bind("CreateSimpleWindow", U, D, U, I, I, c.c_uint, c.c_uint, c.c_uint, U, U)
destroy = bind("DestroyWindow", I, D, U)
intern = bind("InternAtom", U, D, c.c_char_p, I)
select = bind("SelectInput", I, D, U, L)
send_event = bind("SendEvent", I, D, U, I, L, P(Event))
pending = bind("Pending", I, D)
next_event = bind("NextEvent", I, D, P(Event))
sync = bind("Sync", I, D, I)
translate = bind("TranslateCoordinates", I, D, U, U, I, I, P(I), P(I), P(U))
get_property = bind("GetWindowProperty", I, D, U, U, L, L, I, U,
                    P(U), P(I), P(U), P(U), P(D))
change = bind("ChangeProperty", I, D, U, U, U, I, I, D, I)
free = bind("Free", I, D)
set_owner = bind("SetSelectionOwner", I, D, U, U, U)
get_owner = bind("GetSelectionOwner", U, D, U)

def fresh_ids(connection, root):
    """The server gives a new client the IDs of one that closed. Leave some out, so that a late
    answer to the last test process does not reach this one."""
    for _ in range(1 + os.getpid() % 997):
        destroy(connection, create(connection, root, 0, 0, 1, 1, 0, 0, 0))


class Source:
    def __init__(self, d, dest):
        self.d = d
        self.dest = dest
        self.root = root_window(d)
        fresh_ids(d, self.root)
        self.src = create(d, self.root, 0, 0, 1, 1, 0, 0, 0)
        self.uri = self.atom("text/uri-list")
        self.copy = self.atom("XdndActionCopy")
        self.selection = self.atom("XdndSelection")
        select(d, self.src, 1 << 22)

    def atom(self, name):
        return intern(self.d, name.encode("ascii"), 0)

    def aware(self):
        ty, fmt, n, after, raw = U(), I(), U(), U(), D()
        result = get_property(self.d, self.dest, self.atom("XdndAware"), 0, 1, 0, 4,
                              *map(c.byref, (ty, fmt, n, after, raw)))
        require(result == 0, "cannot read XdndAware")
        try:
            if not ty.value:
                return False
            require((ty.value, fmt.value, n.value, after.value) == (4, 32, 1, 0),
                    "malformed XdndAware")
            return c.cast(raw, P(U))[0] == 5
        finally:
            if raw.value:
                free(raw)

    def wait(self, label, predicate):
        end = time.monotonic() + 8
        while time.monotonic() < end:
            if pending(self.d):
                e = Event()
                next_event(self.d, c.byref(e))
                if predicate(e):
                    return e
                require(e.type not in (30, 33), f"unexpected event {e.type} awaiting {label}")
            else:
                time.sleep(0.005)
        raise SystemExit(f"xdnd-peer: timeout awaiting {label}")

    def send(self, name, *words):
        e = Event()
        e.message = Message(33, 0, 0, self.d, self.dest, self.atom(name), 32,
                            (L * 5)(self.src, *words))
        require(send_event(self.d, self.dest, 0, 0, c.byref(e)), f"send {name}")
        sync(self.d, 0)

    def response(self, name, words):
        kind = self.atom(name)
        e = self.wait(name, lambda e: e.type == 33 and e.message.atom == kind)
        m = e.message
        require(m.synthetic and m.window == self.src and m.format == 32 and
                list(m.data) == [self.dest, *words], f"invalid {name}: {list(m.data)}")

    def offer(self, args):
        end = time.monotonic() + 5
        while self.aware() != (args.mode != "disabled"):
            require(time.monotonic() < end, "unexpected XdndAware state")
            time.sleep(0.02)
        if args.mode == "disabled":
            return
        rx, ry, child = I(), I(), U()
        require(translate(self.d, self.dest, self.root, args.x, args.y, c.byref(rx),
                          c.byref(ry), c.byref(child)), "target on different screen")
        xy = ((rx.value & 65535) << 16) | (ry.value & 65535)
        set_owner(self.d, self.selection, self.src, 0)
        require(get_owner(self.d, self.selection) == self.src, "selection claim failed")
        # Force real property discovery by placing the URI type fourth.
        types = [self.atom(n) for n in ("text/plain", "UTF8_STRING", "text/html")]
        extra = self.atom("image/png") if args.mode == "refused" else self.uri
        prop = self.atom("XdndTypeList")
        change(self.d, self.src, prop, 4, 32, 0, (U * 4)(*types, extra), 4)
        stamp = self.wait("server time", lambda e: e.type == 28 and e.prop.atom == prop).prop.time
        if args.mode == "gone":
            self.offer_until_accepted(types, xy, stamp)
            self.send("XdndDrop", 0, stamp)
            return
        self.send("XdndEnter", (5 << 24) | 1, *types)
        self.send("XdndPosition", 0, xy, stamp, self.copy)
        if args.mode == "refused":
            self.response("XdndStatus", [2, 0, 0, 0])
            self.send("XdndLeave")
            return
        if args.mode == "vanish":
            return
        self.response("XdndStatus", [3, 0, 0, self.copy])
        if args.mode == "lost":
            set_owner(self.d, self.selection, 0, 0)
        self.send("XdndDrop", 0, stamp)
        if args.mode == "lost":
            self.response("XdndFinished", [0, 0, 0, 0])
            return
        request = self.wait("conversion", lambda e: e.type == 30)
        r = request.request
        require(not r.synthetic and r.owner == self.src and r.requestor not in (0, self.dest) and
                r.time == stamp and r.selection == self.selection and r.target == self.uri and
                r.property, "mismatched selection conversion")
        select(self.d, r.requestor, (1 << 22) | (1 << 17))
        if args.mode == "cancel":
            self.send("XdndLeave")
        elif args.mode == "timeout":
            # Withhold SelectionNotify. There is no additional input to
            # wake the driver until its own transfer deadline expires.
            started = time.monotonic()
            self.response("XdndFinished", [0, 0, 0, 0])
            require(time.monotonic() - started >= 4, "conversion failed before its deadline")
        else:
            self.convert(r, args)
            self.response("XdndFinished", [0, 0, 0, 0] if args.mode == "invalid"
                          else [1, self.copy, 0, 0])
        self.wait("requestor retirement", lambda e: e.type == 17 and
                  not e.destroy.synthetic and e.destroy.window == r.requestor)

    def offer_until_accepted(self, types, xy, stamp):
        """The target may still wait for the last source, which closed without a word."""
        kind = self.atom("XdndStatus")
        end = time.monotonic() + 8
        while time.monotonic() < end:
            self.send("XdndEnter", (5 << 24) | 1, *types)
            self.send("XdndPosition", 0, xy, stamp, self.copy)
            again = time.monotonic() + 0.5
            while time.monotonic() < again:
                if not pending(self.d):
                    time.sleep(0.005)
                    continue
                e = Event()
                next_event(self.d, c.byref(e))
                if e.type == 33 and e.message.atom == kind and e.message.data[1] & 1:
                    return
        raise SystemExit("xdnd-peer: no source was accepted for 8 seconds")

    def convert(self, r, args):
        uris = args.uri or ["file:///tmp/Lean%20GTK.txt",
                            "file://localhost/tmp/%E6%9D%B1%E4%BA%AC+%23.txt"]
        if args.mode == "invalid":
            uris = [*uris, "file://remote.example/rejected"]
        data = ("\r\n".join(uris) + "\r\n").encode("ascii")

        def put(chunk):
            change(self.d, r.requestor, r.property, r.target, 8, 0, chunk, len(chunk))

        if args.mode == "incr":
            change(self.d, r.requestor, r.property, self.atom("INCR"), 32, 0, c.byref(U(len(data))), 1)
        else:
            put(data)
        e = Event()
        e.notify = Notify(31, 0, 0, self.d, r.requestor, r.selection, r.target, r.property, r.time)
        require(send_event(self.d, r.requestor, 0, 0, c.byref(e)), "send SelectionNotify")
        if args.mode == "incr":
            for off in range(0, len(data) + 7, 7):
                self.wait("INCR deletion", lambda e: e.type == 28 and not e.prop.synthetic and
                          e.prop.window == r.requestor and e.prop.atom == r.property and
                          e.prop.state == 1)
                put(data[off:off+7])


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--window", type=int, required=True)
parser.add_argument("--x", type=int, default=20)
parser.add_argument("--y", type=int, default=25)
parser.add_argument("--uri", action="append")
parser.add_argument("--mode", default="direct",
                    choices=("direct", "refused", "invalid", "incr", "lost", "cancel", "timeout", "disabled",
                             "vanish", "gone"))
options = parser.parse_args()
connection = open_display(None)
require(connection, "cannot open private display")
try:
    Source(connection, options.window).offer(options)
    print(f"xdnd-peer: {options.mode} OK")
finally:
    close(connection)

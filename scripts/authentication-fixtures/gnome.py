"""The prompt of the real GNOME Shell for Client.lean, inside the throwaway container of `scripts/test-auth.sh --shell`
(review/PLAN.md §5, row 5c.live.prompt).

usage: gnome.py [--trace]        as root in the container, never anywhere else

Real: GNOME Shell with Mutter, without a screen. It is the compositor, the owner of org.gnome.Shell and the agent of polkit. Real too
are systemd-logind, and what real.py has: polkitd, its helper, PAM and the system bus.
STAND-INS: the file that describes the session of the user to logind, and the word `active` in the file of logind about the user.
Without systemd as the first process nobody else writes them.
The keys and the pointer come from the remote desktop interface of Mutter, so they go the way of a real keyboard inside the shell.

`strace` records the socket of the client, and `Wire` below reads every event of an input device out of it. So the record has
also what the driver would not tell the program.
"""

import ctypes as c
import glob
import os
import re
import secrets
import select
import socket
import string
import struct
import subprocess
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import real  # noqa: E402

db, mock, UID, USER, WORK = real.db, real.mock, real.UID, real.USER, real.WORK
RUN = f"/run/user/{UID}"
SESSION = f"unix:path={RUN}/bus"
DISPLAY = RUN + "/wayland-0"
SIZE = 1024, 768
SPOT = 160, 420  # In the window of the client, and beside the prompt.
V, X, C, J, ESC, BACKSPACE, ENTER, SHIFT = 47, 45, 46, 36, 1, 14, 28, 42
ROWS = {2: "1234567890", 16: "qwertyuiop", 30: "asdfghjkl", 44: "zxcvbnm"}
CODES = {letter: first + i for first, row in ROWS.items() for i, letter in enumerate(row)}


# --- The part of root.

def session(log):
    """A process that leads the session, as the login program would, and logind, which takes the session over from its file."""
    os.chmod(RUN, 0o700)
    lead = subprocess.Popen(["sleep", "infinity"], user=UID, group=UID)
    with open("/run/systemd/sessions/lgtk", "a") as out:
        out.write(f"LEADER={lead.pid}\nSCOPE=session-lgtk.scope\nSERVICE=lgtk\nREALTIME=1\nMONOTONIC=1\n")
    subprocess.Popen(["/usr/lib/systemd/systemd-logind"], stdout=log, stderr=log)
    # It takes its name first and then starts the units of the user. It answers only after that.
    def sessions():
        return subprocess.run(["dbus-send", "--system", "--print-reply", "--dest=org.freedesktop.login1", "/org/freedesktop/login1",
                               "org.freedesktop.login1.Manager.ListSessions"], capture_output=True, text=True).stdout
    deadline = time.monotonic() + 6
    while '"lgtk"' not in sessions():
        assert time.monotonic() < deadline, "logind did not take the session over"
        time.sleep(0.05)
    # Without systemd the units of the user do not start, and logind says `opening` for ever. polkit wants `active`.
    with open(f"/run/systemd/users/{UID}") as state:
        text = state.read()
    assert "STATE=opening" in text, text
    with open(f"/run/systemd/users/{UID}", "w") as state:
        state.write(text.replace("STATE=opening", "STATE=active"))


# --- The part of the user: calls to the shell.

class Desk:
    """A connection to the session bus. Mutter ends the remote desktop session when it goes."""

    def __init__(self):
        self.conn = db.connect(SESSION.encode(), None)
        db.check(self.conn, "session bus")
        db.exit_on_disconnect(self.conn, False)
        db.check(db.register(self.conn, None), "registration")
        # GNOME Shell makes pictures only for the owners of a few names.
        db.check(db.claim(self.conn, b"org.gnome.Screenshot", 4, None) == 1, "name of the screenshot program")

    def call(self, to, path, face, member, *values, quiet=False):
        msg = real.new_call(to.encode(), path.encode(), face.encode(), member.encode())
        it = db.Iter()
        db.writing(msg, it)
        for value in values:
            if value[0] == "d":
                db.check(db.append(it, ord("d"), c.byref(c.c_double(value[1]))), "append")
            else:
                real.put(it, *value)
        db.check(db.send(self.conn, msg, None), "send")
        db.flush(self.conn)
        serial = mock.get_serial(msg)
        db.drop(msg)
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            while answer := db.pop(self.conn):
                if real.reply_serial(answer) == serial and db.kind(answer) in (2, 3):
                    if db.kind(answer) == 3:
                        name = real.error_name(answer).decode()
                        assert quiet, (member, name, real.arguments(answer))
                        return None
                    return real.arguments(answer)
                db.drop(answer)
            db.check(db.poll(self.conn, 20), "bus")
        raise TimeoutError(member)

    def bus(self, member, *values, **how):
        return self.call("org.freedesktop.DBus", "/org/freedesktop/DBus", "org.freedesktop.DBus", member, *values, **how)

    def remote(self):
        [self.session] = self.call("org.gnome.Mutter.RemoteDesktop", "/org/gnome/Mutter/RemoteDesktop",
                                   "org.gnome.Mutter.RemoteDesktop", "CreateSession")
        self.hand("Start")

    def hand(self, member, *values):
        self.call("org.gnome.Mutter.RemoteDesktop", self.session, "org.gnome.Mutter.RemoteDesktop.Session", member, *values)

    def key(self, code):
        for down in (True, False):
            self.hand("NotifyKeyboardKeycode", ("u", code), ("b", down))
            time.sleep(0.02)

    def type(self, text, enter=True):
        for letter in text:
            if letter.isupper():
                self.hand("NotifyKeyboardKeycode", ("u", SHIFT), ("b", True))
            self.key(CODES[letter.lower()])
            if letter.isupper():
                self.hand("NotifyKeyboardKeycode", ("u", SHIFT), ("b", False))
        if enter:
            self.key(ENTER)

    def point(self):
        """Move the pointer into the window of the client, and press and release its button there."""
        # Over the right corner. The left one opens the overview.
        self.hand("NotifyPointerMotionRelative", ("d", 4000.0), ("d", -4000.0))
        self.hand("NotifyPointerMotionRelative", ("d", float(SPOT[0] - SIZE[0])), ("d", float(SPOT[1])))
        time.sleep(0.05)
        self.hand("NotifyPointerMotionRelative", ("d", 3.0), ("d", 3.0))
        time.sleep(0.05)
        for down in (True, False):
            self.hand("NotifyPointerButton", ("i", 0x110), ("b", down))
            time.sleep(0.02)

    def picture(self, name):
        done, path = self.call("org.gnome.Shell.Screenshot", "/org/gnome/Shell/Screenshot", "org.gnome.Shell.Screenshot",
                               "Screenshot", ("b", False), ("b", False), ("s", f"{WORK}/{name}.png"))
        assert done, "no picture"
        return path


# --- What came over the Wayland socket of the client.

INPUT = {"wl_pointer": "enter leave motion button axis frame axis_source axis_stop axis_discrete axis_value120 "
                       "axis_relative_direction".split(),
         "wl_keyboard": "keymap enter leave key modifiers repeat_info".split(),
         "wl_touch": "down up motion frame cancel shape orientation".split()}
# Requests that make an object which could bring input: interface and number of the request, and what it makes.
MAKES = {("wl_seat", 0): "wl_pointer", ("wl_seat", 1): "wl_keyboard", ("wl_seat", 2): "wl_touch",
         ("wl_data_device_manager", 1): "wl_data_device", ("zwp_text_input_manager_v3", 1): "zwp_text_input_v3",
         ("zwp_primary_selection_device_manager_v1", 1): "zwp_primary_selection_device_v1",
         ("zwp_pointer_gestures_v1", 0): "gesture", ("zwp_pointer_gestures_v1", 1): "gesture",
         ("zwp_relative_pointer_manager_v1", 1): "zwp_relative_pointer_v1"}
# These say that somebody uses a device, or what he typed. The others only say how the device is.
USE = {"wl_pointer", "wl_touch", "gesture", "zwp_relative_pointer_v1", "wl_data_device", "zwp_primary_selection_device_v1",
       "zwp_text_input_v3"}
CALL = re.compile(r'^(\d+\.\d+) (sendmsg|recvmsg|sendto)\((\d+)(?:<[^>]*>)?, .*\) = (\d+)')
BYTES = re.compile(r'(?:iov_base=|sendto\(\d+(?:<[^>]*>)?, )"((?:\\x[0-9a-f]{2})*)"')


class Wire:
    """Reads the record of `strace` from its beginning each time. `since` gives the events after a moment."""

    def __init__(self, stem):
        self.stem = stem

    def bytes(self):
        """Everything that the client sent and got over its sockets."""
        out = b""
        for path in glob.glob(self.stem + ".*"):
            with open(path) as text:
                out += b"".join(bytes.fromhex(part.replace("\\x", "")) for part in BYTES.findall(text.read()))
        return out

    def read(self):
        """All events of the devices as (time, interface, event, body), and how many events there were of any kind."""
        display = "wayland-0".encode().hex(" ").replace(" ", "\\x")
        [path] = [p for p in glob.glob(self.stem + ".*") if display in open(p).read()]
        with open(path) as text:
            lines = text.readlines()
        socket_fd, names, kinds, streams = None, {}, {}, {}
        events, count = [], 0
        for line in lines:
            if "connect(" in line and display in line:  # Each window has a connection of its own.
                socket_fd = line.split("connect(")[1].split(",")[0].split("<")[0]
                names, streams = {1: "wl_display"}, {True: b"", False: b""}
            m = CALL.match(line)
            if not m or m[3] != socket_fd:
                continue
            data = b"".join(bytes.fromhex(part.replace("\\x", "")) for part in BYTES.findall(line))[:int(m[4])]
            assert len(data) == int(m[4]), ("the record is cut", line[:200])
            ours = m[2] != "recvmsg"
            stream = streams[ours] + data
            while len(stream) >= 8:
                target, word = struct.unpack("<II", stream[:8])
                size, code = word >> 16, word & 0xffff
                if len(stream) < size:
                    break
                body, stream = stream[8:size], stream[size:]
                name = names.get(target)
                if ours:
                    if name == "wl_display" and code == 1:
                        names[struct.unpack("<I", body[:4])[0]] = "wl_registry"
                    elif name == "wl_registry":
                        long = struct.unpack("<I", body[4:8])[0]
                        names[struct.unpack("<I", body[-4:])[0]] = body[8:8 + long - 1].decode()
                    elif (name, code) in MAKES:
                        names[struct.unpack("<I", body[:4])[0]] = MAKES[name, code]
                    kinds[name] = True
                else:
                    count += 1
                    if name in USE or name == "wl_keyboard":
                        known = INPUT.get(name, ())
                        events.append((float(m[1]), name, known[code] if code < len(known) else str(code), body))
            streams[ours] = stream
        assert "wl_seat" in kinds, "the record has no seat"
        return events, count

    def since(self, begin):
        time.sleep(0.15)
        return [(name, event, body) for at, name, event, body in self.read()[0] if at >= begin]


def brief(events):
    """The events in one line. A key is named by its number."""
    out = []
    for name, event, body in events:
        word = f"{name[3:] if name.startswith('wl_') else name}.{event}"
        if (name, event) == ("wl_keyboard", "key"):
            word += " %d %s" % (struct.unpack("<IIII", body)[2], "down" if body[-4] else "up")
        if (name, event) == ("wl_pointer", "button"):
            word += " %s" % ("down" if body[-4] else "up")
        if (name, event) == ("wl_keyboard", "enter"):
            word += " with %d keys held" % (struct.unpack("<I", body[8:12])[0] // 4)
        out.append(word)
    return ", ".join(out) or "nothing"


# --- The client and the cases.

class Client:
    def __init__(self, given):
        self.trace = WORK + "/trace"
        self.proc = subprocess.Popen(
            ["strace", "-ff", "-ttt", "-xx", "-s", "1000000", "-e", "trace=connect,sendmsg,recvmsg,sendto", "-e", "signal=none",
             "-o", self.trace, "/client", DISPLAY, "long", "-", "open", "long", "-", "open", "long", "-", "shell", "short", "-", "shell",
             "long", "-", "shell"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=open(WORK + "/errors", "wb"))
        self.proc.stdin.write(given)
        self.proc.stdin.close()
        self.rest, self.all, self.heard = b"", b"", []
        self.wire = Wire(self.trace)

    @property
    def pid(self):
        with open(f"/proc/{self.proc.pid}/task/{self.proc.pid}/children") as text:
            return int(text.read().split()[0])

    def line(self, seconds):
        deadline = time.monotonic() + seconds
        while b"\n" not in self.rest:
            left = deadline - time.monotonic()
            if left <= 0 or not select.select([self.proc.stdout], [], [], left)[0]:
                return None
            part = os.read(self.proc.stdout.fileno(), 4096)
            assert part, ("the client has ended", self.all, open(WORK + "/errors").read())
            self.rest += part
            self.all += part
        line, self.rest = self.rest.split(b"\n", 1)
        return line.decode()

    def until(self, wanted, seconds=10):
        """The next line that is no event. The events before it go to `heard`."""
        deadline = time.monotonic() + seconds
        while (line := self.line(deadline - time.monotonic())) is not None:
            if not line.startswith("event "):
                assert line == wanted, (line, wanted, self.heard)
                return
            self.heard.append(line[6:])
        raise TimeoutError((wanted, self.heard))

    def events(self, seconds=0.2):
        """What the program heard until now. An outcome here is a mistake."""
        while (line := self.line(seconds)) is not None:
            assert line.startswith("event "), ("not yet", line)
            self.heard.append(line[6:])
        out, self.heard = self.heard, []
        return out

    def line_all(self):
        out = ["event " + x for x in self.heard]
        self.heard = []
        while (line := self.line(0.2)) is not None:
            out.append(line)
        return out


def number_of(desk, name):
    [pid] = desk.bus("GetConnectionUnixProcessID", ("s", name))
    return pid


def user(control, password, trace):
    os.environ.update({"HOME": WORK, "USER": USER, "XDG_RUNTIME_DIR": RUN, "XDG_SESSION_TYPE": "wayland", "XDG_CURRENT_DESKTOP": "GNOME",
                       "XDG_SESSION_ID": "lgtk", "DBUS_SESSION_BUS_ADDRESS": SESSION, "GSETTINGS_BACKEND": "memory"})
    os.chdir(WORK)
    log = open(WORK + "/shell", "wb")
    subprocess.Popen(["dbus-daemon", "--session", "--nofork", "--address=" + SESSION], stdout=log, stderr=log)
    while not os.path.exists(RUN + "/bus"):
        time.sleep(0.02)
    shell = subprocess.Popen(["gnome-shell", "--headless", "--no-x11", "--virtual-monitor", "%dx%d" % SIZE, "--wayland-display",
                              "wayland-0"], stdout=log, stderr=log)
    deadline = time.monotonic() + 30
    while b"GNOME Shell started" not in (text := open(WORK + "/shell", "rb").read()):
        assert shell.poll() is None and time.monotonic() < deadline, text.decode(errors="replace")
        time.sleep(0.1)
    try:
        cases(control, password, trace, shell)
    except BaseException:
        print(open(WORK + "/shell", errors="replace").read(), flush=True)
        raise
    finally:
        shell.kill()


def cases(control, password, trace, shell):
    desk = Desk()
    _, said = real.record(control, trace)

    # Who listens, and who has the name.
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as probe:
        probe.connect(DISPLAY)
        peer = struct.unpack("iII", probe.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12))[0]
    owner = number_of(desk, "org.gnome.Shell")
    print(f"gnome: the Wayland socket belongs to process {peer}, org.gnome.Shell to {owner}, and GNOME Shell is {shell.pid}", flush=True)
    assert peer == owner == shell.pid, "the check of the compositor would say no"

    desk.remote()
    # It starts with its overview, which has the keyboard.
    desk.call("org.gnome.Shell", "/org/gnome/Shell", "org.freedesktop.DBus.Properties", "Set", ("s", "org.gnome.Shell"),
              ("s", "OverviewActive"), ("v", [("b", False, None)], b"b"))
    # The seat gets its keyboard and its pointer with their first event.
    desk.key(SHIFT)
    desk.point()
    time.sleep(1)
    letters = string.ascii_letters + string.digits
    one, two, three = ("".join(secrets.choice(letters) for _ in range(32)) for _ in range(3))
    plants = {one: "plain", two: "plain, UTF-16LE", three: "first half, backwards"}
    given = one.encode() + b"\0" + two.encode("utf-16-le") + b"\0" + three[:16][::-1].encode() + b"\0"
    client = Client(given)
    time.sleep(2)
    desk.picture("window")

    def clean(when):
        found, size = real.scan(client.pid, [password, *plants])
        assert not found[password], (when, "the client holds the password", found[password])
        for plant, form in plants.items():
            assert form in found[plant], (when, "the control was not found", form, found[plant])
        print(f"canary: {when}: not in {size / (1 << 20):.0f} MiB, all pages of the client. The {len(plants)} controls are found OK",
              flush=True)

    def control_key(when, free=True):
        """The window hears a key and a press of the pointer. Without this, silence would say nothing.
        `free`: a press of the pointer before it, because after a prompt the program gets no keys until then."""
        if free:
            desk.point()
            time.sleep(0.2)
        client.events()
        begin = time.time()
        desk.key(J)
        desk.point()
        wire, program = client.wire.since(begin), client.events()
        assert [f"key {J} down", f"key {J} up"] == [x for x in program if x.startswith("key")], (when, program)
        text = brief(wire)
        assert f"keyboard.key {J} down" in text and "pointer.button down" in text and "pointer.motion" in text, (when, text)
        print(f"input: control {when}: {text}", flush=True)

    def helper():
        """Whether polkit's helper waits for a password. It lives as long as the shell shows the prompt."""
        found = False
        for path in glob.glob("/proc/[0-9]*/comm"):
            try:
                with open(path) as text:
                    found = found or text.read().strip() == "polkit-agent-he"
            except (FileNotFoundError, ProcessLookupError):
                pass
        return found

    def wait(wanted, seconds=8):
        deadline = time.monotonic() + seconds
        while helper() != wanted:
            assert time.monotonic() < deadline, ("the prompt", wanted, client.events())
            time.sleep(0.02)

    def ask(key):
        """Press the key, and wait until the prompt is there. Gives the moment from which the client must hear nothing."""
        desk.point()
        time.sleep(0.2)
        client.events()
        begin = time.time()
        desk.key(key)
        wait(True)
        time.sleep(0.7)
        wire = brief(client.wire.since(begin))
        assert wire.endswith("keyboard.leave") and wire.count("down") == 1, ("the prompt did not take the keyboard", wire)
        assert client.events()[-1] == "focus false"
        return time.time()

    def isolated(begin, what):
        """From the moment on: nothing at all until the shell gives the keyboard back, and no key pressed even then."""
        wire = client.wire.since(begin)
        assert wire[:1] and wire[0][:2] == ("wl_keyboard", "enter"), (what, brief(wire))
        text = brief(wire)
        assert " down" not in text and "motion" not in text, (what, text)
        print(f"input: {what}: nothing until the prompt was gone, then: {text}", flush=True)
        # The window has the keyboard again, and the program still gets no key. `ask` begins with a press of the pointer.
        begin = time.time()
        desk.key(J)
        assert f"keyboard.key {J} down" in brief(client.wire.since(begin)), what
        assert not [x for x in client.events() if x.startswith("key")], what

    FIRST, DENIED = real.FIRST, real.DENIED
    YES, CLOSED = ("answer", True, False, {}), ("answer", False, False, {"polkit.dismissed": "true"})

    def case(what, outcome, act, *answers):
        begin = ask(V)
        act()
        client.until(outcome)
        wait(False)
        isolated(begin, what)
        said(FIRST + [("ask", 1, "n"), *answers], what)
        print(f"gnome: {what}: {outcome}", flush=True)

    # The prompt goes away while the user types. The shell then gives the keyboard back, and the wire has the rest of the
    # letters: that is the control in each run. `Limits.promptQuiet` decides whether the program gets them.
    text = "qwertyuiopasdfghjkl" * 4

    def types():
        begin = time.time()
        for letter in text:
            desk.key(CODES[letter])
            time.sleep(0.03)
        time.sleep(0.3)
        downs = [struct.unpack("<IIII", body)[2] for name, event, body in client.wire.since(begin)
                 if (name, event) == ("wl_keyboard", "key") and body[-4]]
        assert 0 < len(downs) < len(text) and downs == [CODES[x] for x in text[-len(downs):]], downs
        return downs

    def keys(lines):
        return [x.removeprefix("event ") for x in lines if x.startswith("event key")]

    def typed(key, outcome, what, open_=False):
        """Ask, and type until after the end of the prompt."""
        ask(key)
        downs = types()
        lines = client.line_all()
        assert [x for x in lines if not x.startswith("event ")] == [outcome], (what, lines)
        got = keys(lines)
        if open_:
            assert [f"key {code} down" for code in downs[1:]] == [x for x in got if x.endswith("down")][-len(downs) + 1:], (what, got)
        else:
            assert not got, (what, got)
        print(f"typing: {what}: of {len(text)} letters the last {len(downs)} reach the window, and the program sees "
              f"{sum(x.endswith('down') for x in got)}", flush=True)
        said(FIRST + [("ask", 1, "n"), ("cancel", "n"), DENIED], what)

    def next_window():
        client.until("end, refused 0, code 0; ")
        time.sleep(1.5)

    def new_run(what, open_=False):
        """The window closes while the user types, and the program opens the next one with a new run of the driver."""
        ask(C)
        downs = types()
        lines = client.line_all()
        assert "end, refused 0, code 0; " in lines, lines
        got = keys(lines)
        seen = sum(x.endswith("down") for x in got)
        assert seen >= len(downs) - 1 if open_ else not got, (what, got)
        print(f"typing: {what}: of {len(text)} letters {len(downs)} reach the next window, and the program sees {seen}", flush=True)
        said(FIRST + [("ask", 1, "n"), ("cancel", "n"), DENIED], what)

    control_key("in the first window")
    typed(X, "cancelled", "CONTROL, a quiet time of one nanosecond, withdrawn by the program", open_=True)
    new_run("CONTROL, a quiet time of one nanosecond, the window closes and a new run opens another", open_=True)
    ask(C)
    next_window()
    said(FIRST + [("ask", 1, "n"), ("cancel", "n"), DENIED], "closed")

    control_key("after the closed window")
    typed(X, "cancelled", "withdrawn by the program")
    desk.key(J)
    assert not client.events(1.2), "too early"
    desk.key(J)
    time.sleep(2.4)
    control_key("after waiting, without the pointer", free=False)
    new_run("the window closes and a new run opens another")
    desk.key(J)
    time.sleep(2.4)
    assert not keys(client.line_all()), "too early in the new run"
    control_key("in the new run after waiting, without the pointer", free=False)

    typed(V, "expired", "after the deadline of two seconds")
    control_key("after a press of the pointer")
    ask(C)
    client.until("expired")
    next_window()
    said(FIRST + [("ask", 1, "n"), ("cancel", "n"), DENIED], "closed after the deadline")

    client.events()
    desk.key(J)
    assert not keys(client.line_all()), "the run before closed its window in that time"
    control_key("before the prompt, after a press of the pointer in the new run")

    def right():
        begin = time.time()
        desk.key(J)
        desk.point()
        wire = client.wire.since(begin)
        assert not wire, ("input while the prompt was open", brief(wire))
        desk.key(BACKSPACE)
        print("input: prompt open, the same key and pointer as in the control: nothing", flush=True)
        desk.type(password, enter=False)
        desk.picture("prompt")
        clean("the password is in the prompt")
        desk.key(ENTER)
    case("the right password", "success", right, YES)
    clean("after the success")

    def again(end):
        def act():
            desk.type(password[::-1].swapcase())
            # The shell starts the question again by itself. The program does not hear about it.
            assert not client.events(3), "the program heard about the wrong password"
            assert helper(), "the shell did not ask again"
            desk.picture("wrong")
            end()
        return act
    case("a wrong password, then the right one in the same prompt", "success", again(lambda: desk.type(password)), YES)
    case("a wrong password, then Escape", "cancelled", again(lambda: desk.key(ESC)), CLOSED)
    case("Escape", "cancelled", lambda: desk.key(ESC), CLOSED)

    begin = ask(X)
    client.until("cancelled")
    wait(False)
    isolated(begin, "withdrawn by the program")
    said(FIRST + [("ask", 1, "n"), ("cancel", "n"), DENIED], "withdrawn")

    control_key("after the prompts")
    begin = ask(C)
    desk.type(password, enter=False)
    clean("at the end, the password is in the prompt")
    client.until("end, refused 0, code 0; ")
    client.until(f"kept {len(given)}")
    assert client.proc.wait(timeout=6) == 0
    wait(False)
    wire = client.wire.since(begin)
    assert not wire, ("the window closes", brief(wire))
    said(FIRST + [("ask", 1, "n"), ("cancel", "n"), DENIED], "closed")
    print("gnome: the window closes while the prompt is open: the prompt goes away, and the client got nothing", flush=True)
    assert not real.search(client.all, password) and not real.search(client.wire.bytes(), password)
    with open(WORK + "/errors") as errors:
        assert not (text := errors.read()), text


if __name__ == "__main__":
    sys.exit(real.root("--trace" in sys.argv[1:], False, sys.modules["__main__"]))

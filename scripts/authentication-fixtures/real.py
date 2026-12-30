"""The real polkit for Client.lean, inside the throwaway container of scripts/test-auth.sh (review/PLAN.md §5, 5c.live).

usage: real.py [--trace] [--outside]        as root in the container, never anywhere else

--trace prints what was said on the bus, one answer of each kind as bytes, and the log of the services.
--outside is one request of a program that is not in an active login session.

Real: polkitd, its helper, PAM, the system bus, `pkttyagent`, the user `canary` with a password made for this run.
STAND-INS: this program is the compositor and owns org.gnome.Shell, and three files play logind, so the user has an active
session. No GNOME Shell runs. The agent that dismisses is `Dismisser` below. So nothing here is about the prompt of GNOME.
"""

import ctypes as c
import importlib.util
import os
import pty
import re
import secrets
import select
import signal
import socket
import string
import subprocess
import sys
import termios
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("mock_peer", os.path.join(HERE, "peer.py"))
mock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mock)
db, wl = mock.db, mock.wl

SYSTEM = "/run/dbus/system_bus_socket"
KEYS = (b"xkb_keymap { xkb_keycodes { <AB04>=55; <AB05>=56; <AB06>=57; <AB07>=58; }; xkb_symbols { "
        b"key <AB04> {[v,V]}; key <AB05> {[b,B]}; key <AB06> {[n,N]}; key <AB07> {[m,M]}; }; };\0")
USER, UID = "canary", 1000
ACTION = mock.ACTION
LOG = "/tmp/root"
WORK = "/tmp/user"
POLICY = "/usr/share/polkit-1/actions/"
VARIANT = """<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE policyconfig PUBLIC "-//freedesktop//DTD PolicyKit Policy Configuration 1.0//EN"
  "http://www.freedesktop.org/standards/PolicyKit/1/policyconfig.dtd">
<policyconfig>
  <action id="org.example.app.free">
    <description>Asks nobody</description>
    <message>Nobody sees this</message>
    <defaults><allow_any>yes</allow_any><allow_inactive>yes</allow_inactive><allow_active>yes</allow_active></defaults>
  </action>
</policyconfig>
"""


# --- The part of root: services, and the password on its way to the part of the user.

def service_polkit(log):
    proc = subprocess.Popen(["/usr/lib/polkit-1/polkitd"], stdout=log, stderr=log, stdin=subprocess.DEVNULL)
    subprocess.run(["dbus-send", "--system", "--print-reply", "--dest=org.freedesktop.DBus", "/org/freedesktop/DBus",
                    "org.freedesktop.DBus.ListNames"], check=True, stdout=subprocess.DEVNULL)
    return proc


def login_session():
    """What systemd-logind would write for an active session on seat0. The scope is from `docker --cgroup-parent`."""
    for kind, name, text in [("users", str(UID), f"NAME={USER}\nSTATE=active\nDISPLAY=lgtk\nSESSIONS=lgtk\nSEATS=seat0\n"),
                             ("sessions", "lgtk", f"UID={UID}\nUSER={USER}\nACTIVE=1\nIS_DISPLAY=1\nSTATE=active\nREMOTE=0\n"
                              "TYPE=wayland\nCLASS=user\nSEAT=seat0\n"),
                             ("seats", "seat0", f"IS_SEAT0=1\nACTIVE=lgtk\nACTIVE_UID={UID}\nSESSIONS=lgtk\nUIDS={UID}\n")]:
        os.makedirs(f"/run/systemd/{kind}", exist_ok=True)
        with open(f"/run/systemd/{kind}/{name}", "w") as out:
            out.write(text)
    os.makedirs("/run/systemd/machines", exist_ok=True)


def root(trace, outside, desktop=None):
    """`desktop` is gnome.py: its session and its part of the user come in place of the ones here."""
    assert os.getuid() == 0 and os.path.exists("/.dockerenv"), "only in the container"
    for path in (LOG, WORK, "/run/dbus", f"/run/user/{UID}"):
        os.makedirs(path, exist_ok=True)
    os.chmod(LOG, 0o700)
    subprocess.run(["useradd", "-M", "-u", str(UID), USER], check=True)
    os.chown(WORK, UID, UID)
    os.chown(f"/run/user/{UID}", UID, UID)
    password = "".join(secrets.choice(string.ascii_letters + string.digits) for _ in range(32))
    subprocess.run(["chpasswd"], input=f"{USER}:{password}\n".encode(), check=True)
    if not outside:
        login_session()
    with open("/example.policy") as example, open(POLICY + "org.example.app.policy", "w") as out:
        out.write(example.read())
    with open(POLICY + "org.example.free.policy", "w") as out:
        out.write(VARIANT)
    log = open(LOG + "/services", "wb")
    bus = subprocess.Popen(["dbus-daemon", "--system", "--nofork", "--nopidfile"], stdout=log, stderr=log)
    while not os.path.exists(SYSTEM):
        assert bus.poll() is None, open(LOG + "/services").read()
        time.sleep(0.02)
    wire = open(LOG + "/wire", "wb")
    monitor = subprocess.Popen(["dbus-monitor", "--system", "--binary"], stdout=wire, stderr=log)
    if desktop:
        desktop.session(log)
    polkit = service_polkit(log)
    ours, theirs = socket.socketpair()
    pid = os.fork()
    if not pid:
        code = 1
        try:
            ours.close()
            os.initgroups(USER, UID)
            os.setgid(UID)
            os.setuid(UID)
            os.environ.clear()
            os.environ["PATH"] = "/usr/bin:/bin"
            os.environ["LANG"] = "C.UTF-8"
            password = theirs.makefile("r").readline().strip()
            if desktop:
                desktop.user(theirs, password, trace)
            else:
                user(theirs, password, trace, outside)
            code = 0
        except BaseException:  # The report, and then the end of this process only.
            import traceback
            traceback.print_exc()
        finally:
            sys.stdout.flush()
            os._exit(code)
    theirs.close()
    ours.sendall(password.encode() + b"\n")
    while order := ours.recv(1):
        if order == b"x":
            polkit.terminate()
            polkit.wait()
        elif order == b"s":
            polkit = service_polkit(log)
        elif order == b"w":  # What went over the bus so far.
            time.sleep(0.2)
            with open(LOG + "/wire", "rb") as text:
                data = text.read()
            ours.sendall(len(data).to_bytes(8, "big") + data)
            continue
        ours.sendall(b".")
    code = os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])
    monitor.terminate()
    monitor.wait()
    log.flush()
    count, controls = 0, 0
    # Also what nobody thought of: every file that this container has written.
    for top in ("/tmp", "/run", "/var", "/etc", "/home", "/root"):
        for place, _, names in os.walk(top):
            for path in (os.path.join(place, name) for name in names):
                if os.path.isfile(path) and not os.path.islink(path):
                    with open(path, "rb") as text:
                        data = text.read()
                    assert not search(data, password), (path, "holds the password")
                    count += 1
                    controls += ACTION.encode() in data
    assert code or controls, "the search does not see the record of the bus"
    if trace:
        with open(LOG + "/services", errors="replace") as text:
            print("--- services\n" + text.read())
    if not code:
        print(f"the password is in none of {count} files: the logs of the services, the record of the system bus and the output "
              "of the program among them OK")
    return code


# --- The search for the password.

def forms(text):
    half = len(text) // 2
    parts = {"plain": text, "first half": text[:half], "second half": text[half:]}
    parts |= {name + ", backwards": part[::-1] for name, part in parts.items()}
    return ({name: part.encode() for name, part in parts.items()}
            | {name + ", UTF-16LE": part.encode("utf-16-le") for name, part in parts.items()}
            | {name + ", UTF-16BE": part.encode("utf-16-be") for name, part in parts.items()}
            | {name + ", UTF-32LE": part.encode("utf-32-le") for name, part in parts.items()})


def search(data, text):
    return {name for name, form in forms(text).items() if form in data}


def resident(pagemap, at, last):
    """The parts of a region that have a page. The others were never written, or are still only in their file."""
    page = os.sysconf("SC_PAGESIZE")
    pagemap.seek(at // page * 8)
    entries = memoryview(pagemap.read((last - at) // page * 8)).cast("Q")
    begin = None
    for i, entry in enumerate(entries):
        if entry >> 62:  # Present, or in the swap.
            begin = i if begin is None else begin
        elif begin is not None:
            yield at + begin * page, at + i * page
            begin = None
    if begin is not None:
        yield at + begin * page, last


def scan(pid, texts):
    """Every page that a process has, for each text. Gives the forms that were found, and how much was read."""
    found, size, room = {t: set() for t in texts}, 0, 16 << 20
    with open(f"/proc/{pid}/maps") as maps, open(f"/proc/{pid}/mem", "rb", 0) as memory, \
            open(f"/proc/{pid}/pagemap", "rb", 0) as pagemap:
        for line in maps:
            span, mode, *_, = line.split()
            if mode[0] != "r" or "[vvar" in line:
                continue
            for at, last in resident(pagemap, *(int(x, 16) for x in span.split("-"))):
                tail = b""
                while at < last:
                    memory.seek(at)
                    part = memory.read(min(room, last - at))
                    assert part, ("unreadable", line)
                    at += len(part)
                    size += len(part)
                    for text in texts:
                        found[text] |= search(tail + part, text)
                    tail = part[-256:]
    return found, size


# --- The part of the user.

class Terminal:
    """`pkttyagent` for one process, on a terminal of its own."""

    def __init__(self, target):
        ready, told = os.pipe()
        os.set_inheritable(told, True)
        self.pid, self.fd = pty.fork()
        if not self.pid:
            os.execv("/usr/bin/pkttyagent", ["pkttyagent", "--process", str(target), "--notify-fd", str(told)])
        os.close(told)
        self.seen = b""
        assert select.select([ready], [], [], 6)[0], "the agent did not register"
        os.read(ready, 1)
        os.close(ready)

    def until(self, text, seconds=8):
        deadline = time.monotonic() + seconds
        while text not in self.seen:
            assert select.select([self.fd], [], [], max(0, deadline - time.monotonic()))[0], (text, self.seen)
            try:
                part = os.read(self.fd, 4096)
            except OSError:
                part = b""
            assert part, ("the agent has ended", self.seen)
            self.seen += part
        before, self.seen = self.seen.split(text, 1)
        return before + text

    def type(self, text):
        # It turns the echo off after its prompt, and throws away what was typed before that.
        deadline = time.monotonic() + 6
        while termios.tcgetattr(self.fd)[3] & termios.ECHO:
            assert time.monotonic() < deadline, "the agent does not hide the password"
            time.sleep(0.005)
        os.write(self.fd, text.encode() + b"\n")

    def end(self):
        os.kill(self.pid, signal.SIGTERM)
        os.waitpid(self.pid, 0)
        os.close(self.fd)


def put(it, tag, value, inner=None):
    """`put` of the mock, and numbers of 64 bits."""
    if tag == "t":
        return db.check(db.append(it, ord("t"), c.byref(c.c_uint64(value))), "append")
    if tag not in "aerv":
        return mock.put(it, tag, value)
    box = db.Iter()
    db.check(db.start_array(it, ord(tag), inner, box), "container")
    for kind, content, sub in value:
        put(box, kind, content, sub)
    db.check(db.end_array(it, box), "container end")


class Dismisser:
    """An agent of this test. It says what an agent says when the user closes the prompt."""

    def __init__(self, target):
        self.conn = db.connect(b"unix:path=" + SYSTEM.encode(), None)
        db.check(self.conn, "system bus")
        db.exit_on_disconnect(self.conn, False)
        db.check(db.register(self.conn, None), "registration")
        with open(f"/proc/{target}/stat") as stat:
            start = int(stat.read().rsplit(")", 1)[1].split()[19])
        call = new_call(mock.POLKIT, mock.AUTHORITY, mock.FACE, b"RegisterAuthenticationAgent")
        it = db.Iter()
        db.writing(call, it)
        entries = [("e", [("s", key, None), ("v", [(tag, value, None)], tag.encode())], None)
                   for key, tag, value in (("pid", "u", target), ("start-time", "t", start), ("uid", "i", UID))]
        put(it, "r", [("s", "unix-process", None), ("a", entries, b"{sv}")])
        put(it, "s", "C")
        put(it, "s", "/org/example/Agent")
        db.emit(self.conn, call)
        assert db.kind(self.next()) == 2, "the agent was refused"

    def next(self):
        deadline = time.monotonic() + 6
        while time.monotonic() < deadline:
            while msg := db.pop(self.conn):
                if db.kind(msg) != 4:
                    return msg
            db.check(db.poll(self.conn, 20), "bus")
        raise TimeoutError("nothing for the agent")

    def dismiss(self):
        msg = self.next()
        assert db.member(msg) == b"BeginAuthentication", db.member(msg)
        db.emit(self.conn, db.fail(msg, b"org.freedesktop.PolicyKit1.Error.Cancelled", b"closed"))

    def end(self):
        db.close(self.conn)
        db.release(self.conn)


new_call = db.bind("message_new_method_call", c.c_void_p, c.c_char_p, c.c_char_p, c.c_char_p, c.c_char_p)
_put = mock.put


def put_int(it, tag, value, inner=None):
    if tag == "i":
        return db.check(db.append(it, ord("i"), c.byref(c.c_int32(value))), "append")
    return _put(it, tag, value, inner)


mock.put = put_int


# --- What was said on the system bus, as `dbus-monitor` recorded it.

demarshal = db.bind("message_demarshal", c.c_void_p, c.c_char_p, c.c_int, c.c_void_p)
reply_serial = db.bind("message_get_reply_serial", c.c_uint32, c.c_void_p)
error_name = db.bind("message_get_error_name", c.c_char_p, c.c_void_p)


def talk(data):
    """The messages between a client and polkit about its questions, the oldest first."""
    at, asked, said = 0, {}, []
    while at < len(data):
        assert data[at:at + 1] == b"l", "a message of this machine"
        size = 16 + (int.from_bytes(data[at + 12:at + 16], "little") + 7) // 8 * 8 + int.from_bytes(data[at + 4:at + 8], "little")
        raw, at = data[at:at + size], at + size
        msg = demarshal(raw, len(raw), None)
        if not msg:  # libdbus wants the descriptors too, which the record does not have.
            assert b"\x09\x01u\0" in raw, "the record is cut"
            continue
        kind, name = db.kind(msg), db.member(msg)
        if kind == 1 and name in (b"CheckAuthorization", b"CancelCheckAuthorization"):
            if name == b"CheckAuthorization" and b"org.example.app." not in raw:
                db.drop(msg)  # GNOME Shell asks for itself.
                continue
            values = arguments(msg)
            # The bus refuses a cancellation when polkitd has just gone. Nobody waits for the answer.
            if name == b"CheckAuthorization":
                asked[db.sender(msg), mock.get_serial(msg)] = db.destination(msg)
            said.append(("ask", values[3], values[4]) if name[:2] == b"Ch" else ("cancel", values[0]))
        elif kind in (2, 3) and (db.destination(msg), reply_serial(msg)) in asked:
            by = db.sender(msg)
            assert by in (asked[db.destination(msg), reply_serial(msg)], b"org.freedesktop.DBus"), "an answer of somebody else"
            if kind == 3:
                said.append(("error" if by[:1] == b":" else "error of the bus", error_name(msg).decode()))
            else:
                assert db.signature(msg) == b"(bba{ss})", db.signature(msg)
                [(yes, more, details)] = arguments(msg)
                said.append(("answer", yes, more, dict(details)))
                RAW[str(said[-1])] = raw
        db.drop(msg)
    return said


RAW = {}


def arguments(msg):
    it, values = db.Iter(), []
    if db.begin(msg, it):
        values.append(db.read(it))
        while db.next_arg(it):
            values.append(db.read(it))
    return values


FIRST = [("ask", 0, ""), ("answer", False, True, {})]
DENIED = ("answer", False, False, {})


# What the host learns in the long run, one for each `unavailable`.
WHY = ("no agent", "already authorized", "error org.freedesktop.PolicyKit1.Error.Failed", "interrupted",
       "service: no polkit")


def record(control, trace):
    """How the part of the user tells root to do something, and what was said on the system bus."""
    def order(what):
        control.sendall(what)
        assert control.recv(1) == b"."

    def wire():
        control.sendall(b"w")
        head = b""
        while len(head) < 8:
            head += control.recv(8 - len(head))
        size, data = int.from_bytes(head, "big"), b""
        while len(data) < size:
            data += control.recv(min(1 << 16, size - len(data)))
        return data

    mark = len(wire())

    def said(expected, what):
        """What the client and polkit said since the last call. A number in place of `n`."""
        nonlocal mark
        data = wire()
        lines, mark = talk(data[mark:]), len(data)
        numbers = {x[-1] for x in lines if x[0] == "cancel" or x[0] == "ask" and x[1]}
        assert len(numbers) <= 1, (what, lines)
        plain = [x[:-1] + ("n",) if x[0] in ("ask", "cancel") and x[-1] in numbers else x for x in lines]
        if trace:
            print("   ", *lines, sep="\n    ")
        # The end of polkitd and our cancellation cross.
        if any(x[0] == "error of the bus" for x in expected):
            plain.sort(key=lambda x: x[0] == "cancel")
        assert plain == expected, (what, plain)

    return order, said


def cases(control, password, trace, c_, conn, proc, plants, short, outside):
    pid = proc.pid

    order, said = record(control, trace)

    def case(what, outcome, act, expected, key=47):
        begin = time.monotonic()
        c_.key(key)
        if act:
            act()
        line = c_.line()
        took = time.monotonic() - begin
        assert line == outcome, (what, line)
        said(expected, what)
        print(f"polkit: {what}: {line} ({took:.2f} s)", flush=True)
        c_.key(48)  # Dropped, after every outcome. `free` is the control.
        c_.silent(0.05)
        c_.free()

    def prompt(last, *more):
        return FIRST + [("ask", 1, "n"), last, *more]

    if outside:
        # The example has `allow_any` = no. An agent makes no difference.
        case("no active login session", "refused", None, [("ask", 0, ""), DENIED])
        return
    if short:
        agent = Terminal(pid)
        case("nobody types for two seconds", "expired", lambda: agent.until(b"Password: "),
             prompt(("cancel", "n"), DENIED))
        c_.silent(0.3)  # The late answer brings nothing.
        agent.end()
        return

    CHALLENGE = ("answer", False, True, {})
    case("no agent", "unavailable", None, prompt(CHALLENGE))
    case("an action that asks nobody", "unavailable", None, [("ask", 0, ""), ("answer", True, False, {})], key=49)
    case("an action that is not installed", "unavailable", None,
         [("ask", 0, ""), ("error", "org.freedesktop.PolicyKit1.Error.Failed")], key=50)

    agent = Terminal(pid)

    def clean(when):
        found, size = scan(pid, [password, *plants])
        assert not found[password], (when, "the client holds the password", found[password])
        for plant, form in plants.items():
            assert form in found[plant], (when, "the control was not found", form, found[plant])
        for name in ("environ", "cmdline"):
            with open(f"/proc/{pid}/{name}", "rb") as text:
                assert not search(text.read(), password), name
        print(f"canary: {when}: not in {size / (1 << 20):.0f} MiB, all pages of the client. The {len(plants)} controls "
              "are found there OK")

    def types(text, look=False):
        def act():
            agent.until(b"Password: ")
            if look:
                clean("while the prompt is open")
            agent.type(text)
        return act

    case("the right password", "success", types(password, True), prompt(("answer", True, False, {})))
    clean("after the success")
    case("a wrong password", "refused", types(password[::-1].swapcase()), prompt(DENIED))
    case("the right password after that", "success", types(password), prompt(("answer", True, False, {})))

    c_.key(47)
    agent.until(b"Password: ")
    c_.click()
    assert sorted((c_.line(), c_.line(), c_.line())) == ["cancelled", "key", "key"]
    c_.free()
    said(prompt(("cancel", "n"), DENIED), "withdrawn")
    c_.silent(0.3)
    print("polkit: withdrawn by the program: cancelled")
    # pkttyagent does not stop its question when polkit takes it away. A new one does it properly.
    agent.end()
    time.sleep(0.2)
    agent = Terminal(pid)
    case("the next request after that", "success", types(password), prompt(("answer", True, False, {})))

    def stops():
        agent.until(b"Password: ")
        order(b"x")
    case("polkitd ends while the prompt is open", "unavailable", stops,
         prompt(("error of the bus", "org.freedesktop.DBus.Error.NoReply"), ("cancel", "n")))
    case("there is no polkitd", "unavailable", None, [])
    agent.end()
    order(b"s")
    time.sleep(0.5)
    agent = Terminal(pid)
    case("polkitd is back", "success", types(password), prompt(("answer", True, False, {})))

    def dies():
        agent.until(b"Password: ")
        agent.end()
    case("the agent ends while the prompt is open", "refused", dies, prompt(DENIED))
    agent = Dismisser(pid)
    case("dismissed", "cancelled", agent.dismiss, prompt(("answer", False, False, {"polkit.dismissed": "true"})))
    agent.end()

    # The window closes while the prompt is open. The last look, before the program ends.
    agent = Terminal(pid)
    c_.key(47)
    agent.until(b"Password: ")
    clean("at the end")
    mock.end(c_, conn)
    said(prompt(("cancel", "n"), DENIED), "closed")
    print("polkit: the window closes while the prompt is open: the prompt is cancelled")
    agent.end()
    if trace:
        for verdict, raw in RAW.items():
            print("bytes of", verdict, raw.hex())


def user(control, password, trace, outside):
    session = subprocess.Popen(["dbus-daemon", "--config-file=" + mock.CONFIG, f"--address=unix:path=/run/user/{UID}/bus",
                                "--nofork", "--print-address=1"], stdout=subprocess.PIPE)
    assert session.stdout.readline()
    shell = db.connect(f"unix:path=/run/user/{UID}/bus".encode(), None)
    db.check(db.register(shell, None) and db.claim(shell, mock.SHELL, 4, None) == 1, "name of the shell")
    letters = string.ascii_letters + string.digits
    one, two, three = ("".join(secrets.choice(letters) for _ in range(32)) for _ in range(3))
    # Three controls, which the client has to hold: as it is, wide, and its halves backwards.
    plants = {one: "plain", two: "plain, UTF-16LE", three: "first half, backwards"}
    given = one.encode() + b"\0" + two.encode("utf-16-le") + b"\0" + three[:16][::-1].encode() + b"\0"
    path = WORK + "/display"
    output = b""
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener, open(WORK + "/errors", "wb") as errors:
        listener.bind(path)
        listener.listen(1)
        listener.settimeout(6)
        runs = ["short", "-", "real"] if outside else ["long", "-", "real", "short", "-", "real"]
        with subprocess.Popen(["/client", path, *runs], stdout=subprocess.PIPE,
                              stdin=subprocess.PIPE, stderr=errors) as proc:
            try:
                proc.stdin.write(given)
                proc.stdin.close()
                for short in (True,) if outside else (False, True):
                    conn, _ = listener.accept()
                    with conn:
                        c_ = Compositor(conn, proc)
                        c_.start(KEYS)
                        time.sleep(1)
                        if short and not outside:
                            # The run before closed its window while the prompt was open. So this one begins without keys.
                            c_.key(47)
                            c_.silent(0.2)
                            c_.free()
                        cases(control, password, trace, c_, conn, proc, plants, short, outside)
                        if short:
                            mock.end(c_, conn)
                    line = c_.line()
                    why = "; ".join(() if short else WHY)
                    assert line == "end, refused 0, code 0; " + why, line
                    print("polkit: reasons for the host:", why or "none")
                    output += c_.heard_so_far
                assert c_.line() == f"kept {len(given)}"
                output += c_.lines + proc.stdout.read()
                assert proc.wait(timeout=6) == 0
            finally:
                if proc.poll() is None:
                    proc.kill()
    with open(WORK + "/output", "wb") as out:
        out.write(output)
    with open(WORK + "/errors", "rb") as text:
        assert not text.read(), "the client complained"
    session.kill()
    session.wait()


class Compositor(mock.Window):
    """Keeps every line of the program for the search."""

    heard_so_far = b""

    def line(self):
        text = super().line()
        self.heard_so_far += text.encode() + b"\n"
        return text


if __name__ == "__main__":
    sys.exit(root("--trace" in sys.argv[1:], "--outside" in sys.argv[1:]))

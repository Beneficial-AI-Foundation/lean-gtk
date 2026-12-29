"""Start the sealed Hello as intended, and once for each step that can fail (docs/restricted-linux.md).

A step is made to fail from outside, with the launcher and the program unchanged: this script puts a
filter of its own around the start, which hands chosen system calls to `Start.supervise`. It lets them
go on, or answers in the place of the kernel. Run through scripts/test-sealed-hello.sh.
"""
import ctypes as c
import errno
import fcntl
import hashlib
import os
import pty
import resource
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time

ROOT = os.getcwd()
DISPLAY, AUTHORITY = os.environ.get("DISPLAY", ""), os.environ.get("XAUTHORITY", "")
if not DISPLAY or os.environ.get("LGTK_XVFB") != f"{DISPLAY}:{AUTHORITY}":
    raise SystemExit("sealed-hello: requires scripts/with-xvfb.sh")
NUMBER = DISPLAY[1:]
LAUNCH = os.environ["LGTK_SEALED_LAUNCH"]
HELLO = os.path.dirname(LAUNCH) + "/sealed-hello"  # beside an installed launcher
if not os.path.exists(HELLO):
    HELLO = ROOT + "/.lake/build/bin/sealed-hello"


def tested():
    """For scripts/profile-evidence.py: which files this was."""
    print("tested:", *(hashlib.sha256(open(p, "rb").read()).hexdigest() for p in (LAUNCH, HELLO)))



# System calls of aarch64.
SOCKET, CONNECT, GETPEERNAME, GETSOCKOPT, PRCTL, GETEUID, DUP3, OPENAT = 198, 203, 205, 209, 167, 175, 24, 56
PRLIMIT, SECCOMP, CLOSE_RANGE, CREATE, ADD, RESTRICT = 261, 277, 436, 444, 445, 446
libc = c.CDLL(None, use_errno=True)
libc.syscall.restype = c.c_long


def system(*args):
    r = libc.syscall(*(c.c_long(a) if isinstance(a, int) else a for a in args))
    if r < 0:
        raise OSError(c.get_errno(), os.strerror(c.get_errno()))
    return r


class Program(c.Structure):
    _fields_ = [("length", c.c_ushort), ("code", c.c_char_p)]


def install(calls, answer, flags):
    """A filter that gives `answer` for these calls and permits the others."""
    code = [(0x20, 0, 0, 0)]  # the number
    for i, nr in enumerate(calls):
        code.append((0x15, len(calls) - i, 0, nr))
    code += [(0x06, 0, 0, 0x7FFF0000), (0x06, 0, 0, answer)]
    raw = b"".join(struct.pack("HBBI", *x) for x in code)
    return system(SECCOMP, 1, flags, c.byref(Program(len(code), raw)))


class Fault:
    """The nth call `nr` with these arguments fails with an errno, gives a value, or waits for `act`."""

    def __init__(self, nr, args=None, *, error=0, value=0, nth=1, act=None):
        self.nr, self.args, self.error, self.value, self.nth, self.act = nr, args or {}, error, value, nth, act
        self.seen = 0

    def matches(self, nr, args):
        if nr != self.nr or any(args[i] != v for i, v in self.args.items()):
            return False
        self.seen += 1
        return self.seen == self.nth


class Start:
    """One start, with its output in a file. `prepare` runs in the new process."""

    def __init__(self, command, *, fault=None, env=None, prepare=None, stdout=None, stderr=None):
        self.fault, self.log = fault, tempfile.TemporaryFile()
        ours, theirs = socket.socketpair()

        def child():
            if prepare:
                prepare()
            if fault:
                libc.prctl(38, 1, 0, 0, 0)
                listener = install([fault.nr], 0x7FC00000, 8)
                socket.send_fds(theirs, [b"x"], [listener])
                os.close(listener)

        self.supervisor = None
        if fault:
            self.supervisor = threading.Thread(target=self.supervise, args=(ours,), daemon=True)
            self.supervisor.start()
        with open(f"/proc/self/fd/{self.log.fileno()}", "ab") as out:  # the launcher takes no file that can be read
            self.proc = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=stdout or out,
                                         stderr=stderr or out, env=env, preexec_fn=child, close_fds=False)
        theirs.close()

    def supervise(self, ours):
        _, (listener, *_), _, _ = socket.recv_fds(ours, 1, 1)
        try:
            while True:
                request = bytearray(80)
                fcntl.ioctl(listener, 0xC0502100, request)
                ident, _, _, nr, _, _, *args = struct.unpack("QIIiIQ6Q", request)
                error = value = 0
                go_on = 1
                if self.fault.matches(nr, args):
                    if self.fault.act:
                        self.fault.act()
                    else:
                        go_on, error, value = 0, -self.fault.error, self.fault.value
                fcntl.ioctl(listener, 0xC0182101, bytearray(struct.pack("QqiI", ident, value, error, go_on)))
        except OSError:
            pass  # the process has ended
        finally:
            os.close(listener)

    def output(self):
        self.log.seek(0)
        return self.log.read().decode(errors="replace")

    def end(self, limit=10):
        try:
            return self.proc.wait(limit)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()
            return None

    def tasks(self):
        """For each thread: no_new_privs, the mode and the number of its filters."""
        out = []
        for t in os.listdir(f"/proc/{self.proc.pid}/task"):
            status = dict(line.split(":", 1) for line in open(f"/proc/{self.proc.pid}/task/{t}/status") if ":" in line)
            out.append(tuple(int(status[k]) for k in ("NoNewPrivs", "Seccomp", "Seccomp_filters")))
        return out

    def wait_sealed(self, filters=2, limit=10):
        end = time.monotonic() + limit
        while time.monotonic() < end and self.proc.poll() is None:
            try:
                if (all(t == (1, 2, filters) for t in self.tasks()) and
                        os.readlink(f"/proc/{self.proc.pid}/exe").endswith("/sealed-hello")):
                    return True
            except FileNotFoundError:
                pass
            time.sleep(0.005)
        return False


failures = passed = 0


def check(name, ok, detail=""):
    global failures, passed
    if ok:
        passed += 1
    else:
        failures += 1
        print(f"  FAIL {name}: {detail}")


def refused(name, code, text, command=None, **how):
    """The launcher or the program ends with this code and says why."""
    fault = how.get("fault")
    s = Start(command or [LAUNCH, NUMBER, AUTHORITY], **how)
    got = s.end()
    said = s.output()
    check(name, got == code and text in said and (not fault or fault.seen >= fault.nth), f"exit {got}, {said!r}")


def normal():
    def leak():
        """What a careless parent leaves open: a device as standard input, on a low and on a high number."""
        device = os.open("/dev/zero", os.O_RDWR)
        os.dup2(device, 0)
        os.dup2(device, 4)
        os.dup2(device, 900)

    s = Start([LAUNCH, NUMBER, AUTHORITY], prepare=leak)
    check("normal start", s.wait_sealed(), s.output())
    pid = s.proc.pid
    check("more than one thread", len(s.tasks()) > 1)
    fds = {int(n): os.readlink(f"/proc/{pid}/fd/{n}") for n in os.listdir(f"/proc/{pid}/fd")}
    kinds = sorted(v.split(":")[0] for n, v in fds.items() if n > 3)
    check("descriptors", fds[0] == "/dev/null" and fds[3].startswith("socket:") and
          kinds == ["anon_inode", "anon_inode", "pipe", "pipe", "pipe", "pipe"] and
          not any("uring" in v for v in fds.values()), fds)
    env = open(f"/proc/{pid}/environ", "rb").read().split(b"\0")[:-1]
    check("environment", env == [f"DISPLAY=:{NUMBER}".encode(), f"XAUTHORITY={AUTHORITY}".encode(),
                                 b"UV_USE_IO_URING=0"], env)
    check("no core files", resource.prlimit(pid, resource.RLIMIT_CORE) == (0, 0))
    os.kill(pid, signal.SIGSTOP)
    time.sleep(0.1)
    os.kill(pid, signal.SIGCONT)
    time.sleep(0.2)
    check("goes on after a stop", s.proc.poll() is None, s.output())
    s.proc.terminate()
    check("SIGTERM", s.end() == -signal.SIGTERM)
    # The faults below use this supervisor, so it must not be the reason for a refusal.
    calm = Start([LAUNCH, NUMBER, AUTHORITY], fault=Fault(SECCOMP, nth=99))
    check("start under the supervisor", calm.wait_sealed(3), calm.output())
    calm.proc.terminate()
    calm.end()


def many(count):
    """The event thread of the runtime does its first work at an accidental time."""
    odd, lock = [], threading.Lock()

    def some(n):
        for _ in range(n):
            s = Start([LAUNCH, NUMBER, AUTHORITY])
            ok = s.wait_sealed()
            time.sleep(0.15)
            alive = s.proc.poll() is None
            s.proc.terminate()
            code = s.end()
            if not (ok and alive and code == -signal.SIGTERM):
                with lock:
                    odd.append((ok, alive, code, s.output()))

    threads = [threading.Thread(target=some, args=(count // 4,)) for _ in range(4)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    check(f"{count} starts", not odd, odd[:3])


def launcher():
    refused("no Landlock", 65, "Landlock", fault=Fault(CREATE, {2: 1}, error=errno.ENOSYS))
    refused("Landlock switched off", 65, "Landlock", fault=Fault(CREATE, {2: 1}, error=errno.EOPNOTSUPP))
    refused("ABI 5", 65, "older than ABI 6", fault=Fault(CREATE, {2: 1}, value=5))
    refused("no KILL_PROCESS", 66, "seccomp", fault=Fault(SECCOMP, {0: 2}, error=errno.EOPNOTSUPP))
    refused("no ERRNO", 66, "seccomp", fault=Fault(SECCOMP, {0: 2}, nth=2, error=errno.EOPNOTSUPP))
    master, terminal = pty.openpty()
    pair, other = socket.socketpair()
    with open("/dev/zero", "wb") as zero:
        for name, stream in (("a terminal", terminal), ("a socket", other), ("a device", zero)):
            refused(name + " as output", 67, "standard output", stdout=stream)
            s = Start([LAUNCH, NUMBER, AUTHORITY], stderr=stream)
            check(name + " as error output", s.end() == 67)
    for fd in (master, terminal):
        os.close(fd)
    pair.close()
    other.close()
    refused("no output", 67, "standard output", prepare=lambda: os.close(1))
    refused("the null device", 67, "/dev/null", fault=Fault(OPENAT, {2: 0}, error=errno.ENOENT))
    refused("inherited descriptors", 68, "inherited", fault=Fault(CLOSE_RANGE, {0: 3}, error=errno.ENOSYS))
    refused("own descriptors", 68, "own", fault=Fault(CLOSE_RANGE, {0: 4}, error=errno.ENOSYS))
    refused("another number for the display", 68, "number of the display", fault=Fault(SOCKET, value=5))
    refused("no display", 69, "No such file", [LAUNCH, "4294967295", AUTHORITY])
    refused("no socket", 69, "display", fault=Fault(SOCKET, error=errno.EMFILE))
    refused("no connection", 69, "refused", fault=Fault(CONNECT, error=errno.ECONNREFUSED))
    refused("unknown owner", 70, "owner", fault=Fault(GETSOCKOPT, error=errno.ENOPROTOOPT))
    refused("another owner", 70, "another user", fault=Fault(GETEUID, value=4242))
    refused("core files", 71, "core", fault=Fault(PRLIMIT, {1: 4}, error=errno.EPERM))
    refused("no privilege lock", 76, "no_new_privs", fault=Fault(PRCTL, {0: 38}, error=errno.EINVAL))
    refused("no rules", 77, "rules", fault=Fault(CREATE, {2: 0}, error=errno.ENOMEM))
    for nth in range(1, 10):
        refused(f"rule {nth}", 78, "", fault=Fault(ADD, nth=nth, error=errno.EINVAL))
    refused("not restricted", 79, "Landlock", fault=Fault(RESTRICT, error=errno.E2BIG))
    refused("the first filter does not load", 80, "first filter", fault=Fault(SECCOMP, {0: 1}, error=errno.EINVAL))
    path = 0x200000 | 0x80000  # O_PATH | O_CLOEXEC
    refused("no /dev/urandom", 75, "urandom", fault=Fault(OPENAT, {2: path}, nth=2, error=errno.ENOENT))
    with tempfile.TemporaryDirectory() as d:
        os.mkfifo(d + "/pipe")
        for name, file, text in (("no", d + "/none", "No such file"), ("a folder as", d, "ordinary"),
                                 ("a pipe as", d + "/pipe", "ordinary"), ("a device as", "/dev/zero", "ordinary")):
            refused(name + " authority file", 74, text, [LAUNCH, NUMBER, file])
        # A file of our own that is no authority file: the launcher accepts it and the program ends.
        open(d + "/empty", "wb").close()
        refused("an authority file without the password", 1, "exception", [LAUNCH, NUMBER, d + "/empty"])
        pins(d)


def pins(d):
    """The launcher again, for a copy of the program that can be changed."""
    copy, launch = d + "/sealed-hello", d + "/launch"

    def restore():
        if os.path.isdir(copy):
            os.rmdir(copy)
        shutil.copy2(HELLO, copy + ".new")
        os.rename(copy + ".new", copy)

    restore()
    subprocess.run([sys.executable, "-I", "scripts/sandbox-pins.py", copy, d + "/lgtk_pins.h"], check=True)
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-static", "-Ic", "-I" + d,
                    "c/lgtk_launch.c", "-o", launch], check=True)
    command = [launch, NUMBER, AUTHORITY]
    s = Start(command)
    check("the copy starts", s.wait_sealed(), s.output())
    s.proc.terminate()
    s.end()
    with open(copy, "r+b") as f:  # one bit, in the last byte
        f.seek(-1, 2)
        last = f.read(1)[0]
        f.seek(-1, 2)
        f.write(bytes([last ^ 1]))
    refused("one changed bit", 73, copy, command)
    restore()
    with open(copy, "ab") as f:
        f.write(b"\0")
    refused("one more byte", 73, copy, command)
    os.remove(copy)
    refused("a missing file", 72, copy, command)
    os.mkdir(copy)
    refused("a folder in its place", 72, copy, command)
    restore()
    os.chmod(copy, 0o644)
    refused("not executable", 81, copy, command)

    # The launcher waits after the hashes, and another program takes the name.
    def swap():
        shutil.copy2("/bin/true", copy + ".new")
        os.rename(copy + ".new", copy)

    restore()
    refused("replaced after the hash", 81, "Permission denied", command, fault=Fault(PRCTL, {0: 38}, act=swap))
    check("the other program can start", subprocess.run([copy]).returncode == 0)


def program():
    """The checks of the program, for a start that the launcher did not make or that went wrong."""
    env = {"DISPLAY": DISPLAY, "XAUTHORITY": AUTHORITY, "UV_USE_IO_URING": "0"}
    hello = [HELLO, NUMBER, AUTHORITY]

    def display(number=NUMBER, more=None):
        def prepare():
            s = socket.socket(socket.AF_UNIX)
            s.connect("/tmp/.X11-unix/X" + number)
            s.setblocking(False)
            if s.fileno() != 3:
                os.dup2(s.fileno(), 3)
            os.set_inheritable(3, True)
            if more:
                more()
            s.detach()
        return prepare

    def lock():
        libc.prctl(38, 1, 0, 0, 0)

    def permit():
        lock()
        install([], 0x7FFF0000, 0)

    def no_sockets():
        lock()
        install([SOCKET], 0x50001, 0)

    def null():
        os.dup2(os.open("/dev/null", os.O_RDONLY), 3)
        os.set_inheritable(3, True)

    refused("no arguments", 1, "arguments of the launcher", [HELLO], env=env)
    refused("a number in another form", 1, "arguments of the launcher", [HELLO, "0" + NUMBER, AUTHORITY], env=env)
    refused("without the launcher", 1, "no connection from the launcher", hello, env=env, prepare=null)
    refused("no lock", 1, "no_new_privs is not set", hello, env=env, prepare=display())
    refused("no filter", 1, "no filter of the launcher", hello, env=env, prepare=display(more=lock))
    refused("a filter that permits everything", 1, "permits sockets", hello, env=env, prepare=display(more=permit))
    refused("no Landlock rules", 1, "permits the root folder", hello, env=env, prepare=display(more=no_sockets))
    refused("another file in the environment", 1, "outside the grant", hello,
            env={**env, "XAUTHORITY": "/none"}, prepare=display())
    refused("another display in the environment", 1, "outside the grant", hello,
            env={**env, "DISPLAY": ":4294967295"}, prepare=display())
    refused("the second filter does not load", 1, "the second filter",
            fault=Fault(SECCOMP, {0: 1, 1: 1}, error=errno.EINVAL))
    refused("a thread does not follow", 1, "a thread without the second filter",
            fault=Fault(SECCOMP, {0: 1, 1: 1}, value=4242))
    refused("the connection is lost", 1, "no connection from the launcher",
            fault=Fault(GETPEERNAME, error=errno.ENOTCONN))


def server():
    """A second private server: its number is not the one that the program expects, and then it ends."""
    with tempfile.TemporaryDirectory() as d:
        name, token = b"MIT-MAGIC-COOKIE-1", os.urandom(16)
        with open(d + "/auth", "wb") as f:
            f.write(struct.pack(">HHHH", 0xFFFF, 0, 0, len(name)) + name + struct.pack(">H", 16) + token)
        r, w = os.pipe()
        x = subprocess.Popen(["Xvfb", "-displayfd", str(w), "-auth", d + "/auth", "-nolisten", "tcp", "-noreset"],
                             pass_fds=(w,), stderr=subprocess.DEVNULL)
        os.close(w)
        try:
            number = os.read(r, 20).decode().strip()
            check("a second server", number.isdigit() and number != NUMBER, number)

            def prepare():
                s = socket.socket(socket.AF_UNIX)
                s.connect("/tmp/.X11-unix/X" + number)
                os.dup2(s.fileno(), 3)
                os.set_inheritable(3, True)
            refused("the connection is to another display", 1, "another display", [HELLO, NUMBER, AUTHORITY],
                    env={"DISPLAY": DISPLAY, "XAUTHORITY": AUTHORITY}, prepare=prepare)
            s = Start([LAUNCH, number, d + "/auth"])
            check("a start on the second server", s.wait_sealed(), s.output())
            time.sleep(0.5)
            check("it runs there", s.proc.poll() is None, s.output())
            x.kill()
            code = s.end()
            check("the server ends", code is not None and code >= 0, f"exit {code}, {s.output()!r}")
        finally:
            os.close(r)
            if x.poll() is None:
                x.kill()
            x.wait()


tested()
for part in (normal, launcher, program, server):
    part()
many(100)
print(f"sealed-hello: {passed} checks passed, {failures} failed")
sys.exit(bool(failures))

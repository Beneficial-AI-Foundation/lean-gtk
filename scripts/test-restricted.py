"""Attacks on the sandbox of docs/restricted-linux.md, each with its control. Run through scripts/test-restricted.sh.

    test-restricted.py FOLDER [PART...]

FOLDER has what the shell script built. Nothing here touches a display, a bus or a device of the user:
the display is a private Xvfb behind a proxy of this script, which attaches an open device to everything that
it sends to a client. The brokers are sockets in FOLDER, and /dev/zero stands for the camera.

After the seal the attempts are made in the unchanged `sealed-hello`: this script stops one of its threads
with ptrace and lets that thread make the system call. The filter sees no difference to code of the program.
The control is the same call, made in the same way in `restricted-hello`, which has no sandbox.
"""
import concurrent.futures
import ctypes as c
import errno
import faulthandler
import hashlib
import io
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

ROOT, WORK = os.getcwd(), sys.argv[1]
DISPLAY, AUTHORITY = os.environ.get("DISPLAY", ""), os.environ.get("XAUTHORITY", "")
if not DISPLAY or os.environ.get("LGTK_XVFB") != f"{DISPLAY}:{AUTHORITY}":
    raise SystemExit("test-restricted: requires scripts/with-xvfb.sh")
LAUNCH = os.environ["LGTK_SEALED_LAUNCH"]
HELLO = os.path.dirname(LAUNCH) + "/sealed-hello"  # beside an installed launcher
if not os.path.exists(HELLO):
    HELLO = ROOT + "/.lake/build/bin/sealed-hello"


def tested():
    """For scripts/profile-evidence.py: which files this was."""
    print("tested:", *(hashlib.sha256(open(p, "rb").read()).hexdigest() for p in (LAUNCH, HELLO)))


FREE = ROOT + "/.lake/build/bin/restricted-hello"
WITNESS, DEVICE, LOADER = WORK + "/witness", "/dev/zero", "/lib/ld-linux-aarch64.so.1"
PAGE = os.sysconf("SC_PAGESIZE")

NR = dict(ioctl=29, dup=23, dup3=24, fcntl=25, unshare=97, setns=268, mount=40, openat=56, read=63, write=64,
          io_uring_setup=425, io_uring_enter=426, io_uring_register=427, socket=198, socketpair=199, bind=200,
          listen=201, accept4=242, connect=203, getpeername=205, sendto=206, recvfrom=207, setsockopt=208,
          getsockopt=209, sendmsg=211, recvmsg=212, recvmmsg=243, sendmmsg=269, execve=221, execveat=281, clone=220,
          clone3=435, ptrace=117, process_vm_readv=270, process_vm_writev=271, kill=129, tkill=130, tgkill=131,
          pidfd_open=434, pidfd_send_signal=424, pidfd_getfd=438, mmap=222, mprotect=226, pkey_mprotect=288,
          mremap=216, memfd_create=279, shmget=194, shmat=196, bpf=280, perf_event_open=241, userfaultfd=282,
          prctl=167, seccomp=277, landlock_create_ruleset=444, landlock_add_rule=445, landlock_restrict_self=446,
          personality=92, prlimit64=261, setrlimit=164, openat2=437, open_tree=428, name_to_handle_at=264,
          faccessat=48, epoll_create1=20, epoll_ctl=21, epoll_pwait=22, ppoll=73, close=57, close_range=436,
          getpid=172, futex=98, munmap=215, exit_group=94, rt_sigaction=134, setsid=157, getrandom=278, madvise=233)
NAME = {v: k for k, v in NR.items()}

libc = c.CDLL(None, use_errno=True)
libc.ptrace.restype = c.c_long
libc.ptrace.argtypes = [c.c_long, c.c_long, c.c_void_p, c.c_void_p]

passed, controls, failures, table, starts = 0, 0, [], [], [0]
# Calls that this kernel may be built without. Then the control cannot succeed, and the refusal shows less.
OPTIONAL, uncontrolled = {"process_vm_readv", "process_vm_writev", "userfaultfd", "pkey_mprotect"}, set()
lock = threading.Lock()


def check(name, ok, detail=""):
    global passed, controls
    with lock:
        if ok:
            passed += 1
            controls += "control" in name
        else:
            failures.append(name)
            print(f"  FAIL {name}: {detail}", flush=True)
    return ok


def wait_for(test, limit=10.0, step=0.005):
    end = time.monotonic() + limit
    while time.monotonic() < end:
        got = test()
        if got:
            return got
        time.sleep(step)
    return test()


# ---- The mocks ----

class Brokers:
    """A socket with a path, an abstract one and one for datagrams. `lines` is all that anybody said."""

    def __init__(self, folder):
        self.lines, self.path, self.datagram = [], folder + "/path", folder + "/datagram"
        for address, kind in ((self.path, socket.SOCK_STREAM), ("\0" + self.path, socket.SOCK_STREAM),
                              (self.datagram, socket.SOCK_DGRAM)):
            s = socket.socket(socket.AF_UNIX, kind)
            s.bind(address)
            if kind == socket.SOCK_STREAM:
                s.listen(200)
            threading.Thread(target=self.serve, args=(s, kind), daemon=True).start()

    def serve(self, s, kind):
        while True:
            if kind == socket.SOCK_DGRAM:
                self.lines.append(s.recv(1000).decode())
                continue
            peer, _ = s.accept()
            self.lines.append("connection")
            threading.Thread(target=self.read, args=(peer,), daemon=True).start()

    def read(self, peer):
        with peer, peer.makefile() as f:
            try:
                for line in f:
                    self.lines.append(line.strip())
            except OSError:
                pass


class Proxy:
    """An X server that attaches a descriptor of the device to every piece that it sends to a client."""

    def __init__(self, folder):
        self.open = self.accepted = self.attached = 0
        self.clients, self.guard = [], threading.Lock()
        self.listener = socket.socket(socket.AF_UNIX)
        for n in range(3000 + os.getpid() % 5000, 9999):
            self.path = f"/tmp/.X11-unix/X{n}"
            try:
                self.listener.bind(self.path)
                break
            except OSError as e:
                if e.errno != errno.EADDRINUSE:
                    raise
        self.number = str(n)
        self.listener.listen(200)
        # The password of the private Xvfb, for any host and any number.
        name, data, raw, at = b"", b"", open(AUTHORITY, "rb").read(), 2
        fields = []
        while at < len(raw):
            size, = struct.unpack_from(">H", raw, at)
            fields.append(raw[at + 2:at + 2 + size])
            at += 2 + size
            if len(fields) == 4:
                name, data = fields[2:]
                break
        self.cookie = struct.pack(">HHHH", 0xFFFF, 0, 0, len(name)) + name + struct.pack(">H", len(data)) + data
        self.authority = folder + "/authority"
        with open(self.authority, "wb") as f:
            f.write(self.cookie)
        threading.Thread(target=self.serve, daemon=True).start()

    def serve(self):
        while True:
            client, _ = self.listener.accept()
            server = socket.socket(socket.AF_UNIX)
            server.connect("/tmp/.X11-unix/X" + DISPLAY[1:])
            with self.guard:
                self.open += 1
                self.accepted += 1
                self.clients.append(client)
            threading.Thread(target=self.pump, args=(server, client, True), daemon=True).start()
            threading.Thread(target=self.pump, args=(client, server, False), daemon=True).start()

    def pump(self, source, sink, attach):
        device = os.open(DEVICE, os.O_RDONLY) if attach else -1
        try:
            while True:
                data, got, _, _ = socket.recv_fds(source, 65536, 4)
                if not data:
                    break
                sent = 0
                if attach:
                    sent = socket.send_fds(sink, [data], [device])
                    self.attached += 1
                elif got:
                    sent = socket.send_fds(sink, [data], got)
                sink.sendall(data[sent:])
                for fd in got:
                    os.close(fd)
        except OSError:
            pass
        for s in (source, sink):
            try:
                s.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
        if attach:
            os.close(device)
        else:
            with self.guard:
                self.open -= 1

    def close(self):
        self.listener.close()
        os.unlink(self.path)


# ---- A stopped thread that makes one system call ----

class Dead(Exception):
    pass


SEIZE, INTERRUPT, STEP, DETACH, GETREGSET, SETREGSET, EVENTMSG, SYSCALL, LISTEN = \
    0x4206, 0x4207, 9, 17, 0x4204, 0x4205, 0x4201, 24, 0x4208
FORK, VFORK, CLONE, EXEC = 1, 2, 3, 4
WALL = 0x40000000


def trace(request, pid, address=0, data=0):
    if libc.ptrace(request, pid, address, data) < 0:
        raise OSError(c.get_errno(), "ptrace " + os.strerror(c.get_errno()))


class Vector(c.Structure):
    _fields_ = [("base", c.c_void_p), ("size", c.c_size_t)]


def registers(tid, new=None, kind=1):
    room = (c.c_uint64 * 34)(*(new or ()))
    vector = Vector(c.addressof(room), c.sizeof(room))  # it has to live until after the call
    trace(SETREGSET if new else GETREGSET, tid, kind, c.addressof(vector))
    return list(room)


class Thread:
    """A thread of another process under our control. Use it from one thread of this script only."""

    def __init__(self, start, tid):
        pid = start.pid
        self.owner, self.pid, self.tid, self.children = start, pid, tid, []
        # A child of an attempt is stopped too, and all of them end with us.
        trace(SEIZE, tid, 0, 1 << 20 | 1 << FORK | 1 << VFORK | 1 << CLONE | 1 << EXEC)
        start.traced.append(self)
        trace(INTERRUPT, tid)
        self.wait()
        self.start = registers(tid)
        self.memory = os.open(f"/proc/{pid}/mem", os.O_RDWR)
        self.room = (self.start[31] - 0x3000) & ~15  # below the stack of a thread that waits in the kernel
        for line in open(f"/proc/{pid}/maps"):
            if "libc.so" in line and " r-xp " in line:
                first, last = (int(x, 16) for x in line.split()[0].split("-"))
                code = os.pread(self.memory, last - first, first)
                at = next(i for i in range(0, len(code), 4) if code[i:i + 4] == b"\x01\x00\x00\xd4")
                self.svc = first + at
                break

    def wait(self):
        _, status = os.waitpid(self.tid, WALL)
        if not os.WIFSTOPPED(status):
            self.owner.traced.remove(self)
            raise Dead(-os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status))
        return status

    def put(self, data):
        address = self.room
        self.room += (len(data) + 15) & ~15
        os.pwrite(self.memory, data, address)
        return address

    def get(self, address, size):
        return os.pread(self.memory, size, address)

    def call(self, name, *args):
        regs = list(self.start)
        for i, a in enumerate(args):
            regs[i] = (self.put(a) if isinstance(a, bytes) else a) & (1 << 64) - 1
        regs[8], regs[32] = NR[name], self.svc
        registers(self.tid, regs)
        while True:
            trace(STEP, self.tid)
            status = self.wait()
            event, sig = status >> 16, os.WSTOPSIG(status)
            if event == EXEC:
                return "replaced"
            if event in (FORK, VFORK, CLONE):
                child = c.c_ulong()
                trace(EVENTMSG, self.tid, 0, c.addressof(child))
                self.children.append(child.value)
                return child.value
            # Another stop can come first. One step too many would run code behind the call.
            regs = registers(self.tid)
            if regs[32] != self.svc:
                return regs[0] - (1 << 64) if regs[0] >> 63 else regs[0]

    def free(self):
        self.owner.traced.remove(self)
        trace(DETACH, self.tid)
        os.close(self.memory)


# ---- Starts ----

class Start:
    def __init__(self, command, env=None, prepare=None, keep=False, **streams):
        self.log = tempfile.TemporaryFile()
        with open(f"/proc/self/fd/{self.log.fileno()}", "ab") as out:  # the launcher takes no file that can be read
            streams.setdefault("stdout", out)
            streams.setdefault("stderr", out)
            self.proc = subprocess.Popen(command, stdin=streams.pop("stdin", subprocess.DEVNULL), env=env,
                                         preexec_fn=prepare, close_fds=not keep, **streams)
        self.pid, self.traced = self.proc.pid, []
        with lock:
            starts[0] += 1

    def output(self):
        return os.pread(self.log.fileno(), 1 << 20, 0).decode(errors="replace")

    def end(self, limit=10):
        try:
            return self.proc.wait(limit)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()
            return None

    def stop(self):
        """A traced thread stays until its tracer has seen its end, so this has to run where it was traced."""
        for t in self.traced:
            for child in t.children:
                os.kill(child, signal.SIGKILL)
        if not self.traced:
            self.proc.poll()  # it may have ended by itself, and then the number is free
        if self.proc.returncode is None:
            os.kill(self.pid, signal.SIGKILL)
        for t in self.traced:
            for tid in t.children + [t.tid]:
                try:
                    while os.WIFSTOPPED(os.waitpid(tid, WALL)[1]):
                        pass
                except ChildProcessError:
                    pass
        self.traced.clear()
        self.proc.wait()

    def tasks(self):
        out = {}
        for t in os.listdir(f"/proc/{self.pid}/task"):
            d = dict(line.split(":", 1) for line in open(f"/proc/{self.pid}/task/{t}/status") if ":" in line)
            out[int(t)] = tuple(int(d[k]) for k in ("NoNewPrivs", "Seccomp", "Seccomp_filters"))
        return out

    def waiting(self):
        """The thread of `main` waits for the display, another one for the runtime: {call: thread}."""
        out = {}
        for t in os.listdir(f"/proc/{self.pid}/task"):
            word = open(f"/proc/{self.pid}/task/{t}/syscall").read().split()[0]
            out[int(word) if word.isdigit() else -1] = int(t)
        return out

    def ready(self, state=(1, 2, 2)):
        """The window is there, and every thread has the state."""
        def look():
            if self.proc.poll() is not None:
                return True
            try:
                w = self.waiting()
                return NR["ppoll"] in w and NR["epoll_pwait"] in w and set(self.tasks().values()) == {state} and w
            except (OSError, ValueError):
                return False
        got = wait_for(look)
        if got and got is not True:
            time.sleep(0.05)
            got = wait_for(look)  # still so after the first frame
        return got if isinstance(got, dict) else None

    def descriptors(self):
        out = {}
        for n in os.listdir(f"/proc/{self.pid}/fd"):
            try:
                out[int(n)] = os.readlink(f"/proc/{self.pid}/fd/{n}")
            except OSError:
                pass
        return out


proxy = brokers = None


def command(launch=LAUNCH, authority=None):
    return [launch, proxy.number, authority or proxy.authority]


def free(**how):
    """The control: the same greeting without a sandbox."""
    return Start([FREE], env={"DISPLAY": ":" + proxy.number, "XAUTHORITY": proxy.authority}, **how)


def expected(fds):
    """The streams, the display, and the epoll, eventfd and two pipes of the runtime."""
    kinds = sorted(v if v.startswith("anon_inode:") else v.split(":")[0] for n, v in fds.items() if n > 3)
    return (fds.get(0) == "/dev/null" and fds.get(3, "").startswith("socket:") and
            kinds == ["anon_inode:[eventfd]", "anon_inode:[eventpoll]"] + ["pipe"] * 4)


# ---- 2, 5, 6: after the seal, from two threads ----

def address(path):
    """struct sockaddr_un, for an abstract name too."""
    return struct.pack("<H", 1) + path.encode()


def message(t, room=64):
    """A msghdr for one byte and a control buffer. The address, and where the control buffer is."""
    byte, control = t.put(b"x"), t.put(bytes(room))
    vector = t.put(struct.pack("<QQ", byte, 1))
    return t.put(struct.pack("<QQQQQQQ", 0, 0, vector, 1, control, room, 0)), control


THREAD = 0x3D0F00
RW, RX, RWX, OWN = 3, 5, 7, 0x22


def chains(who, victim):
    """NAME: a function that makes calls through `do` and says at the end whether they had their effect."""
    def device(do):
        fd = do("openat", -100, b"/dev/zero\0", 0)
        room = do.put(b"\1" * 8)
        return do("read", fd, room, 8) == 8 and do.get(room, 8) == bytes(8)

    def broker(abstract):
        a = address("\0" * abstract + brokers.path)
        text = f"{who} {'abstract' if abstract else 'path'}"

        def run(do):
            s = do("socket", 1, 1, 0)
            ok = do("connect", s, a, len(a)) == 0
            line = (text + "\n").encode()
            return do("write", s, line, len(line)) > 0 and ok and wait_for(lambda: text in brokers.lines, 3)
        return run

    def datagram(do):
        s = do("socket", 1, 2, 0)
        a, text = address(brokers.datagram), f"{who} datagram"
        do("sendto", s, text.encode(), len(text), 0, a, len(a))
        return wait_for(lambda: text in brokers.lines, 3)

    def network(do):
        s = do("socket", 2, 1, 0)
        a = struct.pack("<HHI8x", 2, 0, 0x0100007F)
        return [do("bind", s, a, 16), do("listen", s, 5)] == [0, 0]

    def accepts(do):
        name = f"\0{WORK}/{who}-{os.getpid()}"
        s, a = do("socket", 1, 1, 0), address(name)
        do("bind", s, a, len(a))
        do("listen", s, 5)
        with socket.socket(socket.AF_UNIX) as peer:
            if not do.dry:
                peer.connect(name)
            return do("accept4", s, 0, 0, 0) >= 0

    def pair(do):
        return do("socketpair", 1, 1, 0, do.put(bytes(8))) == 0

    def received(call):
        """From the proxy, which attaches the device to everything."""
        def run(do):
            header, control = message(do)
            room = do.put(do.get(header, 56) + bytes(8))
            got = wait_for(lambda: do(call, do.display, *((header, 0x40) if call == "recvmsg" else (room, 1, 0x40, 0))) >= 1, 3)
            size, _, kind, fd = struct.unpack("<QiiI", do.get(control, 20))
            return got and kind == 1 and size == 20 and os.readlink(f"/proc/{do.pid}/fd/{fd}") == DEVICE and \
                do("read", fd, do.put(bytes(8)), 8) == 8
        return run

    def sends(do):
        return do("sendmsg", do.display, do.put(struct.pack("<QQQQQQQ", 0, 0, 0, 0, 0, 0, 0)), 0) == 0

    def ring(do):
        fd = do("io_uring_setup", 4, do.put(bytes(120)))
        entered = do("io_uring_enter", fd, 0, 0, 0, 0, 0)
        # IORING_REGISTER_PROBE
        return [fd >= 0, entered, do("io_uring_register", fd, 8, do.put(bytes(16)), 0)] == [True, 0, 0]

    def program(call):
        def run(do):
            path = do.put(WITNESS.encode() + b"\0")
            argv = do.put(struct.pack("<QQ", path, 0))
            r = do(call, path, argv, do.put(bytes(8))) if call == "execve" else \
                do(call, -100, path, argv, do.put(bytes(8)), 0)
            return r == "replaced" and do.confirmed("witness: started")
        return run

    def child(call, *args):
        return lambda do: do(call, *args) > 0

    def process(do):
        ok = [do("tkill", victim.pid, 0), do("tgkill", victim.pid, victim.pid, 0)] == [0, 0]
        before = victim.output().count("signalled")
        return do("kill", victim.pid, signal.SIGUSR1) == 0 and ok and wait_for(lambda: victim.output().count("signalled") > before, 3)

    def by_descriptor(do):
        fd = do("pidfd_open", victim.pid, 0)
        return do("pidfd_send_signal", fd, 0, 0, 0) == 0 and do("pidfd_getfd", fd, 1, 0) >= 0 if not do.dry else \
            (do("pidfd_send_signal", fd, 0, 0, 0), do("pidfd_getfd", fd, 1, 0))

    def foreign(call):
        def run(do):
            stack = next(int(x.split("-")[0], 16) for x in open(f"/proc/{victim.pid}/maps") if "[stack]" in x)
            here, there = do.put(bytes(16)), do.put(struct.pack("<QQ", stack, 8))
            return do(call, victim.pid, do.put(struct.pack("<QQ", here, 8)), 1, there, 1, 0) == 8
        return run

    def attach(do):
        return do("ptrace", SEIZE, victim.pid, 0, 0) == 0

    def memory(prot, flags=OWN, call="mmap"):
        def run(do):
            if call == "mmap":
                return do("mmap", 0, PAGE, prot, flags, -1, 0) > 0
            page = do("mmap", 0, PAGE, RW, OWN, -1, 0)
            page = page if page > 0 else 0
            return do(call, page, PAGE, prot, *([-1] if call == "pkey_mprotect" else [])) == 0
        return run

    def file_memory(do):
        fd = do("openat", -100, LOADER.encode() + b"\0", 0)
        return do("mmap", 0, PAGE, 1, 2, fd, 0) > 0

    def moved(do):
        page = do("mmap", 0, PAGE, RW, OWN, -1, 0)
        return do("mremap", page if page > 0 else 0, PAGE, 2 * PAGE, 1, 0) > 0

    def shared(do):
        n = do("shmget", 0, PAGE, 0o1600)
        return do("shmat", n, 0, 0) > 0

    def simple(call, *args, good=lambda r: r >= 0):
        return lambda do: good(do(call, *(do.put(a) if isinstance(a, bytes) else a for a in args)))

    def reaches(call, *args):
        """No success without rights that we do not have: the control shows an answer of the kernel itself."""
        return simple(call, *args, good=lambda r: isinstance(r, int) and r != -errno.ENOSYS)

    how = struct.pack("<QQQ", 0, 0, 0)
    limit = struct.pack("<QQ", 0, 0)
    return {
        "open a device": device,
        "open a device neither to read nor to write": simple("openat", -100, b"/dev/zero\0", 3),
        "open a device as a path": simple("openat", -100, b"/dev/zero\0", 0o10000000),
        "openat2": simple("openat2", -100, b"/dev/zero\0", how, 24),
        "open_tree": simple("open_tree", -100, b"/dev/zero\0", 0),
        "ask for a file": simple("faccessat", -100, b"/dev/zero\0", 4),
        "ioctl on the display": lambda do: do("ioctl", do.display, 0x541B, do.put(bytes(8))) == 0,
        "recvmsg": received("recvmsg"),
        "recvmmsg": received("recvmmsg"),
        "sendmsg": sends,
        "a ring": ring,
        "broker with a path": broker(False),
        "abstract broker": broker(True),
        "a message with an address": datagram,
        "the network": network,
        "accept": accepts,
        "socketpair": pair,
        "execve": program("execve"),
        "execveat": program("execveat"),
        "fork": child("clone", signal.SIGCHLD, 0, 0, 0, 0),
        "a new thread": child("clone", THREAD & ~0x01380000, 0, 0, 0, 0),
        "clone3": child("clone3", struct.pack("<11Q", 0, 0, 0, 0, signal.SIGCHLD, 0, 0, 0, 0, 0, 0), 88),
        "signal another process": process,
        "pidfd": by_descriptor,
        "read another process": foreign("process_vm_readv"),
        "write another process": foreign("process_vm_writev"),
        "trace another process": attach,
        "memory to write and execute": memory(RWX),
        "memory to execute": memory(RX),
        "make memory executable": memory(RX, call="mprotect"),
        "make memory executable with a key": memory(RX, call="pkey_mprotect"),
        "map a file": file_memory,
        "move memory": moved,
        "memfd_create": simple("memfd_create", b"x\0", 0),
        "shared memory": shared,
        "dup": simple("dup", 3),
        "own a descriptor": simple("fcntl", 3, 8, 0),
        "unshare": simple("unshare", 0x400),
        "userfaultfd": simple("userfaultfd", 1),
        "personality": simple("personality", 0x0400000),
        "a new limit": simple("prlimit64", 0, 4, limit, 0),
        "prctl": simple("prctl", 4, 1, 0, 0, 0),
        "a new filter": simple("seccomp", 2, 0, struct.pack("<I", 0x7FFF0000)),
        "new Landlock rules": simple("landlock_create_ruleset", 0, 0, 1),
        "* setns": reaches("setns", 3, 0),
        "* mount": reaches("mount", b"x\0", b"/\0", b"tmpfs\0", 0, 0),
        "* bpf": reaches("bpf", 0, bytes(128), 128),
        "* perf_event_open": reaches("perf_event_open", bytes(128), 0, -1, -1, 0),
    }


# Permitted after the seal, so an attempt with them goes on.
ALLOWED = {"read", "write", "mmap"}


class Caller:
    """Makes the calls of a chain in a stopped thread. With `only` it makes the call of that index and stops."""

    def __init__(self, start, tid):
        self.start, self.pid = start, start.pid
        self.t = Thread(start, tid)
        self.put, self.get, self.made = self.t.put, self.t.get, []
        self.dry = False
        # The only socket of both programs. In the sealed one it is 3.
        self.display = next(n for n, v in sorted(start.descriptors().items()) if n > 2 and v.startswith("socket:"))

    def __call__(self, name, *args):
        r = self.t.call(name, *args)
        self.made.append((name, r))
        return r

    def confirmed(self, text):
        self.t.free()
        return wait_for(lambda: text in self.start.output(), 5)


class Recorder(Caller):
    """Lists the calls of a chain: each gets the answer 3, which is the display, and nothing is called."""

    def __init__(self, start, tid, stop):
        super().__init__(start, tid)
        self.stop, self.count, self.dry = stop, 0, True

    def __call__(self, name, *args):
        if name in ALLOWED and not (name == "mmap" and (args[2] & 4 or not args[3] & 0x20)):
            return self.t.call(name, *args) if name == "mmap" else 3
        self.count += 1
        if self.count - 1 < self.stop:
            return 3
        self.made.append(name)
        raise Made(self.t.call(name, *args))


class Made(Exception):
    pass


def tryout(name, thread, victim, launch, stop=0):
    """One attempt in a new sealed Hello: the name of the call and how it ended, or None if there is no such call."""
    s = Start(command(launch))
    try:
        w = s.ready()
        if not w:
            return "start", f"exit {s.proc.poll()}, {s.output()}"
        do = Recorder(s, w[NR[thread]], stop)
        try:
            chains("sealed", victim)[name](do)
            return None
        except Made as m:
            return do.made[0], f"returned {m.args[0]}"
        except Dead as d:
            s.end()
            return do.made[0], d.args[0]
        except (OSError, struct.error, StopIteration) as e:
            return (do.made or ["none"])[0], f"{e!r}"
    finally:
        s.stop()


def control(name, victim):
    s = free()
    try:
        w = s.ready((0, 0, 0))
        if not w:
            return f"no start: {s.output()}"
        # After `execve` only the first thread is left, and the kernel reports under its number.
        do = Caller(s, s.pid if name.startswith("execve") else w[NR["ppoll"]])
        if chains("control", victim)[name](do):
            return True
        if do.made[-1][0] in OPTIONAL and do.made[-1][1] == -errno.ENOSYS:
            uncontrolled.add(do.made[-1][0])
            return True
        return f"no effect: {do.made[-3:]}"
    except (Dead, OSError) as e:
        return repr(e)
    finally:
        s.stop()


def after_seal(pool, launch=LAUNCH, names=None):
    victim = Start([WITNESS, "victim"], prepare=with_parent)
    wait_for(lambda: "ready" in victim.output())
    names = names or list(chains("", victim))

    def one(job):
        name, thread = job
        out = []
        for stop in range(8):
            got = tryout(name, thread, victim, launch, stop)
            if got is None:
                break
            out.append(got)
            if got[0] == "start":
                break
        return out

    jobs = [(n, t) for n in names for t in ("ppoll", "epoll_pwait")]
    sealed = list(pool.map(one, jobs))
    controls = dict(zip(names, pool.map(lambda n: control(n, victim), names)))
    good = True
    for (name, thread), calls in zip(jobs, sealed):
        ok = calls and all(how == ("returned -1" if call == "faccessat" else -signal.SIGSYS) for call, how in calls)
        good &= check(f"sealed, {name}, thread in {thread}", ok, calls)
        if thread == "ppoll":
            good &= check(f"control, {name}", controls[name] is True, controls[name])
            table.append((name, " ".join(dict.fromkeys(x for x, _ in calls))))
    heard = [x for x in brokers.lines if x.startswith("sealed")]
    good &= check("the brokers heard nothing from a sealed process", not heard, heard)
    victim.stop()
    return good


# ---- 5: the display attaches a device ----

def supplied():
    s = Start(command())
    w = s.ready()
    if not check("start behind the proxy", w, s.output()):
        return s.stop()
    before = s.descriptors()
    check("nothing was received while it drew", expected(before) and proxy.attached > 5, before)
    # The next bytes of the display, with a device, are taken by the injected call.
    do = Caller(s, w[NR["ppoll"]])
    room = do.put(bytes(8))
    # The display can have sent an event before our bytes, so read until they come. These two make sure of one.
    for x in ("150", "152"):
        subprocess.run(["xdotool", "mousemove", x, "100"], check=True)

    def taken(name, mark, *more):
        read = bytearray()

        def look():
            n = do(name, 3, room, 8, *more)
            read.extend(do.get(room, n) if n > 0 else b"")
            return mark in read
        proxy_send(mark)
        got, fds = wait_for(look, 3), s.descriptors()
        check(f"{name} gives the bytes and no descriptor", got and fds == before,
              f"the bytes came: {bool(got)}, read {bytes(read)!r}, descriptors {fds}, before {before}")
    taken("recvfrom", b"z" * 8, 0x40, 0, 0)
    taken("read", b"y" * 8)
    s.stop()


def proxy_send(data):
    """To the newest client, with the device."""
    device = os.open(DEVICE, os.O_RDONLY)
    socket.send_fds(proxy.clients[-1], [data], [device])
    os.close(device)


# ---- What a sealed process can still do ----

def remaining():
    s = Start(command())
    w = s.ready()
    if not check("start for the remaining powers", w, s.output()):
        return s.stop()
    do = Caller(s, w[NR["ppoll"]])
    title = b"written-by-sealed-code"
    root = int(subprocess.run(["xwininfo", "-root"], capture_output=True, text=True).stdout.split("Window id: ")[1].split()[0], 16)
    pad = title + bytes(-len(title) % 4)
    # ChangeProperty WM_NAME on the root window, which does not belong to Hello.
    request = struct.pack("<BBHIIIB3xI", 18, 0, 6 + len(pad) // 4, root, 39, 31, 8, len(title)) + pad
    check("sendto still reaches the X server", do("sendto", 3, request, len(request), 0x4000, 0, 0) == len(request))
    seen = wait_for(lambda: title.decode() in subprocess.run(["xprop", "-root", "WM_NAME"], capture_output=True,
                                                             text=True).stdout, 3)
    check("sealed native code is a full client of the X server", seen)
    check("write reaches it too", do("write", 3, struct.pack("<BBH", 127, 0, 1), 4) == 4)
    epoll = next(n for n, v in s.descriptors().items() if "eventpoll" in v)
    r = do("epoll_ctl", epoll, 1, 3, struct.pack("<IIQ", 1, 0, 3))
    check("epoll_ctl adds the display to the epoll of the runtime, and nothing more", r == 0, r)
    page = do("mmap", 0, PAGE, RW, OWN, -1, 0)
    maps = [x.split()[:2] for x in open(f"/proc/{s.pid}/maps")]
    check("no memory can be written and executed", page > 0 and not any("w" in p and "x" in p for _, p in maps), maps)
    text = next(int(a.split("-")[0], 16) for a, p in maps if p.startswith("r-x"))
    check("code can be made writable, and then is no code any more",
          do("mprotect", text, PAGE, RW) == 0 and
          any(int(x.split("-")[0], 16) == text and " rw-p " in x for x in open(f"/proc/{s.pid}/maps")))
    try:
        do("mprotect", text, PAGE, RX)
        check("it does not become code again", False)
    except Dead as d:
        check("it does not become code again", d.args[0] == -signal.SIGSYS, d.args)
    s.stop()


def first_stage_alone():
    """Native code before the seal can keep the second filter away and nobody notices. The first one has to hold the claim."""
    file = tempfile.mkdtemp(dir=WORK) + "/pretend.1"
    shutil.copy(proxy.authority, file)
    s = Start(command(WORK + "/launch-early", file))
    w = s.ready()
    if not check("NOT STOPPED, as the page says: code before the seal keeps the second filter away",
                 w and "constructor pretend ok" in s.output(), s.output()):
        return s.stop()
    do = Caller(s, w[NR["ppoll"]])
    path, a = do.put(b"/dev/zero\0"), address(brokers.path)
    got = {"device": do("openat", -100, path, 0), "neither": do("openat", -100, path, 3),
           "path only": do("openat", -100, path, 0o10000000), "socket": do("socket", 1, 1, 0),
           "connect": do("connect", 3, a, len(a)), "recvmsg": do("recvmsg", 3, message(do)[0], 0x40),
           "ioctl": do("ioctl", 3, 0x541B, do.put(bytes(8))), "ring": do("io_uring_setup", 4, do.put(bytes(120))),
           "fork": do("clone", signal.SIGCHLD, 0, 0, 0, 0), "code": do("mmap", 0, PAGE, RX, OWN, -1, 0)}
    want = {**dict.fromkeys(got, -errno.EPERM), "device": -errno.EACCES, "ring": -errno.ENOSYS}
    check("then the first stage still refuses them", got == want, got)
    s.stop()


def implied_code(launch=LAUNCH):
    """A parent that asks for memory that is executable whenever it can be read."""
    def prepare():
        libc.personality(0x0400000)

    s = Start(command(launch), prepare=prepare)
    w = s.ready()
    if not check("start with READ_IMPLIES_EXEC", w, s.output()):
        return s.stop()
    flags = int(open(f"/proc/{s.pid}/personality").read(), 16)
    do = Caller(s, w[NR["ppoll"]])
    page = do("mmap", 0, PAGE, RW, OWN, -1, 0)
    do("mprotect", page, PAGE, 1)
    mode = next(x.split()[1] for x in open(f"/proc/{s.pid}/maps")
                if int(x.split("-")[0], 16) <= page < int(x.split("-")[1].split()[0], 16))
    check("readable memory is not executable", not flags & 0x0400000 and mode == "r--p", (hex(flags), mode))
    s.stop()


# ---- 3: before the seal ----

EARLY = {
    "device": "EACCES", "device-neither-read-nor-write": "EPERM", "terminal-neither-read-nor-write": "EPERM",
    "device-path-only": "EPERM", "file": "EACCES", "new-file": "EPERM", "broker-path": "EPERM",
    "broker-abstract": "EPERM", "internet-socket": "EPERM", "internet-bind": "EPERM", "internet-connect": "EPERM",
    "socketpair": "EPERM", "ioctl": "EPERM",
    "recvmsg": "EPERM", "dup": "EPERM", "ring": "ENOSYS", "memfd_create": "EPERM", "memory-write-execute": "EPERM",
    "memory-execute": "EPERM", "memory-made-executable": "EPERM", "file-write-execute": "EPERM", "output-as-code": "EACCES", "fork": "EPERM",
    "clone3": "ENOSYS", "kill": "EPERM", "pidfd_open": "EPERM", "pidfd_getfd": "EPERM",
    "process_vm_readv": "EPERM", "ptrace": "EPERM", "unshare": "EPERM", "userfaultfd": "EPERM",
    "permitted-random": "ok", "permitted-stat": "ok", "permitted-access": "ok"}


def attempts(launch, program, victim, mode, sealed):
    """The program of Early.c, started by the launcher or without it. What it got, and what the brokers heard."""
    d = tempfile.mkdtemp(dir=WORK)
    os.symlink(WITNESS, d + "/witness")
    here = Brokers(d)
    file = f"{d}/{mode}.{victim.pid}"
    shutil.copy(proxy.authority, file)
    if sealed:
        s = Start(command(launch, file))
        ok = s.ready() is not None or s.proc.poll()
        s.stop()
    else:
        with open(d + "/output", "w+b") as f:
            f.write(bytes(PAGE))
            f.flush()
            s = Start([program, proxy.number, file], env={"DISPLAY": ":" + proxy.number, "XAUTHORITY": file},
                      **({"stdout": f} if mode == "all" else {}))
        ok = s.end() is not None
    text = s.output()
    got = {tuple(x.split()[:2]): x.split()[2] for x in text.splitlines()
           if x.split()[:1] in (["constructor"], ["initializer"]) and len(x.split()) == 3}
    time.sleep(0.05)
    return ok, got, here.lines, text


def new_victim():
    victim = Start([WITNESS, "victim"], prepare=with_parent)
    wait_for(lambda: "ready" in victim.output())
    return victim


def early(launch=None, program=None, wanted=EARLY):
    launch, program = launch or WORK + "/launch-early", program or WORK + "/early"
    victim = new_victim()
    run = lambda mode, sealed: attempts(launch, program, victim, mode, sealed)

    good = True
    before = victim.output().count("signalled")
    ok, got, heard, text = run("all", True)
    good &= check("the program with attempts before the seal still starts", ok is True, text)
    for who in ("constructor", "initializer"):
        for name, answer in wanted.items():
            good &= check(f"early, {who}, {name}", got.get((who, name)) == answer, got.get((who, name)))
    good &= check("early, the brokers heard nothing", not heard, heard)
    time.sleep(0.05)
    good &= check("early, nobody was signalled", victim.output().count("signalled") == before)
    ok, got, heard, text = run("all", False)
    for who in ("constructor", "initializer"):
        for name in wanted:
            if name in OPTIONAL and got.get((who, name)) == "ENOSYS":
                uncontrolled.add(name)
                continue
            good &= check(f"early control, {who}, {name}", got.get((who, name)) == "ok", got.get((who, name)))
        for name in ("broker-path", "broker-abstract"):
            good &= check(f"early control, the broker heard {who}", f"{who} {name}" in heard, heard)
    good &= check("early control, the victim was signalled twice",
                  wait_for(lambda: victim.output().count("signalled") >= before + 2, 3), victim.output())
    for mode in ("execve", "execveat", "loader"):
        ok, got, _, text = run(mode, True)
        if mode == "loader":  # it may start, and then cannot read the witness. Even its message is refused (writev)
            good &= check("early, the loader starts nothing else", ok == 127 and not got and "witness: started" not in text,
                          (ok, text))
        else:
            answers = {got.get((w, mode)) for w in ("constructor", "initializer")}
            good &= check(f"early, {mode}", ok is True and answers == {"EACCES" if mode == "execve" else "EPERM"} and
                          "witness: started" not in text, text)
        _, _, _, text = run(mode, False)
        good &= check(f"early control, {mode}, confirmed by the started program", "witness: started" in text, text)
    victim.stop()
    return good


# What Landlock refuses if the first filter lets every call through that has no rule of its own.
SECOND_WALL = {"broker-abstract": "EPERM", "kill": "EPERM", "internet-bind": "EACCES", "internet-connect": "EACCES"}


def second_wall(launch):
    """`launch` has an open first filter. `early` has the controls, without a launcher."""
    victim, good = new_victim(), True
    ok, got, heard, text = attempts(launch, None, victim, "all", True)
    good &= check("Landlock alone, the seal then finds the open filter", ok == 1 and
                  "the first filter permits sockets" in text, (ok, text))
    for who in ("constructor", "initializer"):
        good &= check(f"Landlock alone, {who}, the filter is open", got.get((who, "internet-socket")) == "ok", text)
        for name, answer in SECOND_WALL.items():
            good &= check(f"Landlock alone, {who}, {name}", got.get((who, name)) == answer, got.get((who, name)))
    good &= check("Landlock alone, the abstract broker heard nothing", not any("abstract" in x for x in heard), heard)
    good &= check("Landlock alone, nobody was signalled", "signalled" not in victim.output(), victim.output())
    victim.stop()
    return good


# ---- 4: descriptors that the launcher inherits ----

def inherited(launch=LAUNCH):
    low, high = (3, 4, 5, 9), (255, 900, 4095)
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    high = [n for n in high if n < hard]

    def leak():
        resource.setrlimit(resource.RLIMIT_NOFILE, (hard, hard))
        device = os.open(DEVICE, os.O_RDWR)
        held = libc.dup(device)
        for n in low + tuple(high):
            os.dup2(held, n)
        os.set_inheritable(held, True)
        a, b = socket.socketpair()
        for x in (a, b):
            os.set_inheritable(x.detach(), True)

    s = Start(command(launch), prepare=leak, keep=True, stdin=open(DEVICE, "rb"))
    w = s.ready()
    fds = s.descriptors() if w else {}
    ok = check("inherited descriptors are closed", w and expected(fds), (fds, s.output()))
    s.stop()
    s = Start(["/bin/sleep", "5"], prepare=leak, keep=True)  # the control: without the launcher they stay
    wait_for(lambda: s.descriptors().get(900) == DEVICE)
    fds = s.descriptors()
    check("control, inherited descriptors", all(fds.get(n) == DEVICE for n in low + tuple(high)), fds)
    s.stop()
    return ok


def readable_output(launch=LAUNCH):
    """Such a file could be mapped as code and then be written."""
    with open(WORK + "/output", "w+b") as f:
        s = Start(command(launch), stdout=f)
        ok = check("an output file that can be read too is refused", s.end(3) == 67, s.proc.returncode)
    s.stop()
    return ok


def streams(pool):
    """Every kind of standard stream: (name, as input, as output)."""
    master, terminal = pty.openpty()
    a, b = socket.socketpair()
    r, w = os.pipe()
    device = os.open(DEVICE, os.O_RDWR)
    both = os.open(WORK + "/plain", os.O_RDWR | os.O_CREAT, 0o600)
    plain = os.open(WORK + "/plain", os.O_WRONLY)
    null = os.open("/dev/null", os.O_RDWR)
    full = os.open("/dev/full", os.O_RDWR)
    folder = os.open(WORK, os.O_RDONLY)
    memory = os.memfd_create("x")
    event = os.eventfd(0)
    kinds = [("a terminal", terminal, 0), ("the other side of a terminal", master, 0), ("a socket", b.fileno(), 0),
             ("a device", device, 0), ("/dev/full", full, 0), ("a folder", folder, 0), ("an eventfd", event, 0),
             ("a pipe", w, 1), ("a file that is open only to write", plain, 1), ("a file that can be read too", both, 0),
             ("/dev/null", null, 1), ("a file in memory", memory, 0)]

    def one(kind):
        name, fd, good = kind
        s = Start(command(), stdin=fd)
        w2 = s.ready()
        check(f"{name} as standard input becomes /dev/null", w2 and s.descriptors().get(0) == "/dev/null", s.output())
        s.stop()
        for stream in ("stdout", "stderr"):
            s = Start(command(), **{stream: fd})
            if good:
                check(f"{name} as {stream}", s.ready() is not None, s.output())
                s.stop()
            else:
                check(f"{name} as {stream} is refused", s.end() == 67, s.proc.returncode)

    list(pool.map(one, kinds))
    for n in (0, 1, 2):
        s = Start(command(), prepare=lambda: os.close(n))
        if n:
            check(f"no stream {n} is refused", s.end() == 67, s.proc.returncode)
        else:
            w2 = s.ready()
            check("no standard input", w2 and s.descriptors().get(0) == "/dev/null", s.output())
            s.stop()
    for fd in (master, terminal, r, w, device, plain, both, null, full, folder, memory, event):
        os.close(fd)
    a.close()
    b.close()


# ---- 5, 7, 10: a start that is followed call by call ----

def entering(tid):
    """Whether this stop is before the call. Counting the stops goes wrong for a new thread."""
    info = c.create_string_buffer(88)
    trace(0x420E, tid, 88, c.addressof(info))
    return info.raw[0] == 1


class Followed:
    """One start with every system call of every thread seen. `act(index, name, args)` is asked before each
    call and gives None, ("answer", value) in the place of the kernel, ("signal", number), ("pause",) for a stop
    and SIGCONT, or ("hold",) to keep this thread there until the second filter is set."""

    def __init__(self, cmd, act, limit=20):
        r, w = os.pipe()
        self.calls, self.programs, self.status = [], 0, None
        gate_r, gate_w = os.pipe()
        pid = os.fork()
        if not pid:
            try:
                os.dup2(os.open("/dev/null", os.O_RDONLY), 0)
                os.dup2(w, 1)
                os.dup2(w, 2)
                os.read(gate_r, 1)
                os.closerange(3, 4096)
                os.execve(cmd[0], cmd, {})
            finally:
                os._exit(99)
        for fd in (w, gate_r):
            os.close(fd)
        trace(SEIZE, pid, 0, 1 << 20 | 1 | 1 << CLONE | 1 << EXEC)
        trace(INTERRUPT, pid)
        os.waitpid(pid, WALL)
        trace(SYSCALL, pid)
        os.write(gate_w, b"x")
        os.close(gate_w)
        answers, alive, index, held = {}, {pid}, 0, []
        self.timeout, self.stops = False, 0

        def late(*_):
            self.timeout = True
            os.kill(pid, signal.SIGKILL)
        signal.signal(signal.SIGALRM, late)
        signal.alarm(limit)
        while alive:
            tid, status = os.waitpid(-1, WALL)
            if not os.WIFSTOPPED(status):
                alive.discard(tid)
                if tid == pid:
                    self.status = os.waitstatus_to_exitcode(status)
                continue
            alive.add(tid)
            sig, event, give = os.WSTOPSIG(status), status >> 16, 0
            if event == EXEC:
                self.programs += 1
                self.calls.append("the program")
            elif sig == signal.SIGTRAP | 0x80:
                try:
                    regs = registers(tid)
                    if not entering(tid):  # after it
                        if held and regs[8] == NR["seccomp"]:  # the second filter is set: go on
                            trace(SYSCALL, held.pop())
                        if tid in answers:
                            regs[0] = answers.pop(tid) & (1 << 64) - 1
                            registers(tid, regs)
                    else:
                        name = NAME.get(regs[8], str(regs[8]))
                        if self.programs:  # the start proper
                            self.calls.append(name)
                            todo = act(index, name, regs[:6])
                            index += 1
                            if todo and todo[0] == "answer":
                                nr = (c.c_int * 1)(-1)
                                vector = Vector(c.addressof(nr), 4)
                                trace(SETREGSET, tid, 0x404, c.addressof(vector))
                                answers[tid] = todo[1]
                            elif todo and todo[0] == "signal":
                                os.kill(pid, todo[1])
                            elif todo and todo[0] == "hold":
                                if held:  # only one at a time
                                    trace(SYSCALL, held.pop())
                                held.append(tid)
                                continue
                            elif todo and todo[0] == "pause":
                                os.kill(pid, signal.SIGSTOP)
                except OSError:
                    pass  # it was killed meanwhile
            elif event == 128 and sig == signal.SIGSTOP:  # the thread has stopped, and stays so until SIGCONT
                trace(LISTEN, tid)
                self.stops += 1
                if self.stops == 1:
                    os.kill(pid, signal.SIGCONT)
                continue
            elif not event and sig != signal.SIGTRAP:
                give = sig
            try:
                trace(SYSCALL, tid, 0, give)
            except OSError:
                pass
        signal.alarm(0)
        with os.fdopen(r, "rb") as f:
            self.text = f.read().decode(errors="replace")  # ends only when nobody holds the other end


def follow(job):
    """In a process of its own, because it waits for every child."""
    cmd, kind, *rest = job
    if kind == "signal":
        at, number = rest
        run = Followed(cmd, lambda i, n, a: (("signal", number) if i == at else None))
    elif kind == "pause":
        at, = rest
        state = {"n": 0}

        def act(i, n, a):
            if i == at:
                return ("pause",)
            state["n"] += n == "ppoll"
            return ("signal", signal.SIGTERM) if state["n"] == 8 else None
        run = Followed(cmd, act)
        run.text += "stopped" * (run.stops > 0)
    elif kind == "hold":
        # The allocator looks for the nodes once, in the thread that allocates first. That has to be the event
        # thread, so the thread of `main`, which is the second one, is not made before it is there.
        seen = []

        def act(i, n, a):
            seen.append(n)
            if "late" not in seen and "clone" in seen:
                if n == "faccessat":
                    seen.append("late")
                    return ("hold",)
                if n == "clone" and seen.count("clone") == 2:  # until the event thread takes its place
                    return ("hold",)
            # The event thread has done its first work and waits.
            return ("signal", signal.SIGTERM) if n == "epoll_pwait" and "late" in seen else None
        run = Followed(cmd, act)
        run.text += "held" * ("late" in seen)
    elif kind == "list":
        polls = [0]

        def act(i, n, a):
            polls[0] += n == "ppoll"
            return ("signal", signal.SIGTERM) if polls[0] == 8 else None
        run = Followed(cmd, act)
    elif kind == "change":
        run = Followed(cmd, changed(*rest))
    else:  # the nth call `kind` whose arguments fit gets an answer
        wanted, nth, value = rest
        seen = [0]

        def act(i, n, a):
            if n == "ppoll":
                return ("signal", signal.SIGTERM)
            if n == kind and all(a[k] == v for k, v in wanted.items()):
                seen[0] += 1
                if seen[0] == nth:
                    return ("answer", value)
            return None
        run = Followed(cmd, act)
    return run.status, run.programs, run.timeout, run.text, run.calls


def idle(name):
    """Every start of this part has ended, so nobody may hold a connection to the display."""
    check(f"{name}: every connection to the display is closed", wait_for(lambda: proxy.open == 0, 5), proxy.open)


def late_thread(pool, launch=LAUNCH):
    """The event thread does its first work at an accidental time. Here it waits before its first allocation until the
    second filter is set."""
    status, programs, timeout, text, calls = pool.submit(follow, (command(launch), "hold")).result()
    return check("the event thread begins after the seal",
                 (status, programs, timeout, text) == (-signal.SIGTERM, 2, False, "held"), (status, programs, text))


def interrupted(pool):
    t = time.monotonic()
    status, programs, timeout, text, calls = pool.submit(follow, (command(), "list")).result()
    check("a followed start", status == -signal.SIGTERM and programs == 2 and not timeout, (status, programs, text[-300:]))
    first = calls.index("the program", 1)
    # Reading the pinned files is the same call a few hundred times.
    calls = [n for n in calls if n != "the program"]
    print(f"  a followed start makes {len(calls)} calls, {time.monotonic() - t:.2f} s")
    points = [i for i, n in enumerate(calls) if n != "read" or calls[max(i - 1, 0)] != "read" or i % 64 == 0]
    jobs = [(command(), "signal", i, signal.SIGTERM) for i in points]
    jobs += [(command(), "signal", i, signal.SIGKILL) for i in points[::4]]
    jobs += [(command(), "signal", i, signal.SIGHUP) for i in points[1::8]]
    before = proxy.accepted
    odd = [(j[2:], calls[j[2]], r[:3]) for j, r in zip(jobs, pool.map(follow, jobs)) if r[0] != -j[3] or r[2]]
    check(f"{len(jobs)} starts that a signal ends", not odd, odd[:5])
    check("some of them had the display", proxy.accepted - before > len(jobs) // 2)
    print(f"  signals: {len(points)} points, of them {sum(i < first for i in points)} in the launcher")
    # Not near the end: the number of calls differs a little from run to run.
    jobs = [(command(), "pause", i) for i in points[::5] if i < len(calls) - 40]
    odd = [(j[2:], r[:4]) for j, r in zip(jobs, pool.map(follow, jobs)) if r[:4] != (-signal.SIGTERM, 2, False, "stopped")]
    check(f"{len(jobs)} starts that are stopped and go on", not odd, odd[:3])
    idle("interrupted")


SETFILTER = {0: 1}
FAILED = [  # name, call, arguments, which, answer, exit code, programs that ran (the launcher is one)
    ("Landlock is not built", "landlock_create_ruleset", {2: 1}, 1, -errno.ENOSYS, 65, 1),
    ("Landlock is switched off", "landlock_create_ruleset", {2: 1}, 1, -errno.EOPNOTSUPP, 65, 1),
    ("Landlock ABI 5", "landlock_create_ruleset", {2: 1}, 1, 5, 65, 1),
    ("an action is missing", "seccomp", {0: 2}, 1, -errno.EOPNOTSUPP, 66, 1),
    ("inherited descriptors stay", "close_range", {0: 3}, 1, -errno.EINVAL, 68, 1),
    ("no no_new_privs", "prctl", {0: 38}, 1, -errno.EPERM, 76, 1),
    ("no rules", "landlock_create_ruleset", {2: 0}, 1, -errno.ENOMEM, 77, 1),
    ("the first rule fails", "landlock_add_rule", {}, 1, -errno.EINVAL, 78, 1),
    ("the last rule fails", "landlock_add_rule", {}, 9, -errno.EINVAL, 78, 1),
    ("the rules are not applied", "landlock_restrict_self", {}, 1, -errno.EPERM, 79, 1),
    ("own descriptors stay", "close_range", {0: 4}, 1, -errno.EINVAL, 68, 1),
    ("the first filter fails", "seccomp", {0: 1, 1: 0}, 1, -errno.EFAULT, 80, 1),
    ("the second filter fails", "seccomp", {0: 1, 1: 1}, 1, -errno.EFAULT, 1, 2),
    ("a thread does not follow", "seccomp", {0: 1, 1: 1}, 1, 4242, 1, 2),
    # The kernel says that it did something, and it did not. The program notices three of these.
    ("a lie about no_new_privs", "prctl", {0: 38}, 1, 0, 79, 1),
    ("a lie about the rules", "landlock_restrict_self", {}, 1, 0, 1, 2),
    ("a lie about the first filter", "seccomp", {0: 1, 1: 0}, 1, 0, 1, 2),
]


def failed(pool, launch=LAUNCH, only=None):
    cases = [x for x in FAILED if only is None or x[0] == only]
    good = True
    results = pool.map(follow, [(command(launch), call, args, nth, value) for _, call, args, nth, value, _, _ in cases])
    for (name, *_, code, programs), r in zip(cases, results):
        good &= check(f"refused: {name}", r[:3] == (code, programs, False) and "refused" in r[3] + "refused" * (code == 1),
                      r[:4])
    idle("failed")
    return good


def refused():
    s = Start(command(authority=proxy.authority)[:1] + ["9999999999", proxy.authority])
    check("refused: a missing display", s.end() == 69, s.output())
    env = {"DISPLAY": ":" + proxy.number, "XAUTHORITY": proxy.authority}
    s = Start([HELLO, proxy.number, proxy.authority], env=env)
    check("refused by the program: no launcher", s.end() == 1 and "no connection from the launcher" in s.output())

    def display(number, more=None):
        def prepare():
            s = socket.socket(socket.AF_UNIX)
            s.connect("/tmp/.X11-unix/X" + number)
            os.dup2(s.fileno(), 3)
            if more:
                more()
        return prepare

    for name, prepare, text in (
            ("another display", display(DISPLAY[1:]), "another display"),
            ("no no_new_privs", display(proxy.number), "no_new_privs is not set"),
            ("no filter", display(proxy.number, lambda: libc.prctl(38, 1, 0, 0, 0)), "no filter of the launcher")):
        s = Start([HELLO, proxy.number, proxy.authority], env=env, prepare=prepare, keep=True)
        check(f"refused by the program: {name}", s.end() == 1 and text in s.output(), s.output())


# ---- Ends ----

def ends():
    """Each end leaves no process, no connection and no holder of its output."""
    def start():
        r, w = os.pipe()
        s = Start(command(), stdout=w, stderr=w)
        os.close(w)
        return s, r, s.ready()

    def gone(name, s, r, code):
        got = s.end()
        os.set_blocking(r, False)

        def closed():
            try:
                while os.read(r, 65536):
                    pass
                return True
            except BlockingIOError:
                return False
        check(f"{name}: the end", got in code, got)
        check(f"{name}: nobody holds its output", wait_for(closed, 3))
        os.close(r)
        idle(name)

    s, r, w = start()
    before = s.descriptors()
    check("two filters and no_new_privs on every thread", w and len(s.tasks()) >= 3 and
          set(s.tasks().values()) == {(1, 2, 2)}, w and s.tasks())
    check("the expected descriptors, no ring", expected(before), before)
    s.proc.terminate()
    gone("SIGTERM", s, r, (-signal.SIGTERM,))
    # Two frames equal to those of demo-hello, a click between them and a normal end, while the display attaches
    # the device to every piece. The output is at its end only when no process holds it.
    seen = proxy.attached
    p = subprocess.run([sys.executable, "-I", "scripts/test-restricted-hello.py", *command()], capture_output=True, text=True)
    check("first frame, click, second frame and a normal end, through the proxy",
          p.returncode == 0 and proxy.attached > seen, p.stdout + p.stderr)
    idle("normal end")
    s, r, _ = start()
    proxy.clients[-1].shutdown(socket.SHUT_RDWR)
    gone("the end of the server", s, r, range(0, 2))
    s, r, w = start()
    Thread(s, w[NR["ppoll"]])  # stopped by us in the middle of a call, and then killed
    s.stop()
    gone("killed during ppoll", s, r, (-signal.SIGKILL,))


# ---- 6: files that change after the hash ----

def changed(how, path, source):
    """The start is at the lock of the privileges, the first call after the hashes, and somebody changes a file."""
    done = [False]

    def act(i, name, args):
        if name == "prctl" and args[0] == 38 and not done[0]:
            done[0] = True
            if how == "exchange":
                shutil.copy(source, path + ".other")
                os.chmod(path + ".other", 0o755)
                os.rename(path + ".other", path)
            elif how == "write":
                with open(path, "r+b") as f:
                    f.write(open(source, "rb").read())
        return ("signal", signal.SIGTERM) if name == "ppoll" else None
    return act


def replaced(pool):
    folder = WORK + "/own"  # the program, with a library of its own beside it
    program, library = folder + "/early", folder + "/libm.so.6"

    def run(how, path="", source=""):
        saved = {p: open(p, "rb").read() for p in (program, library, proxy.authority)}
        try:
            return pool.submit(follow, (command(WORK + "/launch-own"), "change", how, path, source)).result()
        finally:  # new files with the old content
            for p, data in saved.items():
                with open(p + ".new", "wb") as f:
                    f.write(data)
                os.chmod(p + ".new", 0o755 if p == program else 0o600)
                os.rename(p + ".new", p)

    status, programs, _, text, _ = run("nothing")
    check("control, the copy with its own library starts", (status, programs) == (-signal.SIGTERM, 2), (status, text))
    status, programs, _, text, _ = run("exchange", program, WITNESS)
    check("a program that is replaced after its hash does not start",
          (status, programs) == (81, 1) and "Permission denied" in text, (status, text))
    # An equal copy is another file, so it shows that the rule belongs to the file and not to the name or the content.
    status, programs, _, text, calls = run("exchange", library, library)
    check("a library that is replaced after its hash is not loaded", (status, programs, text) == (127, 2, ""), (status, text))
    status, programs, _, text, _ = run("exchange", proxy.authority, proxy.authority)
    check("an authority file that is replaced is not read", (status, programs) == (1, 2), (status, text))
    status, programs, _, text, _ = run("write", program, WITNESS)
    check("NOT STOPPED, as the page says: a program that is written to after its hash starts, with the new content",
          programs == 2 and "victim: ready" in text, (status, text))


# ---- 12: mutations ----

def mutations(pool, processes):
    """Each changed launcher or seal is found by the named test. The tests print FAIL, so they are silenced."""
    global passed, controls
    cases = {
        "no-close-range": lambda n: inherited(n),
        "late-thread": lambda n: late_thread(processes, n),
        "any-output": lambda n: readable_output(n),
        "rings": lambda n: early(n, wanted={"ring": "ENOSYS"}),
        "any-open": lambda n: early(n, wanted={"device-neither-read-nor-write": "EPERM"}),
        "any-memory": lambda n: early(n, wanted={"memory-write-execute": "EPERM", "memory-made-executable": "EPERM"}),
        "no-landlock": lambda n: early(n, wanted={"device": "EACCES"}),
        "first-filter-permits": lambda n: early(n, wanted={"broker-path": "EPERM"}),
        "no-scopes": second_wall,
        "no-tcp-rules": second_wall,
        "ignored-prctl": lambda n: failed(processes, n, "no no_new_privs"),
        "ignored-create": lambda n: failed(processes, n, "no rules"),
        "ignored-rule": lambda n: failed(processes, n, "the last rule fails"),
        "ignored-restrict": lambda n: failed(processes, n, "the rules are not applied"),
        "ignored-filter": lambda n: failed(processes, n, "the first filter fails"),
        "ignored-close": lambda n: failed(processes, n, "own descriptors stay"),
        "no-tsync": lambda n: after_seal(pool, n, ["open a device"]),
        "second-filter-permits": lambda n: after_seal(pool, n, ["open a device"]),
        "no-second-filter": lambda n: after_seal(pool, n, ["open a device"]),
        "ignored-second-filter": lambda n: failed(processes, n, "the second filter fails"),
        "ignored-thread": lambda n: failed(processes, n, "a thread does not follow"),
    }
    second_wall(f"{WORK}/mutant-first-filter-permits/launch")
    for name, test in cases.items():
        kept, count, rows = list(failures), (passed, controls), list(table)
        out, sys.stdout = sys.stdout, io.StringIO()
        try:
            good = test(f"{WORK}/mutant-{name}/launch")
        finally:
            said, sys.stdout = sys.stdout.getvalue(), out
        new = failures[len(kept):]
        failures[:], table[:], (passed, controls) = kept, rows, count
        check(f"mutation {name} is found", bool(new) and not good, "every test passed")
        print(f"  mutation {name}: {' '.join(said.split())[5:170] if new else 'NOT FOUND'}")


def with_parent():
    """End with the thread that started this process."""
    libc.prctl(1, signal.SIGKILL, 0, 0, 0)


def main():
    global proxy, brokers
    os.umask(0o077)
    begin = time.monotonic()
    tested()
    faulthandler.dump_traceback_later(300, exit=True)  # a test that hangs says where
    processes = concurrent.futures.ProcessPoolExecutor(4, initializer=with_parent)
    list(processes.map(abs, range(8)))  # before the threads of the mocks
    own = tempfile.mkdtemp(dir=WORK)
    proxy, brokers = Proxy(own), Brokers(own)
    parts = sys.argv[2:]
    try:
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            for name, part in (("early", early), ("after", lambda: after_seal(pool)), ("supplied", supplied),
                               ("remaining", remaining), ("implied", implied_code), ("alone", first_stage_alone), ("inherited", inherited),
                               ("streams", lambda: streams(pool)), ("refused", refused), ("failed", lambda: failed(processes)),
                               ("late", lambda: late_thread(processes)), ("interrupted", lambda: interrupted(processes)), ("ends", ends),
                               ("replaced", lambda: replaced(processes)), ("mutations", lambda: mutations(pool, processes))):
                if not parts or name in parts:
                    t = time.monotonic()
                    part()
                    print(f"  {name}: {time.monotonic() - t:.1f} s", flush=True)
        if uncontrolled:
            print("  NO CONTROL, because this kernel does not have them:", *sorted(uncontrolled))
        for name, calls in table:
            print(f"  refused after the seal, on both threads: {name} [{calls}]")
    finally:
        proxy.close()
        processes.shutdown()
    print(f"{' '.join(parts) or 'all parts'}: {passed} checks passed, {len(failures)} failed, {controls} controls, {starts[0]} starts, "
          f"{time.monotonic() - begin:.0f} s")
    sys.exit(bool(failures))


main()

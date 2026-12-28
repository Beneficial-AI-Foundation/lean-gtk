"""Other programs on a private Wayland compositor (docs/wayland-clipboard-plan.md §3, §5.9).

A library for scripts/wayland-clipboard.sh and scripts/wl-clip-probe.py, loaded with runpy. `Wire` is
one connection that speaks the protocol itself. `Peer` is a program with a window that can be shown and
hidden: showing it takes the keyboard in the kiosk shell, and only the client with the keyboard is told
the selection. It can own the clipboard and read it, and misbehave at both. Nothing here waits: the
caller polls `fds()` and gives what happened to `handle`.
"""

import array
import fcntl
import os
import select
import socket
import struct
import subprocess
import termios

UTF8 = "text/plain;charset=utf-8"
READ = (UTF8, "UTF8_STRING", "text/plain")
SIDE = 64


def text_arg(text):
    raw = text.encode() + b"\0"
    return struct.pack("<I", len(raw)) + raw + b"\0" * (-len(raw) % 4)


def text_at(body, at):
    length = struct.unpack_from("<I", body, at)[0]
    return body[at + 4: at + 4 + length - 1].decode(errors="replace"), at + 4 + (length + 3) // 4 * 4


def weston_args(root, name="probe", config=None):
    # --renderer came with Weston 12; before that the same is --use-pixman.
    usage = subprocess.run(["weston", "--help"], capture_output=True, text=True).stdout
    pixman = "--renderer=pixman" if "--renderer" in usage else "--use-pixman"
    return ["weston", "--backend=x11-backend.so", pixman, "--shell=kiosk-shell.so", "--width=640",
            "--height=480", "--idle-time=0",
            f"--config={config}" if config else "--no-config", "--socket=" + name,
            "--log=" + str(root / "weston.log")]


class Wire:
    """One connection: requests out, events and descriptors in. Object 1 is the display."""

    def __init__(self, path):
        self.conn = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.conn.connect(path)
        self.data, self.fds, self.next = b"", [], 2
        self.kind = {1: "wl_display"}
        self.globals = {}

    def new(self, kind):
        self.kind[self.next] = kind
        self.next += 1
        return self.next - 1

    def send(self, obj, opcode, body=b"", fds=()):
        msg = struct.pack("<IHH", obj, opcode, 8 + len(body)) + body
        rights = [(socket.SOL_SOCKET, socket.SCM_RIGHTS, array.array("i", fds))] if fds else []
        self.conn.sendmsg([msg], rights)

    def bind(self, kind, version):
        name, offered = self.globals[kind]
        obj = self.new(kind)
        self.send(2, 0, struct.pack("<I", name) + text_arg(kind) + struct.pack("<II", min(version, offered), obj))
        return obj

    def list_globals(self):
        """The registry is object 2, which `bind` uses."""
        registry = self.new("wl_registry")
        self.send(1, 1, struct.pack("<I", registry))
        sync = self.new("wl_callback")
        self.send(1, 0, struct.pack("<I", sync))
        listed = False
        while not listed:
            for obj, opcode, body in self.events():
                if obj == registry and opcode == 0:
                    iface, at = text_at(body, 4)
                    self.globals[iface] = (struct.unpack_from("<I", body)[0], struct.unpack_from("<I", body, at)[0])
                listed = listed or obj == sync

    def events(self):
        part, anc, _, _ = self.conn.recvmsg(65536, socket.CMSG_SPACE(28 * 4))
        for level, kind, payload in anc:
            if (level, kind) == (socket.SOL_SOCKET, socket.SCM_RIGHTS):
                self.fds.extend(array.array("i", payload[: len(payload) // 4 * 4]))
        if not part:
            raise EOFError("the compositor closed the connection")
        self.data += part
        found = []
        while len(self.data) >= 8:
            obj, opcode, size = struct.unpack_from("<IHH", self.data)
            if len(self.data) < size:
                break
            found.append((obj, opcode, self.data[8:size]))
            self.data = self.data[size:]
        return found


class Read:
    """One read of the clipboard. A held one takes nothing out of its pipe."""

    def __init__(self, fd, held):
        self.fd, self.held, self.got, self.ended = fd, held, bytearray(), False

    def waiting(self):
        """How many bytes lie in the pipe, and how many it can take."""
        count = array.array("i", [0])
        fcntl.ioctl(self.fd, termios.FIONREAD, count)
        return count[0], fcntl.fcntl(self.fd, 1032)  # F_GETPIPE_SZ

    def close(self):
        if self.fd is not None:
            os.close(self.fd)
        self.fd, self.ended = None, True


class Sink:
    """One `send`: the bytes that this peer still writes. With `hold` it then never closes the pipe."""

    def __init__(self, fd, data, hold):
        self.fd, self.left, self.hold, self.gone = fd, memoryview(data), hold, False
        os.set_blocking(fd, False)

    def close(self):
        if self.fd is not None:
            os.close(self.fd)
        self.fd = None


class Peer(Wire):
    """See the module text. `serial` is that of the last keyboard enter."""

    def __init__(self, path):
        super().__init__(path)
        self.conn.settimeout(10)
        self.list_globals()
        self.compositor, self.shm = self.bind("wl_compositor", 4), self.bind("wl_shm", 1)
        self.wm = self.bind("xdg_wm_base", 1)
        self.manager, self.seat = self.bind("wl_data_device_manager", 3), self.bind("wl_seat", 5)
        self.device = self.new("wl_data_device")
        self.send(self.manager, 1, struct.pack("<II", self.device, self.seat))
        memory = os.memfd_create("clip-peer")
        os.ftruncate(memory, SIDE * SIDE * 4)
        pool = self.new("wl_shm_pool")
        self.send(self.shm, 0, struct.pack("<Ii", pool, SIDE * SIDE * 4), [memory])
        os.close(memory)
        self.buffer = self.new("wl_buffer")
        self.send(pool, 0, struct.pack("<IiiiiI", self.buffer, 0, SIDE, SIDE, SIDE * 4, 1))
        self.window = self.keyboard = self.serial = None
        # The rate and the delay for a held key.
        self.pace = None
        # `told` counts the selection events. `offer` is the last one, or 0.
        self.offers, self.offer, self.told = {}, 0, 0
        self.source, self.data_out, self.hold, self.cancelled = None, b"", False, 0
        self.reads, self.sinks = [], []

    def show(self):
        surface, xdg, top = self.new("wl_surface"), self.new("xdg_surface"), self.new("xdg_toplevel")
        self.window, self.serial, self.told = (surface, xdg, top), None, 0
        self.send(self.compositor, 0, struct.pack("<I", surface))
        self.send(self.wm, 2, struct.pack("<II", xdg, surface))
        self.send(xdg, 1, struct.pack("<I", top))
        self.send(surface, 6)

    def hide(self):
        """Give the keyboard back. The clipboard of this peer lives as long as the connection."""
        for obj in reversed(self.window):
            self.send(obj, 0)
        self.window = self.serial = None

    def copy(self, data, hold=False, ahead=0):
        """Own the clipboard. Every reader gets `data`; with `hold` its pipe stays open after that.
        `ahead` is added to the serial."""
        self.source, self.data_out, self.hold = self.new("wl_data_source"), data, hold
        self.send(self.manager, 0, struct.pack("<I", self.source))
        for mime in (UTF8, "text/plain", "UTF8_STRING"):
            self.send(self.source, 0, text_arg(mime))
        self.send(self.device, 1, struct.pack("<II", self.source, self.serial + ahead))

    def read(self, held=False):
        """Ask for the text of the selection, or None if there is none."""
        mime = next((m for m in READ if m in self.offers.get(self.offer, [])), None)
        if mime is None:
            return None
        reader, writer = os.pipe2(os.O_CLOEXEC | os.O_NONBLOCK)
        self.send(self.offer, 1, text_arg(mime), [writer])
        os.close(writer)
        self.reads.append(Read(reader, held))
        return self.reads[-1]

    def polled(self):
        """The descriptors to poll. A sink that only holds is there for POLLERR: its reader is gone."""
        found = {self.conn.fileno(): select.POLLIN}
        found.update((r.fd, select.POLLIN) for r in self.reads if r.fd is not None and not r.held)
        found.update((s.fd, select.POLLOUT if s.left else 0)
                     for s in self.sinks if s.fd is not None and not s.gone)
        return found

    def handle(self, fd, mask):
        if fd == self.conn.fileno():
            for event in self.events():
                self.event(*event)
        for r in self.reads:
            if r.fd == fd and not r.held:
                part = os.read(fd, 1 << 20)
                r.got.extend(part)
                if not part:
                    r.close()
        for s in self.sinks:
            if s.fd == fd:
                try:
                    if s.left:
                        s.left = s.left[os.write(fd, s.left[:65536]):]
                    s.gone = bool(mask & select.POLLERR)
                except BlockingIOError:
                    pass
                except BrokenPipeError:
                    s.gone = True
                if s.gone or not s.left and not s.hold:
                    s.close()

    def event(self, obj, opcode, body):
        kind = self.kind.get(obj, "?")
        first = struct.unpack_from("<I", body)[0] if len(body) >= 4 else 0
        if kind == "xdg_wm_base" and opcode == 0:
            self.send(self.wm, 3, body[:4])
        elif kind == "xdg_surface" and opcode == 0 and self.window and self.window[1] == obj:
            surface = self.window[0]
            self.send(obj, 4, body[:4])
            self.send(surface, 1, struct.pack("<Iii", self.buffer, 0, 0))
            self.send(surface, 2, struct.pack("<iiii", 0, 0, SIDE, SIDE))
            self.send(surface, 6)
        elif kind == "wl_seat" and opcode == 0 and first & 2 and self.keyboard is None:
            self.keyboard = self.new("wl_keyboard")
            self.send(self.seat, 1, struct.pack("<I", self.keyboard))
        elif kind == "wl_keyboard" and opcode == 0:
            os.close(self.fds.pop(0))
        elif kind == "wl_keyboard" and opcode == 1:
            if self.window and struct.unpack_from("<I", body, 4)[0] == self.window[0]:
                self.serial = first
        elif kind == "wl_keyboard" and opcode == 5:
            self.pace = struct.unpack_from("<ii", body)
        elif kind == "wl_data_device" and opcode == 0:
            self.kind[first], self.offers[first] = "wl_data_offer", []
        elif kind == "wl_data_device" and opcode == 5:
            self.offer, self.told = first, self.told + 1
        elif kind == "wl_data_offer" and opcode == 0:
            self.offers[obj].append(text_at(body, 0)[0])
        elif kind == "wl_data_source" and opcode == 1:
            self.sinks.append(Sink(self.fds.pop(0), self.data_out, self.hold))
        elif kind == "wl_data_source" and opcode == 2:
            self.cancelled += 1
            self.send(obj, 1)
        elif kind == "wl_display" and opcode == 0:
            raise RuntimeError(f"protocol error on {self.kind.get(first)}: {text_at(body, 8)[0]}")

    def end(self):
        """The program ends: its connection and every pipe close."""
        for x in self.reads + self.sinks:
            x.close()
        self.conn.close()

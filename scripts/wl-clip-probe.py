"""What a Wayland compositor does with the clipboard (docs/wayland-clipboard-plan.md §3).

Run with python3 -I inside scripts/with-xvfb.sh:
  scripts/with-xvfb.sh python3 -I scripts/wl-clip-probe.py [SCENARIO...]

It starts a private Weston for each scenario, on the private X server (Weston without a screen has
no seat, so no client there ever has the keyboard), and runs small clients in it that speak the wire
protocol themselves. Each client maps a window, binds the seat and the data device, and prints what
it is sent. Keys come from xdotool, as in the X11 scripts. Nothing of the caller's session is used:
no display, no socket, no clipboard tool.

Scenarios: own two zero gone keys stall close large slow tools (default: all).
"""

import array
import os
import select
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

UTF8 = "text/plain;charset=utf-8"
READ = (UTF8, "UTF8_STRING", "text/plain")


def text_arg(text):
    raw = text.encode() + b"\0"
    return struct.pack("<I", len(raw)) + raw + b"\0" * (-len(raw) % 4)


def text_at(body, at):
    length = struct.unpack_from("<I", body, at)[0]
    return body[at + 4: at + 4 + length - 1].decode(errors="replace"), at + 4 + (length + 3) // 4 * 4


class Wire:
    """One connection: requests out, events and descriptors in. Object 1 is the display."""

    def __init__(self, path, name, start):
        self.name, self.start = name, start
        self.conn = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.conn.connect(path)
        self.data, self.fds, self.next = b"", [], 2
        self.kind = {1: "wl_display"}
        self.globals = {}

    def log(self, *words):
        print(f"{time.monotonic() - self.start:6.2f} {self.name}:", *words, flush=True)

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


def client(args):
    """clip-probe client SOCKET NAME START [--copy TEXT|@BYTES] [--serial enter|key|zero] [--read]
    [--seconds N] [--never-write] [--close-unwritten] [--never-read]"""
    path, name, start = args[0], args[1], float(args[2])
    opt, flags, i = {"--serial": "enter", "--seconds": "4"}, set(), 3
    while i < len(args):
        if args[i] in ("--copy", "--serial", "--seconds"):
            opt[args[i]] = args[i + 1]
            i += 2
        else:
            flags.add(args[i])
            i += 1
    text = opt.get("--copy")
    if text and text.startswith("@"):
        text = "x" * int(text[1:])
    c = Wire(path, name, start)
    registry = c.new("wl_registry")
    c.send(1, 1, struct.pack("<I", registry))
    sync = c.new("wl_callback")
    c.send(1, 0, struct.pack("<I", sync))
    listed = False
    while not listed:
        for obj, opcode, body in c.events():
            if obj == registry and opcode == 0:
                iface, at = text_at(body, 4)
                c.globals[iface] = (struct.unpack_from("<I", body)[0], struct.unpack_from("<I", body, at)[0])
            listed = listed or obj == sync
    if "wl_seat" not in c.globals:
        c.log("no wl_seat: no keyboard, so no selection for any client")
        return
    compositor, shm, wm = c.bind("wl_compositor", 4), c.bind("wl_shm", 1), c.bind("xdg_wm_base", 1)
    manager, seat = c.bind("wl_data_device_manager", 3), c.bind("wl_seat", 5)
    surface = c.new("wl_surface")
    c.send(compositor, 0, struct.pack("<I", surface))
    xdg = c.new("xdg_surface")
    c.send(wm, 2, struct.pack("<II", xdg, surface))
    c.send(xdg, 1, struct.pack("<I", c.new("xdg_toplevel")))
    c.send(surface, 6)
    device = c.new("wl_data_device")
    c.send(manager, 1, struct.pack("<II", device, seat))
    side = 64
    memory = os.memfd_create("clip-probe")
    os.ftruncate(memory, side * side * 4)
    pool = c.new("wl_shm_pool")
    c.send(shm, 0, struct.pack("<Ii", pool, side * side * 4), [memory])
    buffer = c.new("wl_buffer")
    c.send(pool, 0, struct.pack("<IiiiiI", buffer, 0, side, side, side * 4, 1))

    keyboard, copied = None, False
    offers, reading, writing = {}, {}, {}

    def copy(serial, why):
        nonlocal copied
        if text is None or copied:
            return
        copied = True
        source = c.new("wl_data_source")
        c.send(manager, 0, struct.pack("<I", source))
        for mime in (UTF8, "text/plain", "UTF8_STRING"):
            c.send(source, 0, text_arg(mime))
        c.send(device, 1, struct.pack("<II", source, serial))
        c.log(f"set_selection, serial {serial} ({why})")

    end = time.monotonic() + float(opt["--seconds"])
    while time.monotonic() < end:
        readable, writable, _ = select.select([c.conn] + list(reading), list(writing), [], 0.1)
        for fd in writable:
            try:
                n = os.write(fd, writing[fd][:65536])
            except BlockingIOError:
                continue
            except BrokenPipeError:
                c.log(f"send: the reader is gone, {len(writing[fd])} bytes not written (EPIPE)")
                n = len(writing[fd])
            writing[fd] = writing[fd][n:]
            if not writing[fd]:
                os.close(fd)
                del writing[fd]
        for fd in readable:
            if fd in reading:
                part = os.read(fd, 65536)
                if part:
                    reading[fd][1].extend(part)
                else:
                    offer, got = reading.pop(fd)
                    os.close(fd)
                    c.log(f"read of offer {offer:#x} ended: {len(got)} bytes {bytes(got[:24])!r}")
        if c.conn not in readable:
            continue
        for obj, opcode, body in c.events():
            kind = c.kind.get(obj, "?")
            if kind == "xdg_wm_base" and opcode == 0:
                c.send(wm, 3, body[:4])
            elif kind == "xdg_surface" and opcode == 0:
                c.send(xdg, 4, body[:4])
                c.send(surface, 1, struct.pack("<Iii", buffer, 0, 0))
                c.send(surface, 2, struct.pack("<iiii", 0, 0, side, side))
                c.send(surface, 6)
            elif kind == "xdg_toplevel" and opcode == 1:
                return
            elif kind == "wl_seat" and opcode == 0:
                if struct.unpack_from("<I", body)[0] & 2 and keyboard is None:
                    keyboard = c.new("wl_keyboard")
                    c.send(seat, 1, struct.pack("<I", keyboard))
            elif kind == "wl_keyboard" and opcode == 0:
                os.close(c.fds.pop(0))
            elif kind == "wl_keyboard" and opcode == 1:
                serial = struct.unpack_from("<I", body)[0]
                c.log(f"keyboard enter, serial {serial}")
                if opt["--serial"] != "key":
                    copy(serial if opt["--serial"] == "enter" else 0, opt["--serial"])
            elif kind == "wl_keyboard" and opcode == 2:
                c.log("keyboard leave")
            elif kind == "wl_keyboard" and opcode == 3:
                serial, _, key, state = struct.unpack_from("<IIII", body)
                c.log(f"key {key} {'down' if state else 'up'}, serial {serial}")
                if state == 1 and opt["--serial"] == "key":
                    copy(serial, "key")
            elif kind == "wl_data_device" and opcode == 0:
                offer = struct.unpack_from("<I", body)[0]
                c.kind[offer], offers[offer] = "wl_data_offer", []
            elif kind == "wl_data_device" and opcode == 5:
                offer = struct.unpack_from("<I", body)[0]
                c.log(f"selection: offer {offer:#x}, types {offers.get(offer)}" if offer else "selection: none")
                mime = next((m for m in READ if m in offers.get(offer, [])), None)
                if mime and "--read" in flags:
                    reader, writer = os.pipe2(os.O_CLOEXEC | os.O_NONBLOCK)
                    c.send(offer, 1, text_arg(mime), [writer])
                    os.close(writer)
                    if "--never-read" in flags:
                        c.log("receive sent; this client never reads")
                    else:
                        reading[reader] = (offer, bytearray())
            elif kind == "wl_data_device":
                c.log(f"device event {opcode} (drag and drop)")
            elif kind == "wl_data_offer" and opcode == 0:
                offers[obj].append(text_at(body, 0)[0])
            elif kind == "wl_data_source" and opcode == 1:
                fd = c.fds.pop(0)
                c.log(f"source send, type {text_at(body, 0)[0]}")
                if "--close-unwritten" in flags:
                    os.close(fd)
                elif "--never-write" not in flags:
                    os.set_blocking(fd, False)
                    writing[fd] = text.encode()
            elif kind == "wl_data_source" and opcode == 2:
                c.log("source cancelled")
                c.send(obj, 1)
            elif kind == "wl_display" and opcode == 0:
                target, code = struct.unpack_from("<II", body)
                c.log(f"PROTOCOL ERROR on {c.kind.get(target)} {target}: {code} {text_at(body, 8)[0]}")
                return


# (seconds after the start, name, arguments) for a client; (seconds, "keys", xdotool arguments);
# (seconds, "tool", command) for a program of wl-clipboard, by its full path.
SCENARIOS = {
    "own": ("one client copies with the serial of its keyboard enter and reads its own selection", [
        (0, "A", ["--copy", "word of A", "--read", "--seconds", "2"])]),
    "two": ("B starts later, takes the keyboard, reads, copies and leaves", [
        (0, "A", ["--copy", "word of A", "--read", "--seconds", "5"]),
        (1, "B", ["--copy", "word of B", "--read", "--seconds", "2"])]),
    "zero": ("a serial that is not newer than the selection's: B is refused and not told", [
        (0, "A", ["--copy", "word of A", "--serial", "zero", "--seconds", "4"]),
        (1, "B", ["--copy", "word of B", "--serial", "zero", "--read", "--seconds", "2"])]),
    "gone": ("the owner has ended; a new client reads what Weston kept", [
        (0, "A", ["--copy", "word of A", "--seconds", "1"]),
        (2, "C", ["--read", "--seconds", "1"])]),
    "keys": ("keys made by xdotool reach the client with serials; copy on the first key", [
        (0, "A", ["--copy", "by key", "--serial", "key", "--read", "--seconds", "3"]),
        (1.5, "keys", ["key", "ctrl+c"])]),
    "stall": ("the owner never writes: the reader gets no byte and no end", [
        (0, "A", ["--copy", "never", "--never-write", "--seconds", "4"]),
        (1, "B", ["--read", "--seconds", "2"])]),
    "close": ("the owner closes the descriptor without writing: an empty read", [
        (0, "A", ["--copy", "closed", "--close-unwritten", "--seconds", "3"]),
        (1, "B", ["--read", "--seconds", "1"])]),
    "large": ("3 MiB to itself while Weston asks for the same bytes", [
        (0, "A", ["--copy", "@3145728", "--read", "--seconds", "2"]),
        (2.5, "C", ["--read", "--seconds", "1"])]),
    "slow": ("3 MiB to a reader that never reads and then ends", [
        (0, "A", ["--copy", "@3145728", "--seconds", "4"]),
        (1, "B", ["--read", "--never-read", "--seconds", "1.5"])]),
    "tools": ("wl-copy and wl-paste of wl-clipboard, if /usr/bin has them", [
        (0, "tool", ["sh", "-c", "printf 'from wl-copy' | /usr/bin/wl-copy"]),
        (1, "A", ["--read", "--seconds", "1"]),
        (2.5, "B", ["--copy", "from the probe", "--seconds", "3"]),
        (3.5, "tool", ["/usr/bin/wl-paste", "-n"]),
        (4.5, "tool", ["/usr/bin/wl-paste", "-l"])]),
}


def weston_args(root):
    # --renderer came with Weston 12; before that the same is --use-pixman.
    usage = subprocess.run(["weston", "--help"], capture_output=True, text=True).stdout
    pixman = "--renderer=pixman" if "--renderer" in usage else "--use-pixman"
    return ["weston", "--backend=x11-backend.so", pixman, "--shell=kiosk-shell.so", "--width=640",
            "--height=480", "--idle-time=0", "--no-config", "--socket=probe", "--log=" + str(root / "weston.log")]


def scenario(name):
    title, steps = SCENARIOS[name]
    print(f"== {name}: {title}", flush=True)
    if name == "tools" and not (os.access("/usr/bin/wl-copy", os.X_OK) and os.access("/usr/bin/wl-paste", os.X_OK)):
        print("   skipped: no /usr/bin/wl-copy and /usr/bin/wl-paste", flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="lgtk-wl-probe.", dir="/tmp") as folder:
        root = Path(folder)
        env = dict(PATH=os.environ["PATH"], HOME=folder, XDG_RUNTIME_DIR=folder,
                   DISPLAY=os.environ["DISPLAY"], XAUTHORITY=os.environ["XAUTHORITY"])
        weston = subprocess.Popen(weston_args(root), cwd=root, env=env)
        running = []
        try:
            end = time.monotonic() + 8
            while not (root / "probe").is_socket():
                if weston.poll() is not None or time.monotonic() > end:
                    print((root / "weston.log").read_text(), file=sys.stderr)
                    raise SystemExit("wl-clip-probe: Weston did not start")
                time.sleep(.05)
            private = dict(env, WAYLAND_DISPLAY="probe")
            start = time.monotonic()
            for at, who, args in steps:
                time.sleep(max(0, start + at - time.monotonic()))
                if who == "keys":
                    subprocess.run(["xdotool", "mousemove", "100", "100"], env=env, check=True)
                    subprocess.run(["xdotool"] + args, env=env, check=True)
                elif who == "tool":
                    # wl-copy stays behind as the owner and keeps its output open: a file, not a pipe.
                    with open(root / "tool.out", "w+") as out:
                        code = subprocess.run(args, env=private, cwd=root, stdout=out,
                                              stderr=subprocess.DEVNULL, timeout=5).returncode
                        out.seek(0)
                        print(f"{time.monotonic() - start:6.2f} {' '.join(args[-2:])}: exit {code},"
                              f" output {out.read().split(chr(10))!r}", flush=True)
                else:
                    running.append(subprocess.Popen(
                        [sys.executable, "-I", __file__, "client", str(root / "probe"), who, str(start)] + args,
                        env=private, cwd=root))
            for process in running:
                process.wait(timeout=20)
        finally:
            for process in running + [weston]:
                if process.poll() is None:
                    process.terminate()
                    process.wait()


def main():
    if sys.argv[1:2] == ["client"]:
        return client(sys.argv[2:])
    display = os.environ.get("DISPLAY")
    if not display or os.environ.get("LGTK_XVFB") != f"{display}:{os.environ.get('XAUTHORITY')}":
        raise SystemExit("wl-clip-probe: requires scripts/with-xvfb.sh")
    for tool in ("weston", "xdotool"):
        if not shutil.which(tool):
            print(f"wl-clip-probe: {tool} not found, skipped")
            return
    names = sys.argv[1:] or list(SCENARIOS)
    unknown = [n for n in names if n not in SCENARIOS]
    if unknown:
        raise SystemExit(f"wl-clip-probe: unknown scenario {unknown[0]}; one of {' '.join(SCENARIOS)}")
    for name in names:
        scenario(name)


main()

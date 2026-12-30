"""Private native driver test. Fixed little-endian wire fixture (Plan §4.10)."""

import array
import os
import select
import socket
import struct
import subprocess
import sys
import time


def words(*values):
    return struct.pack("<" + "I" * len(values), *values)


def packet(obj, opcode, body=b""):
    return struct.pack("<IHH", obj, opcode, 8 + len(body)) + body


def request(conn, pool=13):
    data = bytearray()
    fds = []
    try:
        size = 8
        while len(data) < size:
            part, anc, flags, _ = conn.recvmsg(size - len(data), socket.CMSG_SPACE(4))
            for level, kind, payload in anc:
                assert (level, kind) == (socket.SOL_SOCKET, socket.SCM_RIGHTS)
                fds.extend(array.array("i", payload))
            assert part and not flags & socket.MSG_CTRUNC
            data.extend(part)
            if len(data) == 8:
                obj, op, size = struct.unpack("<IHH", data)
                assert size >= 8 and size % 4 == 0
        body = data[8:]
        if (obj, op) == (6, 0):  # wl_shm.create_pool
            assert body == words(pool, 8192) and len(fds) == 1
            assert os.fstat(fds[0]).st_size == 8192
            pixels = os.pread(fds[0], 8192, 0)
            assert len(pixels) == 8192 and pixels[4096:] == bytes(4096)
            return obj, op, pixels[:4096]
        assert not fds
        return obj, op, body
    finally:
        for fd in fds:
            os.close(fd)


def until_commit(conn, pool=13):
    requests = []
    for _ in range(24):
        obj, op, data = request(conn, pool)
        if (obj, op) == (8, 6):  # wl_surface.commit
            assert not data
            return requests
        requests.append((obj, op, data))
    raise RuntimeError("missing surface commit")


def exercise(conn, corrupt):
    conn.settimeout(6)
    assert request(conn) == (1, 1, words(2))
    assert request(conn) == (1, 0, words(3))
    # No delete_id. Registry IDs follow the same allocation order as the
    # pure loop test. The second run must establish its own fresh mapping.
    # Only it has the global for the shapes of the pointer (cursor-shape-v1.xml),
    # so the first one shows that nothing changes without it.
    globals_ = [(b"wl_compositor", 6), (b"xdg_wm_base", 6), (b"wl_shm", 6), (b"wl_seat", 6)]
    if corrupt:
        pointer, keyboard, pool = 11, 12, 13
    else:
        globals_.append((b"wp_cursor_shape_manager_v1", 2))
        manager, pointer, keyboard, device, pool = 11, 12, 13, 14, 15
    for i, (name, version) in enumerate(globals_, 41):
        text = name + b"\0"
        body = words(i, len(text)) + text + bytes(-len(text) % 4) + words(version)
        conn.sendall(packet(2, 0, body))
    conn.sendall(packet(3, 0, words(100)))
    opening = until_commit(conn)
    assert (4, 0, words(8)) in opening and (9, 1, words(10)) in opening
    if not corrupt:
        # wl_registry.bind follows the first commit, in version 1.
        name = b"wp_cursor_shape_manager_v1\0"
        assert request(conn) == (2, 0, words(45, len(name)) + name + bytes(-len(name) % 4) + words(1, manager))
    conn.sendall(packet(6, 0, words(0)) + packet(7, 0, words(3)) + packet(9, 0, words(27)))
    posted = until_commit(conn, pool)
    assert (7, 0, words(pointer)) in posted and (7, 1, words(keyboard)) in posted
    assert corrupt or (manager, 1, words(device, pointer)) in posted
    assert (9, 4, words(27)) in posted and (8, 1, words(pool + 1, 0, 0)) in posted
    [pixels] = [b for obj, op, b in posted if (obj, op) == (6, 0)]
    assert len(pixels) == 4096 and pixels[3::4] == bytes([255]) * 1024
    assert len(set(pixels[0::4])) > 2  # Anti-aliased glyph on an opaque backing.
    assert (8, 9, words(0, 0, 32, 32)) in posted
    keymap = b"xkb_keymap { xkb_keycodes { <AC01>=38; }; xkb_symbols { key <AC01> {[a,A]}; }; };\0"
    fd = os.memfd_create("test-xkb")
    try:
        assert os.write(fd, keymap) == len(keymap)
        header = packet(keyboard, 0, words(1, len(keymap)))
        first = packet(0, 0) if corrupt else header[:3]
        rights = [(socket.SOL_SOCKET, socket.SCM_RIGHTS, array.array("i", [fd]))]
        assert conn.sendmsg([first], rights) == len(first)
    finally:
        os.close(fd)
    if not corrupt:
        # wl_pointer.enter in the middle, then the end of its group.
        over = packet(pointer, 0, words(77, 8, 16 * 256, 16 * 256)) + packet(pointer, 5)
        conn.sendall(header[3:] + over)
        assert request(conn) == (device, 1, words(77, 4))  # set_shape: the hand
        conn.sendall(packet(pointer, 1, words(78, 8)) + packet(pointer, 5) +
                     packet(pointer, 0, words(79, 8, 16 * 256, 16 * 256)) + packet(pointer, 5))
        assert request(conn) == (device, 1, words(79, 4))
        enter = packet(keyboard, 1, words(2, 8, 0))
        press = packet(keyboard, 3, words(3, 4, 30, 1))
        conn.sendall(enter + press)
        assert request(conn) == (10, 9, b"")  # xdg_toplevel.set_maximized
        conn.sendall(packet(10, 0, words(32, 32, 4, 1)) + packet(9, 0, words(28)))
        assert request(conn) == (9, 4, words(28))
        conn.sendall(packet(pool + 1, 0) + packet(10, 1))
        closing = []
        for _ in range(20):
            closing.append(request(conn))
            if closing[-1] == (5, 0, b""):  # xdg_wm_base.destroy
                break
        else:
            raise RuntimeError("missing shell teardown")
        # Device, manager, then wl_pointer.release.
        assert closing[:3] == [(device, 0, b""), (manager, 0, b""), (pointer, 1, b"")]
    assert conn.recv(1) == b""  # Endpoint cleanup on both paths.


# As libxkbcommon 1.12 and later write it, with numbers and two groups. The other keymaps have names.
NUMBERS = (b'xkb_keymap {\nxkb_keycodes "evdev" {\n\tminimum = 8;\n\t<AB04> = 55;\n\t<AB05> = 56;\n};\n\n'
           b'xkb_symbols "pc_us_ru" {\n\tname[1]="English \\0042US\\0042";\n\tname[2]="Russian";\n\n'
           b'\tkey <AB04> {\n\t\ttype[2]= "ALPHABETIC",\n\t\trepeat= Yes,\n'
           b'\t\tsymbols[1]= [ 0x76, 0x56 ],\n\t\tactions[1]= [ NoAction(), SetMods(modifiers=Shift) ],\n'
           b'\t\tsymbols[2]= [ 0x6cd, 0x6ed ],\n\t\tactions[2]= [ NoAction(), NoAction() ]\n\t};\n'
           b'\tkey <AB05> {\t[ 0x62, {0x42,0x43} ] };\n};\n\n};\n\0')
# Neither key says whether it repeats.
HELD = (b'xkb_keymap { xkb_keycodes { <AC01>=38; <LFSH>=50; }; '
        b'xkb_symbols { key <AC01> {[a,A]}; key <LFSH> {[Shift_L]}; }; };\0')
TEXT = "text/plain;charset=utf-8"
LONG = "0123456789abcd\u00e9".encode() * 196608
WINDOW = 2.0  # Limits.activationWindow of the client


def string(text):
    data = text.encode() + b"\0"
    return words(len(data)) + data + bytes(-len(data) % 4)


class Clipboard:
    """The compositor of the third, fourth and fifth session: a seat, a data device, and the programs on the other side."""

    def __init__(self, conn, proc):
        self.conn, self.proc = conn, proc
        self.names = {2: "wl_registry"}
        self.offers = 0xfeffffff  # the next one is the first of the server
        self.serial = 10
        self.lines = b""
        conn.settimeout(6)

    def request(self):
        """The next request as interface, number, body and descriptors. Remember the objects it makes."""
        data, fds, size = bytearray(), [], 8
        while len(data) < size:
            part, anc, flags, _ = self.conn.recvmsg(size - len(data), socket.CMSG_SPACE(4))
            for _, _, payload in anc:
                fds.extend(array.array("i", payload))
            assert part and not flags & socket.MSG_CTRUNC, f"client: {self.proc.wait(timeout=6)}"
            data.extend(part)
            if len(data) == 8:
                obj, op, size = struct.unpack("<IHH", data)
        body = bytes(data[8:])
        name = self.names.get(obj, str(obj))
        first = struct.unpack("<I", body[:4])[0] if len(body) >= 4 else 0
        made = {("wl_seat", 1): "wl_keyboard", ("wl_compositor", 0): "wl_surface",
                ("xdg_wm_base", 2): "xdg_surface", ("xdg_surface", 1): "xdg_toplevel",
                ("wl_data_device_manager", 0): "wl_data_source",
                ("wl_data_device_manager", 1): "wl_data_device"}.get((name, op))
        if (name, op) == ("wl_registry", 0):
            length = struct.unpack("<I", body[4:8])[0]
            made, first = body[8:7 + length].decode(), struct.unpack("<I", body[-4:])[0]
        if made:
            self.names[first] = made
        if (name, op) == ("wl_shm", 0):
            os.close(fds.pop())
        return name, op, body, fds

    def until(self, name, op):
        for _ in range(60):
            found = self.request()
            if found[:2] == (name, op):
                return found
            assert not found[3], found
        raise RuntimeError(f"no {name}.{op}")

    def id(self, name):
        return max(i for i, n in self.names.items() if n == name)

    def event(self, name, op, body=b"", fds=()):
        data = packet(self.id(name), op, body)
        rights = [(socket.SOL_SOCKET, socket.SCM_RIGHTS, array.array("i", fds))] if fds else []
        assert self.conn.sendmsg([data], rights) == len(data)

    def start(self, keymap):
        for i, (name, version) in enumerate([("wl_compositor", 6), ("xdg_wm_base", 6), ("wl_shm", 1),
                                             ("wl_seat", 6), ("wl_data_device_manager", 3)], 41):
            self.event("wl_registry", 0, words(i) + string(name) + words(version))
        self.conn.sendall(packet(3, 0, words(100)))
        self.until("wl_surface", 6)
        self.until("wl_data_device_manager", 1)
        self.event("wl_shm", 0, words(0))
        self.event("wl_seat", 0, words(2))
        self.event("xdg_surface", 0, words(27))
        self.until("wl_surface", 6)
        fd = os.memfd_create("test-xkb")
        os.write(fd, keymap)
        self.event("wl_keyboard", 0, words(1, len(keymap)), [fd])
        os.close(fd)
        self.event("wl_keyboard", 1, words(2, self.id("wl_surface"), 0))

    def key(self, code):
        self.serial += 2
        self.event("wl_keyboard", 3, words(self.serial, 9, code, 1))
        self.event("wl_keyboard", 3, words(self.serial + 1, 9, code, 0))

    def offer(self):
        self.offers += 1
        self.names[self.offers] = "wl_data_offer"
        self.event("wl_data_device", 0, words(self.offers))
        self.event("wl_data_offer", 0, string("text/html"))
        self.event("wl_data_offer", 0, string(TEXT))
        self.event("wl_data_device", 5, words(self.offers))

    def paste(self):
        """The program asks for the text of the offer. Give the write end of its pipe."""
        self.key(47)
        _, _, body, [fd] = self.until("wl_data_offer", 1)
        assert body == string(TEXT)
        return fd

    def copy(self):
        self.key(48)
        self.until("wl_data_device_manager", 0)
        types = [self.until("wl_data_source", 0)[2] for _ in range(5)]
        assert types[0] == string(TEXT)
        assert self.until("wl_data_device", 1)[2] == words(self.id("wl_data_source"), self.serial)

    def send(self, fd):
        self.event("wl_data_source", 1, string(TEXT), [fd])
        os.close(fd)

    def reader(self):
        out, back = os.pipe()
        self.send(back)
        return out

    def line(self):
        """The next line of the program."""
        while b"\n" not in self.lines:
            ready, _, _ = select.select([self.proc.stdout], [], [], 6)
            assert ready, "the program is silent"
            part = os.read(self.proc.stdout.fileno(), 65536)
            assert part, "the program has ended"
            self.lines += part
        line, self.lines = self.lines.split(b"\n", 1)
        return line.decode()

    def heard(self, text):
        line = self.line()
        assert line == "heard " + text, line

    def silent(self, seconds):
        assert not self.lines and not select.select([self.proc.stdout], [], [], seconds)[0], "a line"

    def open(self):
        return len(os.listdir(f"/proc/{self.proc.pid}/fd"))

    def closed(self, count):
        """Every descriptor of a transfer goes back."""
        limit = time.monotonic() + 6
        while self.open() != count:
            assert time.monotonic() < limit, (self.open(), count)
            time.sleep(0.01)


def gather(fds):
    """Read all of them at once to their ends."""
    texts = {fd: bytearray() for fd in fds}
    left = set(fds)
    while left:
        ready, _, _ = select.select(left, [], [], 6)
        assert ready, "a stalled writer"
        for fd in ready:
            part = os.read(fd, 65536)
            texts[fd] += part
            if not part:
                left.remove(fd)
                os.close(fd)
    return [bytes(texts[fd]) for fd in fds]


def clipboard(conn, proc):
    c = Clipboard(conn, proc)
    c.start(NUMBERS)
    c.offer()
    # A text in two parts, then an owner that closes at once.
    fd = c.paste()
    os.write(fd, b"two ")
    c.silent(0.1)
    # Not earlier: the program closes its own copy of the write end only after it has sent it.
    count = c.open() - 1  # without the pipe of this read
    os.write(fd, b"parts")
    os.close(fd)
    c.heard("two parts")
    os.close(c.paste())
    c.heard("")
    c.closed(count)
    # Two readers of the program's text at once.
    c.copy()
    assert gather([c.reader(), c.reader()]) == [LONG, LONG]
    # The program is offered its own text. Its loop writes and reads the same pipe.
    c.offer()
    fd = c.paste()
    begin = time.monotonic()
    c.send(fd)
    c.heard("long")
    took = time.monotonic() - begin
    c.closed(count)
    # A reader that goes away in the middle, and one whose descriptor cannot be written.
    fd = c.reader()
    assert os.read(fd, 1000) == LONG[:1000]
    os.close(fd)
    c.send(os.open("/dev/null", os.O_RDONLY))
    # A reader that never reads, while the program serves another one.
    stalled = c.reader()
    assert gather([c.reader()]) == [LONG]
    # `send` after `cancelled`: the source is gone, so the reader sees the end.
    c.event("wl_data_source", 2)
    c.until("wl_data_source", 1)
    assert gather([c.reader()]) == [b""]
    # An owner that never writes. The program hears nothing, and the next paste works.
    c.offer()
    fd = c.paste()
    begin = time.monotonic()
    c.silent(WINDOW / 2)
    c.closed(count)  # The stalled reader has lost its text by now as well.
    assert WINDOW / 2 < time.monotonic() - begin < WINDOW + 2
    os.close(fd)
    os.close(stalled)
    fd = c.paste()
    os.write(fd, b"still here")
    os.close(fd)
    c.heard("still here")
    c.closed(count)
    # The window closes with a read and a write open. The first one is refused.
    c.copy()
    c.offer()
    fd = c.paste()
    out = c.reader()
    assert os.read(out, 1) == LONG[:1]
    c.event("xdg_toplevel", 1)
    while c.request()[:2] != ("xdg_wm_base", 0):
        pass
    assert conn.recv(1) == b""
    while os.read(out, 65536):
        pass
    try:
        os.write(fd, b"x")
        raise RuntimeError("the pipe of the read is still open")
    except BrokenPipeError:
        pass
    os.close(fd)
    os.close(out)
    # The reader that left, the descriptor that cannot be written, the reader and the owner that
    # stalled, and the read of the window.
    line = c.line()
    assert line == "refused 5, code 0, disconnected false", line
    return took


def held(conn, proc):
    """Hold keys. Times have wide upper bounds, for a loaded machine. After an end nothing may come."""
    c = Clipboard(conn, proc)
    c.start(HELD)
    a, shift, quiet = 30, 42, 0.8

    def key(code, state):
        c.serial += 1
        c.event("wl_keyboard", 3, words(c.serial, 9, code, state))

    def info(rate, delay):
        c.event("wl_keyboard", 5, words(rate, delay))

    def press(rate, delay, count):
        """The key goes down and repeats `count` times. Give the seconds that this took."""
        begin = time.monotonic()
        key(a, 1)
        assert c.line() == f"down {a}"
        for _ in range(count):
            assert c.line() == f"again {a}"
        took = time.monotonic() - begin
        # The client starts to count after `begin`, and each interval from the repeat before.
        least = delay / 1000 + (count - 1) / rate
        assert least - 0.01 <= took < least + 4, (took, least)
        return took

    def rest():
        """The lines that were on their way."""
        lines = []
        while c.lines or select.select([proc.stdout], [], [], 0)[0]:
            lines.append(c.line())
        return lines

    def release():
        key(a, 0)
        # Repeats from before the release may be on their way.
        while (line := c.line()) != f"up {a}":
            assert line == f"again {a}", line
        c.silent(quiet)

    info(20, 300)
    first = press(20, 300, 1)
    release()
    many = press(20, 300, 10)
    release()
    # Without the focus.
    press(20, 300, 2)
    c.event("wl_keyboard", 2, words(3, c.id("wl_surface")))
    c.event("xdg_wm_base", 0, words(5))
    assert c.until("xdg_wm_base", 3)[2] == words(5)
    time.sleep(0.3)
    assert all(line in (f"again {a}", f"up {a}") for line in rest())
    c.silent(quiet)
    c.event("wl_keyboard", 1, words(4, c.id("wl_surface"), 0))
    # Shift does not repeat, and at rate 0 nothing does.
    key(shift, 1)
    assert c.line() == f"down {shift}"
    c.silent(quiet)
    key(shift, 0)
    assert c.line() == f"up {shift}"
    info(0, 300)
    key(a, 1)
    assert c.line() == f"down {a}"
    c.silent(quiet)
    release()
    # The window closes while the key is held.
    info(20, 300)
    press(20, 300, 2)
    c.event("xdg_toplevel", 1)
    while c.request()[:2] != ("xdg_wm_base", 0):
        pass
    assert conn.recv(1) == b""
    return first, many


def late(conn, proc):
    """Threads of the program answer its effects."""
    c = Clipboard(conn, proc)
    c.start(NUMBERS)
    # Nothing else happens, so the thread of the loop sleeps until the answer.
    c.key(47)
    assert c.line() == "asked"
    begin = time.monotonic()
    count = c.line()
    assert count == "pauses 0", count
    assert c.line() == "got 42"
    took = time.monotonic() - begin
    assert 0.25 < took < 3, took
    c.silent(0.2)  # The second answer and the stranger bring nothing.
    # Input goes on beside a question.
    c.key(47)
    assert c.line() == "asked"
    c.key(48)
    assert c.line() == "key"
    assert c.line() == "got 43"
    # The queue takes 4096 answers and no more, and the window works after that.
    c.key(48)
    line = c.line()
    assert line == "taken 4096, full 904", line
    c.key(48)
    assert c.line() == "key"
    # This answer is behind those of the flood, so they are all counted.
    c.key(47)
    assert c.line() == "asked"
    assert c.line() == "got 44"
    # The window closes while a question waits.
    c.key(47)
    assert c.line() == "asked"
    c.event("xdg_toplevel", 1)
    while c.request()[:2] != ("xdg_wm_base", 0):
        pass
    assert conn.recv(1) == b""
    # Two beside the first question, and the strangers of the flood.
    line = c.line()
    assert line == "refused 4098, code 0, dropped true, one run true", line
    return took


if __name__ == "__main__":
    root = sys.argv[1]
    path = os.path.join(root, "display")
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
        listener.bind(path)
        listener.listen(1)
        listener.settimeout(6)
        with subprocess.Popen([os.path.join(root, "client"), path], stdout=subprocess.PIPE) as proc:
            try:
                for corrupt in (True, False):
                    conn, _ = listener.accept()
                    with conn:
                        exercise(conn, corrupt)
                conn, _ = listener.accept()
                with conn:
                    took = clipboard(conn, proc)
                conn, _ = listener.accept()
                with conn:
                    first, many = held(conn, proc)
                conn, _ = listener.accept()
                with conn:
                    answered = late(conn, proc)
                assert proc.wait(timeout=6) == 0
            finally:
                if proc.poll() is None:
                    proc.kill()
    print("Wayland driver: mapped frame, keymap, activation, maximize confirmation, pointer shapes and both cleanup paths OK")
    print(f"Wayland driver: copy and paste, readers and owners that stall or leave, every descriptor closed OK "
          f"(3 MiB to itself in {took * 1000:.0f} ms)")
    print(f"Wayland driver: a held key repeats and stops with release, focus and window, Shift and rate 0 do not OK "
          f"(delay 300 ms: first after {first * 1000:.0f} ms; 20 a second: ten after {many * 1000:.0f} ms, at least 750)")
    print(f"Wayland driver: late answers arrive and wake a sleeping loop, 4096 of a flood are taken, none after the end OK "
          f"(300 ms: after {answered * 1000:.0f} ms)")

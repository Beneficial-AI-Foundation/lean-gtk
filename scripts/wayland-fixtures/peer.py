"""Private native driver test. Fixed little-endian wire fixture (Plan §4.10)."""

import array
import os
import socket
import struct
import subprocess
import sys


def words(*values):
    return struct.pack("<" + "I" * len(values), *values)


def packet(obj, opcode, body=b""):
    return struct.pack("<IHH", obj, opcode, 8 + len(body)) + body


def request(conn):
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
            assert body == words(13, 8192) and len(fds) == 1
            assert os.fstat(fds[0]).st_size == 8192
            pixels = os.pread(fds[0], 8192, 0)
            assert len(pixels) == 8192 and pixels[4096:] == bytes(4096)
            return obj, op, pixels[:4096]
        assert not fds
        return obj, op, body
    finally:
        for fd in fds:
            os.close(fd)


def until_commit(conn):
    requests = []
    for _ in range(24):
        obj, op, data = request(conn)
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
    for i, name in enumerate([b"wl_compositor", b"xdg_wm_base", b"wl_shm", b"wl_seat"], 41):
        text = name + b"\0"
        body = words(i, len(text)) + text + bytes(-len(text) % 4) + words(6)
        conn.sendall(packet(2, 0, body))
    conn.sendall(packet(3, 0, words(100)))
    opening = until_commit(conn)
    assert (4, 0, words(8)) in opening and (9, 1, words(10)) in opening
    conn.sendall(packet(6, 0, words(0)) + packet(7, 0, words(3)) + packet(9, 0, words(27)))
    posted = until_commit(conn)
    assert (9, 4, words(27)) in posted and (8, 1, words(14, 0, 0)) in posted
    [pixels] = [b for obj, op, b in posted if (obj, op) == (6, 0)]
    assert len(pixels) == 4096 and pixels[3::4] == bytes([255]) * 1024
    assert len(set(pixels[0::4])) > 2  # Anti-aliased glyph on an opaque backing.
    assert (8, 9, words(0, 0, 32, 32)) in posted
    keymap = b"xkb_keymap { xkb_keycodes { <AC01>=38; }; xkb_symbols { key <AC01> {[a,A]}; }; };\0"
    fd = os.memfd_create("test-xkb")
    try:
        assert os.write(fd, keymap) == len(keymap)
        header = packet(12, 0, words(1, len(keymap)))
        first = packet(0, 0) if corrupt else header[:3]
        rights = [(socket.SOL_SOCKET, socket.SCM_RIGHTS, array.array("i", [fd]))]
        assert conn.sendmsg([first], rights) == len(first)
    finally:
        os.close(fd)
    if not corrupt:
        enter = packet(12, 1, words(2, 8, 0))
        press = packet(12, 3, words(3, 4, 30, 1))
        conn.sendall(header[3:] + enter + press)
        assert request(conn) == (10, 9, b"")  # xdg_toplevel.set_maximized
        conn.sendall(packet(10, 0, words(32, 32, 4, 1)) + packet(9, 0, words(28)))
        assert request(conn) == (9, 4, words(28))
        conn.sendall(packet(14, 0) + packet(10, 1))
        for _ in range(16):
            if request(conn) == (5, 0, b""):  # xdg_wm_base.destroy
                break
        else:
            raise RuntimeError("missing shell teardown")
    assert conn.recv(1) == b""  # Endpoint cleanup on both paths.


root = sys.argv[1]
path = os.path.join(root, "display")
with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
    listener.bind(path)
    listener.listen(1)
    listener.settimeout(6)
    with subprocess.Popen([os.path.join(root, "client"), path]) as proc:
        try:
            for corrupt in (True, False):
                conn, _ = listener.accept()
                with conn:
                    exercise(conn, corrupt)
            assert proc.wait(timeout=6) == 0
        finally:
            if proc.poll() is None:
                proc.kill()
print("Wayland driver: mapped frame, keymap, activation, maximize confirmation and both cleanup paths OK")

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
print("Wayland driver: mapped frame, keymap, activation, maximize confirmation, pointer shapes and both cleanup paths OK")

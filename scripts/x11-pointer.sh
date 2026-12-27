#!/usr/bin/env bash
# The shape of the mouse pointer with the real X11 driver on a private display (Plan.md §3.4, §4.10
# B-4; docs/requests-plan.md §5.4). Linux only. Tests/Driver/PointerLive.lean is the program.
# The cursor is read back from the server itself, as a picture (XFixes GetCursorImage), and compared
# with the same cursor made by this script. Never uses the caller's $DISPLAY.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "x11-pointer: needs Linux, skipping"
  exit 0
fi
for tool in python3 xauth xdotool; do
  if ! command -v "$tool" >/dev/null; then
    echo "x11-pointer: missing $tool (install python3, xauth and xdotool)" >&2
    exit 127
  fi
done

# As in scripts/x11-late-effect.sh: the archive holds every toolkit module and C object.
lake build LeanGtk:static +Tests.Driver.PointerLive:o
dir="$(mktemp -d /tmp/lgtk-pointer.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
lake env leanc .lake/build/ir/Tests/Driver/PointerLive.c.o.export -o "$dir/live" \
  .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
scripts/with-xvfb.sh python3 -I - "$dir/live" <<'PY'
import os
import re
import socket
import struct
import subprocess
import sys
import time

# Glyphs of the cursor font, as in Backend/X11/Cursor.lean.
GLYPHS = {"pointer": 60, "text": 152, "crosshair": 34, "wait": 150, "move": 52, "help": 92}


class Server:
    """The few requests that this test needs, on a connection of its own."""

    def __init__(self):
        number = int(re.fullmatch(r":(\d+)(\.\d+)?", os.environ["DISPLAY"]).group(1))
        out = subprocess.check_output(["xauth", "-f", os.environ["XAUTHORITY"], "list"], text=True)
        cookie = bytes.fromhex(next(line.split()[2] for line in out.splitlines()
                                    if line.split()[0].endswith(f":{number}")))
        self.sock = socket.socket(socket.AF_UNIX)
        self.sock.settimeout(10)
        self.sock.connect(f"/tmp/.X11-unix/X{number}")
        name = b"MIT-MAGIC-COOKIE-1"
        self.sock.sendall(struct.pack("<BxHHHH2x", 0x6C, 11, 0, len(name), len(cookie)) +
                          self.pad(name) + self.pad(cookie))
        status, words = struct.unpack("<B5xH", self.read(8))
        setup = self.read(4 * words)
        if status != 1:
            raise SystemExit("x11-pointer: the server refused the connection")
        self.base = struct.unpack_from("<I", setup, 4)[0]
        vendor, formats = struct.unpack_from("<H", setup, 16)[0], setup[21]
        self.root = struct.unpack_from("<I", setup, 32 + (vendor + 3) // 4 * 4 + 8 * formats)[0]
        self.fixes = self.ask(98, 0, struct.pack("<H2x", 6) + self.pad(b"XFIXES"))[9]
        if not self.fixes:
            raise SystemExit("x11-pointer: the server has no XFIXES")
        self.ask(self.fixes, 0, struct.pack("<II", 4, 0))

    @staticmethod
    def pad(b):
        return b + bytes(-len(b) % 4)

    def read(self, n):
        b = b""
        while len(b) < n:
            part = self.sock.recv(n - len(b))
            if not part:
                raise SystemExit("x11-pointer: the server closed the connection")
            b += part
        return b

    def send(self, major, data, body=b""):
        self.sock.sendall(struct.pack("<BBH", major, data, 1 + len(body) // 4) + body)

    def ask(self, major, data, body=b""):
        """Send, and wait for the reply. No events are selected, so only MappingNotify can
        come in between, when xdotool types."""
        self.send(major, data, body)
        head = self.read(32)
        while head[0] & 127 == 34:
            head = self.read(32)
        if head[0] != 1:
            raise SystemExit(f"x11-pointer: expected a reply to {major}, got {head.hex()}")
        return head + self.read(4 * struct.unpack_from("<I", head, 4)[0])

    def shown(self):
        """Size, hot spot and pixels of the cursor on the screen."""
        reply = self.ask(self.fixes, 4)
        w, h, x, y = struct.unpack_from("<HHHH", reply, 12)
        return w, h, x, y, reply[32:32 + 4 * w * h]

    def reference(self):
        """The picture of each cursor, shown for a moment with a grab."""
        font = self.base | 1
        self.send(45, 0, struct.pack("<IH2x", font, 6) + self.pad(b"cursor"))
        found = {}
        for i, (name, glyph) in enumerate(GLYPHS.items()):
            cursor = self.base | (i + 2)
            self.send(94, 0, struct.pack("<IIIHHHHHHHH", cursor, font, font, glyph, glyph + 1,
                                         0, 0, 0, 65535, 65535, 65535))
            grab = self.ask(26, 0, struct.pack("<IHBBIII", self.root, 0, 1, 1, 0, cursor, 0))
            if grab[1]:
                raise SystemExit("x11-pointer: could not grab the pointer")
            found[name] = self.shown()
            self.ask(43, 0)
            self.send(27, 0, struct.pack("<I", 0))
        self.ask(43, 0)
        return found


def xdo(*args):
    return subprocess.run(["xdotool", *args], check=True, capture_output=True, text=True,
                          timeout=10).stdout


def expect(what, picture):
    deadline = time.monotonic() + 5
    while server.shown() != picture:
        if proc.poll() is not None:
            raise SystemExit(f"x11-pointer: the program ended with {proc.returncode}")
        if time.monotonic() >= deadline:
            now = [name for name, x in shapes.items() if x == server.shown()]
            raise SystemExit(f"FAIL {what}: the server shows {now or 'another cursor'}")
        time.sleep(0.02)
    print(f"  ok {what}", flush=True)


server = Server()
xdo("mousemove", "1200", "700")
shapes = server.reference()
shapes["arrow"] = server.shown()
if len(set(shapes.values())) != len(shapes):
    raise SystemExit("x11-pointer: two cursors look the same, so the test would prove nothing")
proc = subprocess.Popen([sys.argv[1]])
try:
    window = xdo("search", "--sync", "--onlyvisible", "--name", "^Pointer$").split()
    if len(window) != 1:
        raise SystemExit(f"x11-pointer: expected one window, got {window}")

    def move(x, y):
        xdo("mousemove", "--window", window[0], str(x), str(y))

    move(200, 100)
    expect("the plain area has the cursor of the desktop", shapes["arrow"])
    move(20, 100)
    expect("the left half of the drawn view: pointer", shapes["pointer"])
    move(60, 100)
    expect("the right half of the same view: crosshair", shapes["crosshair"])
    move(120, 20)
    expect("the text field: text", shapes["text"])
    move(20, 20)
    expect("pointer again", shapes["pointer"])
    move(200, 100)
    expect("the arrow again", shapes["arrow"])
    xdo("click", "1")
    expect("after 60 frames with other shapes the last one: help", shapes["help"])
    move(20, 20)
    expect("pointer after the animation", shapes["pointer"])
    xdo("mousemove", "1200", "700")
    expect("outside the window: the desktop", shapes["arrow"])
    move(20, 20)
    expect("and back", shapes["pointer"])
    xdo("key", "Escape")
    if proc.wait(timeout=10):
        raise SystemExit(f"x11-pointer: the program ended with {proc.returncode}")
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()
if server.shown() != shapes["arrow"]:
    raise SystemExit("x11-pointer: the cursor outlived its window")
PY
echo "x11-pointer: ok"

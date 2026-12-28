#!/usr/bin/env bash
# AltGr, a second and a third layout and a change of the layout, typed into a text field with the real X11
# driver on a private display (Plan.md §4.10 B-6; docs/requests-plan-2.md §4.2, issue #48). Linux
# only. Tests/Driver/KeysLive.lean is the program; its title is the text of the field.
# Keys are pressed by keycode through XTest. Never uses the caller's $DISPLAY.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "x11-keys: needs Linux, skipping"
  exit 0
fi
if ! command -v setxkbmap >/dev/null; then
  echo "x11-keys: setxkbmap not found (install x11-xkb-utils), skipping"
  exit 0
fi
for tool in python3 xdotool; do
  if ! command -v "$tool" >/dev/null; then
    echo "x11-keys: missing $tool (install python3 and xdotool)" >&2
    exit 127
  fi
done

# As in scripts/x11-late-effect.sh: the archive holds every toolkit module and C object.
lake build LeanGtk:static +Tests.Driver.KeysLive:o
dir="$(mktemp -d /tmp/lgtk-keys.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
lake env leanc .lake/build/ir/Tests/Driver/KeysLive.c.o.export -o "$dir/live" \
  .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
scripts/with-xvfb.sh python3 -I - "$dir/live" <<'PY'
import ctypes as c
import subprocess
import sys
import time

I, U, D = c.c_int, c.c_ulong, c.c_void_p
xlib, xtest = c.CDLL("libX11.so.6"), c.CDLL("libXtst.so.6")


def bind(lib, name, result, *args):
    f = getattr(lib, name)
    f.argtypes, f.restype = args, result
    return f


fake = bind(xtest, "XTestFakeKeyEvent", I, D, c.c_uint, I, U)
lock = bind(xlib, "XkbLockGroup", I, D, c.c_uint, c.c_uint)
sync = bind(xlib, "XSync", I, D, I)
remap = bind(xlib, "XChangeKeyboardMapping", I, D, I, I, c.POINTER(U), I)
# This connection stays open to the end. Xvfb takes back its first layout when the last client
# leaves. Xlib turns XKB on for itself; each program below has its own connection.
peer = bind(xlib, "XOpenDisplay", D, c.c_char_p)(None)
if not peer:
    raise SystemExit("x11-keys: cannot open the private display")

# The right Alt key is AltGr in "de" and Alt in "us". Key 92 is ISO_Level3_Shift in every layout.
ESC, SHIFT, ALTGR, LEVEL3 = 9, 50, 108, 92
KEY2, KEY7, Q, E = 11, 16, 24, 26


def press(*codes):
    for code in codes:
        fake(peer, code, 1, 0)
    for code in reversed(codes):
        fake(peer, code, 0, 0)
    sync(peer, 0)


def layout(names):
    subprocess.run(["setxkbmap", names], check=True, timeout=10)


def group(n):
    if not lock(peer, 0x100, n):
        raise SystemExit("x11-keys: the server has no XKB")
    sync(peer, 0)


def xdo(*args):
    return subprocess.run(["xdotool", *args], check=True, capture_output=True, text=True,
                          timeout=10).stdout.strip()


class Field:
    """One program with an empty field that has the focus."""

    def __init__(self, names):
        layout(names)
        self.text, self.proc = "", subprocess.Popen([sys.argv[1]])
        self.window = xdo("search", "--sync", "--onlyvisible", "--name", "^Keys: $")
        if not self.window.isdecimal():
            raise SystemExit(f"x11-keys: expected one window, got {self.window!r}")
        xdo("windowfocus", "--sync", self.window, "mousemove", "--window", self.window, "100", "20",
            "click", "1")

    def __enter__(self):
        return self

    def types(self, what, more, *codes):
        press(*codes)
        self.text += more
        deadline = time.monotonic() + 8
        while (title := xdo("getwindowname", self.window)) != "Keys: " + self.text:
            if self.proc.poll() is not None:
                raise SystemExit(f"FAIL {what}: the program ended with {self.proc.returncode}")
            if time.monotonic() >= deadline:
                raise SystemExit(f"FAIL {what}: expected {self.text!r}, the title is {title!r}")
            time.sleep(0.02)
        print(f"  ok {what}: {more}", flush=True)

    def __exit__(self, kind, value, trace):
        try:
            if kind is None:
                press(ESC)
                if self.proc.wait(timeout=10) != 0:
                    raise SystemExit("x11-keys: the program failed on shutdown")
        finally:
            if self.proc.poll() is None:
                self.proc.kill()
            self.proc.wait()


with Field("de") as field:
    field.types("de, AltGr+Q", "@", ALTGR, Q)
    field.types("de, AltGr+E", "€", ALTGR, E)
    field.types("de, Shift+AltGr+Q", "Ω", SHIFT, ALTGR, Q)
    field.types("de, AltGr+7", "{", ALTGR, KEY7)
    field.types("de, Q", "q", Q)

with Field("us") as field:
    field.types("us, Q", "q", Q)
    # No pause anywhere: a key pressed right after the change waits for the new tables.
    layout("de")
    field.types("us changed to de, AltGr+Q", "@", ALTGR, Q)
    layout("us")
    field.types("back to us, AltGr+Q", "q", LEVEL3, Q)
    # One key changed by a core request, as xmodmap does. The server reports it as MapNotify.
    remap(peer, Q, 2, (U * 2)(0x7A, 0x5A), 1)
    field.types("one key changed, Q", "z", Q)
    layout("us")
    field.types("and back, Q", "q", Q)

with Field("de,ru") as field:
    group(1)
    field.types("de,ru, second layout, Q", "й", Q)
    field.types("de,ru, second layout, Shift+Q", "Й", SHIFT, Q)
    group(0)
    field.types("de,ru, first layout, AltGr+Q", "@", ALTGR, Q)
    field.types("de,ru, first layout, Q", "q", Q)

# The core table cannot say whose third level it holds, so these need the symbols by layout.
with Field("us,de") as field:
    field.types("us,de, first layout, AltGr+Q", "q", LEVEL3, Q)
    field.types("us,de, first layout, AltGr+2", "2", LEVEL3, KEY2)
    group(1)
    field.types("us,de, second layout, AltGr+Q", "@", LEVEL3, Q)
    field.types("us,de, second layout, AltGr+2", "²", LEVEL3, KEY2)
    field.types("us,de, second layout, AltGr+E", "€", LEVEL3, E)
    field.types("us,de, second layout, Q", "q", Q)
    group(0)
    field.types("us,de, back in the first, AltGr+Q", "q", LEVEL3, Q)

with Field("us,de,ru") as field:
    group(2)
    field.types("us,de,ru, third layout, Q", "й", Q)
    field.types("us,de,ru, third layout, Shift+Q", "Й", SHIFT, Q)
    group(1)
    field.types("us,de,ru, second layout, AltGr+Q", "@", LEVEL3, Q)
    # The layouts change while the program runs: the new symbols by layout are read again.
    layout("us,fr,de")
    group(2)
    field.types("us,de,ru changed to us,fr,de, third layout, AltGr+E", "€", LEVEL3, E)
    group(0)
print("x11-keys: AltGr, up to three layouts and a change of the layout OK")
PY

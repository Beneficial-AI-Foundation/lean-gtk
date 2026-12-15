"""Independent test-only libdbus settings portal and X11 pixel probe (Plan §4.9–10)."""

import ctypes as c
import re
import runpy
import subprocess
import sys
import time
from contextlib import contextmanager
from types import SimpleNamespace

# Reuse the peer's libdbus ABI declarations without running its service.
db = SimpleNamespace(**runpy.run_path("scripts/portal-peer.py"))
check = db.check
release_name = db.bind("bus_release_name", db.I, db.P, db.S, db.P)
SERVICE = b"org.freedesktop.portal.Desktop"
IFACE = b"org.freedesktop.portal.Settings"
GROUP = b"org.freedesktop.appearance"


@contextmanager
def container(parent, tag, signature=None):
    child = db.Iter()
    check(db.start_array(parent, ord(tag), signature, child), "open container")
    yield child
    check(db.end_array(parent, child), "close container")


def text(it, value):
    check(db.append(it, ord("s"), c.byref(db.S(value))), "string")


def setting(it, key, n):
    text(it, key)
    with container(it, "v", b"u") as value:
        check(db.append(value, ord("u"), c.byref(db.U(n))), "preference")


def read_all(conn, caller=None):
    deadline = time.monotonic() + 8
    while time.monotonic() < deadline:
        msg = db.pop(conn)
        if not msg:
            check(db.poll(conn, 100), "private bus closed")
            continue
        try:
            if db.kind(msg) == 4:
                continue
            check(db.kind(msg) == 1 and db.destination(msg) == db.unique(conn), "unpinned call")
            check(db.path(msg) == db.DESKTOP and db.interface(msg) == IFACE and
                  db.member(msg) == b"ReadAll" and db.signature(msg) == b"as", "ReadAll contract")
            sender = db.sender(msg)
            check(sender and (caller is None or caller == sender), "unexpected caller")
            it, entries = db.Iter(), db.Iter()
            check(db.begin(msg, it), "missing namespace filters")
            db.recurse(it, entries)
            groups = []
            while db.arg_type(entries):
                groups.append(db.string(entries))
                db.next_arg(entries)
            check(groups == [GROUP.decode(), "org.gnome.desktop.interface",
                             "org.gnome.desktop.a11y.interface"], groups)
            answer = db.reply(msg)
            db.writing(answer, it)
            with container(it, "a", b"{sa{sv}}") as outer:
                with container(outer, "e") as entry:
                    text(entry, GROUP)
                    with container(entry, "a", b"{sv}") as values:
                        for key, value in [(b"color-scheme", 2), (b"reduced-motion", 1)]:
                            with container(values, "e") as item:
                                setting(item, key, value)
            db.emit(conn, answer)
            return sender
        finally:
            db.drop(msg)
    raise TimeoutError("missing ReadAll")


def changed(conn, key, value):
    msg = db.signal(db.DESKTOP, IFACE, b"SettingChanged")
    it = db.Iter()
    db.writing(msg, it)
    text(it, GROUP)
    setting(it, key, value)
    db.emit(conn, msg)  # Broadcast requires an installed match.


DARK = (52, 66, 87)
LIGHT = (227, 236, 250)


def capture(stage, colour, exact=None, different=None):
    windows = subprocess.check_output(
        ["xdotool", "search", "--sync", "--onlyvisible", "--name", f"^LeanGtk settings {stage}$"],
        text=True, timeout=6).splitlines()
    check(len(windows) == 1, windows)
    # Title and image are separate requests. Wait for complete image publication.
    deadline = time.monotonic() + 4
    while time.monotonic() < deadline:
        pixels = subprocess.check_output(
            ["import", "-silent", "-window", windows[0], "-depth", "8", "rgba:-"], timeout=3)
        if (len(pixels) == 160 * 64 * 4 and bytes((*colour, 255)) * 20 in pixels
                and (exact is None or pixels == exact) and pixels != different):
            return pixels
        time.sleep(.03)
    raise TimeoutError(f"wrong pixels at stage {stage}")


def serve(conn, manager):
    check(db.register(conn, None), "private registration")
    check(db.claim(conn, SERVICE, 4, None) == 1, "settings name")
    subprocess.run(["xdotool", "mousemove", "600", "500"], check=True, timeout=3)
    window = manager.acquire(b"Adwaita-dark")
    print("ready", flush=True)
    # Withhold the first method return until XSETTINGS has rendered.
    dark = capture(1, DARK)
    caller = read_all(conn)
    light = capture(2, LIGHT)
    changed(conn, b"contrast", 1)
    check(capture(3, (255, 255, 255)) != light, "contrast did not change pixels")
    changed(conn, b"contrast", 0)
    capture(4, LIGHT, light)
    manager.change(window, 2, b"Adwaita-dark", 144)
    large = capture(5, LIGHT, different=light)
    changed(conn, b"color-scheme", 1)
    scaled_dark = capture(6, DARK)
    check(scaled_dark != dark, "text scale lost")
    changed(conn, b"color-scheme", 2)
    capture(7, LIGHT, large)
    check(release_name(conn, SERVICE, None) == 1, "release name")
    capture(8, DARK, scaled_dark)
    check(db.claim(conn, SERVICE, 4, None) == 1, "reclaim name")
    read_all(conn, caller)  # Application retires its daemon upon the ninth update.
    capture(10, DARK, scaled_dark)
    manager.change(window, 3, b"Adwaita-dark")
    capture(11, DARK, dark)
    manager.x.XDestroyWindow(manager.d, window)
    manager.x.XSync(manager.d, 0)
    capture(12, LIGHT, light)
    # Separate search so xdotool uses XTEST and sends no synthetic key
    # release to a window that may already have closed on the press.
    win = subprocess.check_output(["xdotool", "search", "--onlyvisible", "--name",
                                   "^LeanGtk settings 12$"], text=True, timeout=4).strip()
    subprocess.run(["xdotool", "windowfocus", "--sync", win, "key", "a"], check=True, timeout=4)


if __name__ == "__main__":
    endpoint = sys.argv[1]
    check(re.fullmatch(r"unix:path=/[^;,]+/bus,guid=[a-f0-9]{32}", endpoint), "test address")
    # Validates the private Xvfb marker before opening the display.
    manager = SimpleNamespace(**runpy.run_path("scripts/settings-x11.py"))
    try:
        connection = db.connect(endpoint.encode(), None)
        check(connection, "private bus")
        db.exit_on_disconnect(connection, False)
        try:
            serve(connection, manager)
        finally:
            db.close(connection)
            db.release(connection)
    finally:
        manager.x.XCloseDisplay(manager.d)

"""The client of scripts/win-smoke.sh, which explains it."""
import collections
import contextlib
import ctypes
import ctypes.wintypes as w
import fractions
import pathlib
import re
import runpy
import subprocess
import tempfile
import time
import winreg

png = runpy.run_path("scripts/png-check.py")
step = runpy.run_path("scripts/pixels-model.py")["step"]
user = ctypes.WinDLL("user32", use_last_error=True)
gdi = ctypes.WinDLL("gdi32", use_last_error=True)


def declare(dll, name, result, *arguments):
    f = getattr(dll, name)
    f.restype, f.argtypes = result, arguments
    return f


size_t, pointer, byref = ctypes.c_size_t, ctypes.c_void_p, ctypes.byref
declare(user, "SetProcessDpiAwarenessContext", w.BOOL, pointer)
declare(user, "FindWindowW", w.HWND, w.LPCWSTR, w.LPCWSTR)
declare(user, "GetWindowThreadProcessId", w.DWORD, w.HWND, ctypes.POINTER(w.DWORD))
declare(user, "GetClientRect", w.BOOL, w.HWND, ctypes.POINTER(w.RECT))
declare(user, "ClientToScreen", w.BOOL, w.HWND, ctypes.POINTER(w.POINT))
declare(user, "AdjustWindowRectExForDpi", w.BOOL, ctypes.POINTER(w.RECT), w.DWORD, w.BOOL, w.DWORD, w.UINT)
declare(user, "SetWindowPos", w.BOOL, w.HWND, pointer, *[ctypes.c_int] * 4, w.UINT)
declare(user, "WindowFromPoint", w.HWND, w.POINT)
declare(user, "GetForegroundWindow", w.HWND)
declare(user, "GetWindowTextW", ctypes.c_int, w.HWND, w.LPWSTR, ctypes.c_int)
declare(user, "GetClassNameW", ctypes.c_int, w.HWND, w.LPWSTR, ctypes.c_int)
declare(user, "SystemParametersInfoW", w.BOOL, w.UINT, w.UINT, pointer, w.UINT)
declare(user, "GetSysColor", w.DWORD, ctypes.c_int)
declare(user, "IsWindowVisible", w.BOOL, w.HWND)
declare(user, "PostMessageW", w.BOOL, w.HWND, w.UINT, w.WPARAM, w.LPARAM)
declare(user, "SendDlgItemMessageW", w.LPARAM, w.HWND, ctypes.c_int, w.UINT, w.WPARAM, w.LPCWSTR)
declare(user, "GetDpiForWindow", w.UINT, w.HWND)
declare(user, "GetDC", w.HDC, w.HWND)
declare(user, "ReleaseDC", ctypes.c_int, w.HWND, w.HDC)
declare(user, "SendMessageTimeoutW", w.LPARAM, w.HWND, w.UINT, w.WPARAM, w.LPARAM, w.UINT, w.UINT,
        ctypes.POINTER(size_t))
declare(user, "GetKeyboardLayout", pointer, w.DWORD)
declare(user, "VkKeyScanExW", ctypes.c_short, w.WCHAR, pointer)
declare(user, "MapVirtualKeyExW", w.UINT, w.UINT, w.UINT, pointer)
declare(gdi, "CreateCompatibleDC", w.HDC, w.HDC)
declare(gdi, "CreateCompatibleBitmap", w.HBITMAP, w.HDC, ctypes.c_int, ctypes.c_int)
declare(gdi, "SelectObject", w.HGDIOBJ, w.HDC, w.HGDIOBJ)
declare(gdi, "DeleteObject", w.BOOL, w.HGDIOBJ)
declare(gdi, "DeleteDC", w.BOOL, w.HDC)
declare(gdi, "BitBlt", w.BOOL, w.HDC, *[ctypes.c_int] * 4, w.HDC, ctypes.c_int, ctypes.c_int, w.DWORD)
declare(gdi, "GetDIBits", ctypes.c_int, w.HDC, w.HBITMAP, w.UINT, w.UINT, pointer, pointer, w.UINT)


class Mouse(ctypes.Structure):
    _fields_ = [("dx", w.LONG), ("dy", w.LONG), ("data", w.DWORD), ("flags", w.DWORD),
                ("time", w.DWORD), ("extra", size_t)]


class Key(ctypes.Structure):
    _fields_ = [("vk", w.WORD), ("scan", w.WORD), ("flags", w.DWORD), ("time", w.DWORD), ("extra", size_t)]


class Input(ctypes.Structure):
    class Either(ctypes.Union):
        _fields_ = [("mouse", Mouse), ("key", Key)]
    _fields_ = [("type", w.DWORD), ("u", Either)]


declare(user, "SendInput", w.UINT, w.UINT, ctypes.POINTER(Input), ctypes.c_int)
UP, UNICODE, SCANCODE = 2, 4, 8


def fail(what):
    raise SystemExit(f"win-smoke: {what}")


def need(ok, what):
    if not ok:
        fail(f"{what} (error {ctypes.get_last_error()})")
    return ok


def until(what, test, seconds=10):
    deadline = time.monotonic() + seconds
    while not (found := test()):
        if time.monotonic() >= deadline:
            fail(f"timed out: {what}")
        time.sleep(0.02)
    return found


class Window:
    """The window of a program that this script has started."""

    def __init__(self, proc, title):
        self.proc = proc
        self.h = until(f"window {title}", lambda: self.running() and user.FindWindowW("LeanGtkWindow", title))
        owner = w.DWORD()
        self.thread = user.GetWindowThreadProcessId(self.h, byref(owner))
        if owner.value != proc.pid:
            fail(f"another program has a window {title}")
        # On top of the others, so that clicks arrive.
        need(user.SetWindowPos(self.h, -1, 60, 60, 0, 0, 0x1 | 0x10), "SetWindowPos")

    def running(self):
        if self.proc.poll() is not None:
            fail(f"the program ended early with status {self.proc.returncode}")
        return True

    def size(self):
        r = w.RECT()
        need(user.GetClientRect(self.h, byref(r)), "GetClientRect")
        return r.right, r.bottom

    def outer(self, width, height, dpi):
        r = w.RECT(0, 0, width, height)
        need(user.AdjustWindowRectExForDpi(byref(r), 0xCF0000, False, 0, dpi), "AdjustWindowRectExForDpi")
        return r.right - r.left, r.bottom - r.top

    def resize(self, width, height):
        dpi = user.GetDpiForWindow(self.h)
        need(user.SetWindowPos(self.h, None, 0, 0, *self.outer(width, height, dpi), 0x2 | 0x4 | 0x10),
             "SetWindowPos")

    def density(self, dpi, width, height):
        """What Windows sends when the window comes to a monitor of this density."""
        # Only the message says this density, so the frame keeps its size.
        outer = self.outer(width, height, user.GetDpiForWindow(self.h))
        r = w.RECT(60, 60, 60 + outer[0], 60 + outer[1])
        answer = size_t()
        # Windows copies the rectangle into the other program.
        need(user.SendMessageTimeoutW(self.h, 0x2E0, dpi | dpi << 16, ctypes.addressof(r), 2, 5000,
                                      byref(answer)), "WM_DPICHANGED")
        if self.size() != (width, height):
            fail(f"at {dpi} dpi: expected {width}x{height}, got {self.size()}")

    def capture(self):
        """Size and straight RGBA bytes of the content."""
        width, height = self.size()
        screen = need(user.GetDC(self.h), "GetDC")
        memory = gdi.CreateCompatibleDC(screen)
        bitmap = gdi.CreateCompatibleBitmap(screen, width, height)
        old = gdi.SelectObject(memory, bitmap)
        ok = gdi.BitBlt(memory, 0, 0, width, height, screen, 0, 0, 0xCC0020)
        gdi.SelectObject(memory, old)
        header = (w.DWORD * 10)(40, width, 2 ** 32 - height, 1 | 32 << 16)
        data = ctypes.create_string_buffer(width * height * 4)
        lines = gdi.GetDIBits(memory, bitmap, 0, height, data, header, 0)
        gdi.DeleteObject(bitmap)
        gdi.DeleteDC(memory)
        user.ReleaseDC(self.h, screen)
        need(ok and lines == height, "capture")
        out = bytearray(data.raw)
        out[0::4], out[2::4] = out[2::4], out[0::4]
        out[3::4] = b"\xff" * (width * height)
        return (width, height), bytes(out)

    def expect(self, name):
        path = pathlib.Path("Tests/golden/apps") / (name + ".png")
        width, height, expected, _ = png["decode"](path.read_bytes())
        deadline = time.monotonic() + 10
        matched = False
        while True:
            self.running()
            size, pixels = self.capture()
            same = size == (width, height) and pixels == expected
            if same and matched:
                print(f"win-smoke: {name} {width}x{height} exact RGBA match", flush=True)
                return
            matched = same
            if time.monotonic() >= deadline:
                self.explain(expected, pixels, size == (width, height))
                fail(f"{path}: size {size}, " +
                     ("unstable" if matched else png["first_diff"](expected, pixels, width)))
            time.sleep(0.05)

    def explain(self, expected, pixels, comparable):
        """For a log that nobody can ask again: the colours, the place, and the windows around."""
        width, height = self.size()
        colours = collections.Counter(pixels[i:i + 4].hex() for i in range(0, len(pixels), 4))
        print(f"win-smoke: commonest colours {colours.most_common(4)}")
        if comparable:
            wrong = [i // 4 for i in range(0, len(pixels), 4) if pixels[i:i + 4] != expected[i:i + 4]]
            xs, ys = [i % width for i in wrong], [i // width for i in wrong]
            if wrong:
                print(f"win-smoke: {len(wrong)} of {width * height} pixels differ, "
                      f"in ({min(xs)}, {min(ys)}) to ({max(xs)}, {max(ys)})")
        corner = w.POINT(0, 0)
        user.ClientToScreen(self.h, byref(corner))
        for what, h in (("the window", self.h), ("in front", user.GetForegroundWindow()),
                        ("at its corner", user.WindowFromPoint(corner)),
                        ("at its centre", user.WindowFromPoint(w.POINT(corner.x + width // 2, corner.y + height // 2)))):
            title, name = ctypes.create_unicode_buffer(200), ctypes.create_unicode_buffer(200)
            user.GetWindowTextW(h, title, 200)
            user.GetClassNameW(h, name, 200)
            print(f"win-smoke: {what}: {h} {name.value!r} {title.value!r} visible={user.IsWindowVisible(h)}", flush=True)

    def click(self, x, y):
        p = w.POINT(x, y)
        need(user.ClientToScreen(self.h, byref(p)), "ClientToScreen")
        if user.WindowFromPoint(p) != self.h:
            fail(f"another window covers ({x}, {y})")
        need(user.SetCursorPos(p.x, p.y), "SetCursorPos")
        time.sleep(0.05)
        now = w.POINT()
        user.GetCursorPos(byref(now))
        if (now.x, now.y) != (p.x, p.y) or user.WindowFromPoint(now) != self.h:
            fail(f"the pointer is at ({now.x}, {now.y}) and not at ({p.x}, {p.y})")
        send(*[Input(0, Input.Either(mouse=Mouse(flags=f))) for f in (0x2, 0x4)])
        until("the click brings the window to the front", lambda: user.GetForegroundWindow() == self.h, 3)

    def keys(self, *keys):
        """Press keys in this order and release them in the other."""
        if user.GetForegroundWindow() != self.h:
            fail("another window has the keyboard")
        layout = user.GetKeyboardLayout(self.thread)
        both = [Input(1, Input.Either(key=Key(0, user.MapVirtualKeyExW(k, 0, layout), SCANCODE | f)))
                for f, order in ((0, keys), (UP, keys[::-1])) for k in order]
        send(*both)
        time.sleep(0.05)

    def type(self, text):
        """With the keys of the layout, and where it has none, as a character without a key."""
        for c in text:
            k = user.VkKeyScanExW(c, user.GetKeyboardLayout(self.thread))
            if k != -1 and k >> 8 in (0, 1):
                self.keys(*([0x10] if k >> 8 else []), k & 0xFF)
            else:
                self.character(c)

    def character(self, c):
        if user.GetForegroundWindow() != self.h:
            fail("another window has the keyboard")
        send(*[Input(1, Input.Either(key=Key(0, ord(c), UNICODE | f))) for f in (0, UP)])
        time.sleep(0.05)


def send(*inputs):
    array = (Input * len(inputs))(*inputs)
    need(user.SendInput(len(inputs), array, ctypes.sizeof(Input)) == len(inputs), "SendInput")


@contextlib.contextmanager
def demo(binary, title, *args):
    proc = subprocess.Popen([pathlib.Path(".lake/build/bin", binary + ".exe").resolve(), *args], stdout=subprocess.PIPE, text=True)
    try:
        yield proc, Window(proc, title)
    finally:
        if proc.poll() is None:
            proc.kill()
        proc.wait()
        proc.stdout.close()


need(user.SetProcessDpiAwarenessContext(-4), "SetProcessDpiAwarenessContext")
start = w.POINT()
need(user.GetCursorPos(byref(start)), "GetCursorPos: is there a desktop?")
try:
    with demo("demo-counter", "Counter") as (counter, window):
        dpi = user.GetDpiForWindow(window.h)
        print(f"win-smoke: the display has {dpi} dpi", flush=True)
        if window.size() != (320 * dpi // 96, 198 * dpi // 96):
            fail(f"Counter opened with {window.size()}")
        if dpi != 96:
            window.density(96, 320, 198)
        window.expect("counter-start")
        window.density(144, 480, 297)
        window.expect("counter-start-150")
        window.density(96, 320, 198)
        window.expect("counter-start")
        window.click(213, 122)
        window.click(158, 76)
        window.type("Ad")
        window.character("a")
        window.expect("counter-ada")
        window.keys(0x12, 0x73)  # Alt+F4
        if counter.wait(timeout=5):
            fail(f"Counter closed with status {counter.returncode}")

    # A program of its own reads and works Counter as a screen reader does. It uses no key and no pointer.
    with demo("demo-counter", "Counter") as (counter, window):
        reader = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
                                 "scripts/win-access.ps1", "-Id", str(counter.pid)],
                                capture_output=True, text=True, timeout=60)
        if reader.returncode or reader.stdout.strip() != "ok":
            fail(f"the reader of Counter says: {reader.stdout.strip()} {reader.stderr.strip()}")
        user.PostMessageW(window.h, 0x10, 0, 0)  # WM_CLOSE
        if counter.wait(timeout=5):
            fail(f"Counter closed with status {counter.returncode} after the reader")
    print("win-smoke: a reader finds the views of Counter, types a name and presses its buttons", flush=True)

    # The title of the PDF demo names the document, so look for the window without it.
    with demo("demo-pdf", None) as (reader, window):
        size, dpi = window.size(), user.GetDpiForWindow(window.h)
        monitor = user.GetSystemMetrics(0), user.GetSystemMetrics(1)
        window.click(size[0] // 2, size[1] - 5)
        for expected in (monitor, size):
            window.keys(0x7A)  # F11
            until(f"demo-pdf: a content of {expected}", lambda: window.size() == expected)
        window.keys(0x12, 0x73)
        if reader.wait(timeout=5):
            fail(f"demo-pdf closed with status {reader.returncode}")
    print("win-smoke: demo-pdf fills the monitor and comes back", flush=True)

    # A real key asks for a file. Messages fill in the dialog, which is the one of Windows.
    def dialog():
        h = until("the file dialog", lambda: user.FindWindowW("#32770", "lgtk smoke"))
        until("the file dialog is shown", lambda: user.IsWindowVisible(h))
        time.sleep(0.5)  # It fills its list and may set its name field.
        return h

    def title(expected):
        text = ctypes.create_unicode_buffer(600)
        until(f"title {expected}", lambda: user.GetWindowTextW(window.h, text, 600) and text.value == expected)

    # The program tells the user's settings, which this script reads on its own and does not change.
    def number(key, name, missing):
        try:
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, key) as k:
                return winreg.QueryValueEx(k, name)[0]
        except FileNotFoundError:
            return missing

    contrast, moves = (w.DWORD * 4)(16), w.BOOL()  # HIGHCONTRASTW, flags second
    need(user.SystemParametersInfoW(0x42, 16, contrast, 0), "SPI_GETHIGHCONTRAST")
    need(user.SystemParametersInfoW(0x1042, 0, byref(moves), 0), "SPI_GETCLIENTAREAANIMATION")
    high = contrast[1] & 1
    back, text = (sum(p * (c >> s & 255) for p, s in ((299, 0), (587, 8), (114, 16)))
                  for c in (user.GetSysColor(5), user.GetSysColor(8)))
    dark = back < text if high else not number(
        r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize", "AppsUseLightTheme", 1)
    percent = min(225, max(100, number(r"Software\Microsoft\Accessibility", "TextScaleFactor", 100)))
    says = lambda b: "true" if b else "false"
    with demo("demo-counter", None, "--look-test") as (looker, window):
        title(f"Look dark={says(dark)} contrast={says(high)} still={says(not moves)} "
              f"text={fractions.Fraction(percent, 100)}")
        user.PostMessageW(window.h, 0x10, 0, 0)  # WM_CLOSE
        if looker.wait(timeout=5):
            fail(f"the look program ended with status {looker.returncode}")
    print("win-smoke: a program knows the user's settings", flush=True)

    with tempfile.TemporaryDirectory(prefix="lgtk-smoke-") as folder:
        file = pathlib.Path(folder).resolve() / "a 東%#.txt"
        file.touch()
        with demo("demo-counter", "Dialog", "--dialog-test") as (picker, window):
            window.keys(0x71)  # F2
            h = dialog()
            user.SendDlgItemMessageW(h, 1148, 0xC, 0, str(file))  # WM_SETTEXT
            user.PostMessageW(h, 0x111, 1, 0)  # OK
            title("Picked " + str(file).replace("\\", "/"))
            window.keys(0x71)
            user.PostMessageW(dialog(), 0x111, 2, 0)  # Cancel
            title("Cancelled")
            window.keys(0x72)  # F3: the program ends below its dialog.
            if picker.wait(timeout=10):
                fail(f"the dialog program ended with status {picker.returncode}")
            if user.FindWindowW("#32770", "lgtk smoke"):
                fail("the dialog outlived its program")
    print("win-smoke: a file from the dialog of Windows, a cancelled one, and the end of the program below one", flush=True)

    with demo("demo-pixels", "Sunset", "--seconds", "4") as (pixels, window):
        report, _ = pixels.communicate(timeout=20)
        print(report, end="")
        match = re.fullmatch(r"256x240 RGB24: uploads=(\d+) elapsed_ns=(\d+) fps=\d+\.\d+", report.strip())
        if pixels.returncode or not match:
            fail(f"demo-pixels: invalid result or exit status {pixels.returncode}")

    with demo("demo-pixels", "Sunset", "--seconds", "60") as (pixels, window):
        def animated(scale):
            """The window shows one whole step of the animation, never a mixture of two."""
            size, picture = window.capture()
            return size == (256 * scale, 240 * scale) and any(
                picture == step(tick, scale) for tick in range(168))

        if user.GetDpiForWindow(window.h) != 96:
            window.density(96, 256, 240)
        until("demo-pixels: a whole frame", lambda: animated(1), 5)
        if not all(animated(1) for _ in range(5)):
            fail("demo-pixels: a capture is not a frame of the animation")
        # Resize without a pause between the sizes while frames are in flight.
        for size in range(260, 400, 10):
            window.resize(size, size - 7)
        window.resize(512, 480)
        until("demo-pixels: the right picture after the resize", lambda: animated(2), 10)
        if not all(animated(2) for _ in range(5)):
            fail("demo-pixels: a resized capture is not a frame of the animation")
    print("win-smoke: 10 captures of demo-pixels equal whole animation steps, before and after a resize")
finally:
    user.SetCursorPos(start.x, start.y)
print("win-smoke: ok")

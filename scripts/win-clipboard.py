"""Two programs copy and paste between each other and with a third one, this script (Plan.md §4.10
B-7, task 22.9a). scripts/win-smoke.sh runs it in a window station of its own, so the user's
clipboard is neither read nor changed. Real input cannot get there, so the keys are posted. A file
drop (C-4, task 22.9b) is posted as well, as the Explorer does it.

`--fields PROGRAM` is another test (H-10, task 24.9), which scripts/test-win.sh runs in the same way: copy,
cut and paste in the text fields of `PROGRAM --win-field` (Tests/Win/FieldLive.lean)."""
import ctypes
import ctypes.wintypes as w
import struct
import subprocess
import sys
import time

user = ctypes.WinDLL("user32", use_last_error=True)
kernel = ctypes.WinDLL("kernel32", use_last_error=True)


def declare(dll, name, result, *arguments):
    f = getattr(dll, name)
    f.restype, f.argtypes = result, arguments


declare(user, "GetProcessWindowStation", w.HANDLE)
declare(user, "GetUserObjectInformationW", w.BOOL, w.HANDLE, ctypes.c_int, ctypes.c_void_p, w.DWORD, ctypes.c_void_p)
declare(user, "FindWindowW", w.HWND, w.LPCWSTR, w.LPCWSTR)
declare(user, "PostMessageW", w.BOOL, w.HWND, w.UINT, w.WPARAM, w.LPARAM)
declare(user, "GetDpiForWindow", w.UINT, w.HWND)
declare(user, "OpenClipboard", w.BOOL, w.HWND)
declare(user, "CloseClipboard", w.BOOL)
declare(user, "EmptyClipboard", w.BOOL)
declare(user, "GetClipboardSequenceNumber", w.DWORD)
declare(user, "RegisterClipboardFormatW", w.UINT, w.LPCWSTR)
declare(user, "GetClipboardData", w.HANDLE, w.UINT)
declare(user, "SetClipboardData", w.HANDLE, w.UINT, w.HANDLE)
declare(user, "GetWindowTextW", ctypes.c_int, w.HWND, w.LPWSTR, ctypes.c_int)
declare(user, "GetWindowThreadProcessId", w.DWORD, w.HWND, ctypes.c_void_p)
declare(user, "PeekMessageW", w.BOOL, ctypes.c_void_p, w.HWND, w.UINT, w.UINT, w.UINT)
declare(user, "AttachThreadInput", w.BOOL, w.DWORD, w.DWORD, w.BOOL)
declare(user, "SetKeyboardState", w.BOOL, ctypes.c_void_p)
declare(kernel, "GetCurrentThreadId", w.DWORD)
declare(kernel, "GlobalAlloc", w.HANDLE, w.UINT, ctypes.c_size_t)
declare(kernel, "GlobalLock", ctypes.c_void_p, w.HANDLE)
declare(kernel, "GlobalUnlock", w.BOOL, w.HANDLE)
TEXT = 13


def fail(what):
    raise SystemExit(f"win-clipboard: {what}")


def until(what, ready, seconds=15):
    end = time.monotonic() + seconds
    while not (found := ready()):
        if time.monotonic() > end:
            fail(f"timed out: {what}")
        time.sleep(0.02)
    return found


def window(title):
    return until(f"window {title}", lambda: user.FindWindowW("LeanGtkWindow", title))


def key(h, virtual, scan):
    for message, flags in ((0x100, 1), (0x101, 0xC0000001)):
        user.PostMessageW(h, message, virtual, scan << 16 | flags)


def put(kind=None, data=b""):
    """Empty the clipboard, and put these bytes on it if there is a format for them."""
    until("the clipboard", lambda: user.OpenClipboard(None), 2)
    user.EmptyClipboard()
    if kind is not None:
        h = kernel.GlobalAlloc(2, len(data))
        ctypes.memmove(kernel.GlobalLock(h), data, len(data))
        kernel.GlobalUnlock(h)
        user.SetClipboardData(kind, h) or fail("cannot set the text")
    user.CloseClipboard()


def clipboard(text=None):
    if text is None:
        until("the clipboard", lambda: user.OpenClipboard(None), 2)
        h = user.GetClipboardData(TEXT) or fail("no text on the clipboard")
        text = ctypes.wstring_at(kernel.GlobalLock(h))
        kernel.GlobalUnlock(h)
        user.CloseClipboard()
    else:
        # A test may put half a character there.
        put(TEXT, text.encode("utf-16-le", "surrogatepass") + b"\0\0")
    return text


def drop(h, x, y, *names):
    """A place in logical pixels, and names. Windows copies the memory to the other program."""
    dpi = user.GetDpiForWindow(h)
    data = struct.pack("<IiiII", 20, x * dpi // 96, y * dpi // 96, 0, 1)
    data += "".join(n + "\0" for n in (*names, "")).encode("utf-16-le")
    memory = kernel.GlobalAlloc(2, len(data))
    ctypes.memmove(kernel.GlobalLock(memory), data, len(data))
    kernel.GlobalUnlock(memory)
    user.PostMessageW(h, 0x233, memory, 0) or fail("cannot post the drop")


# Virtual keys and scan codes. 0x100 in a scan code is the mark of the keys beside the letters.
TAB, LEFT, END = (0x09, 0x0F), (0x25, 0x14B), (0x23, 0x14F)
C, V, X, Z = (0x43, 0x2E), (0x56, 0x2F), (0x58, 0x2D), (0x5A, 0x2C)
# What is held: the general key and the one on its side. AltGr is the left Control and the right Alt.
SHIFT, CONTROL, ALTGR = (0x10, 0xA0), (0x11, 0xA2), (0x11, 0xA2, 0x12, 0xA5)


class Fields:
    """A window whose title shows the number of its keys and the texts of its two fields. A posted key does
    not change which keys Windows believes to be held. So this thread shares its input state with the
    thread of the window, and sets there what is held until the title counts the key."""

    def __init__(self, program):
        self.keys, self.line, self.secret, self.h = 0, "", "", None
        # Its words come out at the end, or with a failure.
        self.process = subprocess.Popen([program, "--win-field"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.h = self.wait("the window", lambda: user.FindWindowW("LeanGtkWindow", self.title()), 30)
        # Asking for messages makes the queue that AttachThreadInput needs.
        user.PeekMessageW(ctypes.create_string_buffer(64), None, 0, 0, 0)
        me, other = kernel.GetCurrentThreadId(), user.GetWindowThreadProcessId(self.h, None)
        if not user.AttachThreadInput(me, other, True):
            self.failed(f"cannot share the keyboard state, error {ctypes.get_last_error()}")

    def title(self):
        return f"Field {self.keys} [{self.line}] [{self.secret}]"

    def shown(self):
        text = ctypes.create_unicode_buffer(1024)
        user.GetWindowTextW(self.h, text, 1024)
        return text.value

    def failed(self, what):
        """Say all that can be known from outside, and stop."""
        print(f"win-clipboard: FAIL {what}\n  expected title: {self.title()!r}", flush=True)
        if self.h:
            print(f"  title: {self.shown()!r}", flush=True)
        if user.OpenClipboard(None):
            h = user.GetClipboardData(TEXT)
            print(f"  clipboard: {ctypes.wstring_at(kernel.GlobalLock(h))[:200]!r}" if h else
                  "  clipboard: no text", flush=True)
            user.CloseClipboard()
        else:
            print(f"  clipboard: cannot be opened, error {ctypes.get_last_error()}", flush=True)
        code = self.process.poll()
        print(f"  the program {'still runs' if code is None else f'ended with status {code}'}", flush=True)
        self.process.kill()
        print(f"  its output: {self.process.communicate()[0].decode('utf-8', 'replace')!r}", flush=True)
        fail(what)

    def wait(self, what, ready, seconds=15):
        end = time.monotonic() + seconds
        while not (found := ready()):
            if self.process.poll() is not None:
                self.failed(f"{what}: the program ended")
            if time.monotonic() > end:
                self.failed(f"{what}: timed out after {seconds} s")
            time.sleep(0.01)
        return found

    def hold(self, keys):
        state = (ctypes.c_ubyte * 256)()
        for k in keys:
            state[k] = 0x80
        if not user.SetKeyboardState(state):
            self.failed(f"cannot set the keyboard state, error {ctypes.get_last_error()}")

    def press(self, what, pressed, held=(), line=None, secret=None):
        """Post the key and wait until the title counts it and shows these texts, or the ones before. The
        window has looked at what is held by then."""
        self.keys += 1
        self.line = self.line if line is None else line
        self.secret = self.secret if secret is None else secret
        self.hold(held)
        key(self.h, *pressed)
        self.wait(what, lambda: self.shown() == self.title())
        self.hold(())

    def nothing(self, what, pressed, held):
        """A key that must change nothing. The loop reads the next key only after all that this one asks for
        is done, so the title for that one shows it."""
        self.press(what, pressed, held)
        self.press(f"{what}, and a key after it", END)

    def copied(self, what, pressed, text, line=None):
        """A copy or a cut. The number changes with the clipboard, and asking for it opens nothing."""
        before = user.GetClipboardSequenceNumber()
        self.press(what, pressed, CONTROL, line)
        self.wait(f"{what}: a new clipboard", lambda: user.GetClipboardSequenceNumber() != before)
        if (found := clipboard()) != text:
            self.failed(f"{what}: the clipboard has {found!r} in place of {text!r}")

    def back(self, what, count):
        for i in range(count):
            self.press(f"{what}, letter {i + 1}", LEFT, SHIFT)

    def close(self):
        key(self.h, *ESCAPE)
        try:
            out = self.process.communicate(timeout=20)[0].decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            self.failed("Escape does not end the program")
        if self.process.returncode:
            fail(f"the program with the fields ended with status {self.process.returncode}: {out!r}")


def fields(program):
    """Tests/Win/Clipboard.lean has the same steps with a stand-in for Windows."""
    f = Fields(program)
    f.press("Tab into the first field", TAB)
    clipboard("one twö")
    f.press("Control+V pastes what this script copied", V, CONTROL, "one twö")
    f.back("select a word", 3)
    f.copied("Control+C", C, "twö")
    clipboard("before the cut")
    f.copied("Control+X", X, "twö", "one ")
    f.press("Control+V puts it back", V, CONTROL, "one twö")
    f.press("Control+Z takes back one paste", Z, CONTROL, "one ")
    f.nothing("AltGr+V", V, ALTGR)

    # Every end of a read without a text, and a copy without a selection.
    same = user.GetClipboardSequenceNumber()
    f.nothing("Control+C without a selection", C, CONTROL)
    if user.GetClipboardSequenceNumber() != same:
        f.failed("Control+C without a selection changed the clipboard")
    put()
    f.nothing("Control+V with an empty clipboard", V, CONTROL)
    put(user.RegisterClipboardFormatW("LeanGtk test") or fail("no format"), b"data")
    f.nothing("Control+V with a clipboard without text", V, CONTROL)
    clipboard("held")
    until("the clipboard", lambda: user.OpenClipboard(None), 2)
    f.nothing("Control+V while another program holds the clipboard", V, CONTROL)
    user.CloseClipboard()
    clipboard("x\r\ny\ud800z")
    f.press("Control+V with a line end and half a character", V, CONTROL, "one x yz")

    # A field for a password takes a paste and gives nothing away.
    f.press("Tab into the second field", TAB)
    clipboard("secret")
    f.press("Control+V in a field for a password", V, CONTROL, secret="secret")
    f.back("select in the password", 3)
    clipboard("other")
    same = user.GetClipboardSequenceNumber()
    f.press("Control+C in a field for a password", C, CONTROL)
    f.press("Control+X in a field for a password", X, CONTROL)
    # This read comes after both, and it takes the place of the selection.
    f.press("Control+V over a part of the password", V, CONTROL, secret="secother")
    if user.GetClipboardSequenceNumber() != same or clipboard() != "other":
        f.failed("a field for a password changed the clipboard")
    f.close()
    print(f"win-clipboard: ok, copy, cut and paste in two fields, {f.keys} keys, 3 reads without a text", flush=True)


name = ctypes.create_unicode_buffer(256)
user.GetUserObjectInformationW(user.GetProcessWindowStation(), 2, name, 512, None)
if name.value.lower() in ("", "winsta0"):
    fail("this is the user's window station")
F2, F3, ESCAPE = (0x71, 0x3C), (0x72, 0x3D), (0x1B, 0x01)
if sys.argv[1] == "--fields":
    fields(sys.argv[2])
    sys.exit()
samples = ["Málaga · 東京\n🍃", "x" * 262115 + "💡\n끝", "Clipboard 2 · Καλημέρα"]
programs = [subprocess.Popen([sys.argv[1], f"--clipboard-{who}"]) for who in ("owner", "reader")]
for i in (0, 1):
    # The owner pastes its own copy before its title counts it.
    key(window(f"Owner-{i}"), *F2)
    window(f"Owner-{i + 1}")
    if clipboard() != samples[i].replace("\n", "\r\n"):
        fail(f"another program sees a different text {i}")
    key(window(f"Reader-{i}"), *F3)
    window(f"Reader-{i + 1}")
clipboard(samples[2])
key(window("Reader-2"), *F3)
window("Reader-3")
for title in ("Owner-2", "Reader-3"):
    key(window(title), *ESCAPE)
for p in programs:
    if p.wait(timeout=10):
        fail(f"a program ended with status {p.returncode}")

# The title counts exact drops only. A refused drop and one on a view that takes none change nothing.
files = ("C:\\tmp\\Lean GTK.txt", "C:\\tmp\\東京+#.txt")
program = subprocess.Popen([sys.argv[1], "--drop-test"])
h = window("Drop-0")
drop(h, 20, 25, *files)
window("Drop-1")
drop(h, 20, 25, "\\\\server\\share\\a.txt")
drop(h, 20, 25, *files)
window("Drop-2")
key(h, *F2)
window("Drop-2-off")
drop(h, 20, 25, *files)
key(h, *F2)
window("Drop-2")
drop(h, 20, 25, *files)
window("Drop-3")
key(h, *ESCAPE)
if program.wait(timeout=10):
    fail(f"the drop program ended with status {program.returncode}")
print("win-clipboard: ok, five texts between three programs, three file drops", flush=True)

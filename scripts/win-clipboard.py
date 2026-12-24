"""Two programs copy and paste between each other and with a third one, this script (Plan.md §4.10
B-7, task 22.9a). scripts/win-smoke.sh runs it in a window station of its own, so the user's
clipboard is neither read nor changed. Real input cannot get there, so the keys are posted. A file
drop (C-4, task 22.9b) is posted as well, as the Explorer does it."""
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
declare(user, "GetClipboardData", w.HANDLE, w.UINT)
declare(user, "SetClipboardData", w.HANDLE, w.UINT, w.HANDLE)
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


def clipboard(text=None):
    until("the clipboard", lambda: user.OpenClipboard(None), 2)
    if text is None:
        h = user.GetClipboardData(TEXT) or fail("no text on the clipboard")
        text = ctypes.wstring_at(kernel.GlobalLock(h))
        kernel.GlobalUnlock(h)
    else:
        data = text.encode("utf-16-le") + b"\0\0"
        h = kernel.GlobalAlloc(2, len(data))
        ctypes.memmove(kernel.GlobalLock(h), data, len(data))
        kernel.GlobalUnlock(h)
        user.EmptyClipboard()
        user.SetClipboardData(TEXT, h) or fail("cannot set the text")
    user.CloseClipboard()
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


name = ctypes.create_unicode_buffer(256)
user.GetUserObjectInformationW(user.GetProcessWindowStation(), 2, name, 512, None)
if name.value.lower() in ("", "winsta0"):
    fail("this is the user's window station")
F2, F3, ESCAPE = (0x71, 0x3C), (0x72, 0x3D), (0x1B, 0x01)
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

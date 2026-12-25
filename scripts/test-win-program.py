"""scripts/win-program.py on real programs (docs/windows.md, "Programs", task 22.13a). Run by
scripts/win-smoke.sh from the repository, after `lake build demo-hello`, with a program that prints. A window appears for a moment;
nothing is typed and the pointer is not moved.
"""
import contextlib, ctypes, ctypes.wintypes as w, os, pathlib, shutil, struct, subprocess, sys, tempfile, time, zlib

HELLO = pathlib.Path(".lake/build/bin/demo-hello.exe")
user, gdi, kernel = (ctypes.WinDLL(n, use_last_error=True) for n in ("user32", "gdi32", "kernel32"))
user.GetClassLongPtrW.restype = ctypes.c_void_p
user.GetClassLongPtrW.argtypes = w.HWND, ctypes.c_int
user.DrawIconEx.argtypes = (w.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_void_p, ctypes.c_int, ctypes.c_int,
                            w.UINT, w.HBRUSH, w.UINT)
user.GetDC.restype = gdi.CreateCompatibleDC.restype = w.HDC
user.GetDC.argtypes = [w.HWND]
gdi.CreateCompatibleDC.argtypes = [w.HDC]
gdi.CreateCompatibleBitmap.restype = gdi.SelectObject.restype = w.HANDLE
gdi.CreateCompatibleBitmap.argtypes = w.HDC, ctypes.c_int, ctypes.c_int
gdi.SelectObject.argtypes = w.HDC, w.HANDLE
gdi.GetPixel.argtypes = w.HDC, ctypes.c_int, ctypes.c_int
gdi.GetPixel.restype = w.DWORD
user.PostMessageW.argtypes = w.HWND, w.UINT, w.WPARAM, w.LPARAM


def need(ok, what):
    if not ok:
        raise SystemExit(f"win-program: FAILED: {what}")


def png(side, rgb):
    def chunk(kind, data):
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data))
    rows = (b"\0" + bytes([*rgb, 255]) * side) * side
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", side, side, 8, 6, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(rows)) + chunk(b"IEND", b""))


def make(*args):
    return subprocess.run([sys.executable, "-I", "-X", "utf8", "scripts/win-program.py", *map(str, args)],
                          capture_output=True, text=True, encoding="utf-8")


def refuses(what, *args):
    result = make(*args)
    need(result.returncode and "win-program: " in result.stderr + result.stdout and
         "Traceback" not in result.stderr, f"{what}: {result.stderr}")


def window_of(pid):
    found = []

    @ctypes.WINFUNCTYPE(w.BOOL, w.HWND, w.LPARAM)
    def look(h, _):
        owner = w.DWORD()
        user.GetWindowThreadProcessId(w.HWND(h), ctypes.byref(owner))
        name = ctypes.create_unicode_buffer(64)
        user.GetClassNameW(w.HWND(h), name, 64)
        if owner.value == pid and name.value == "LeanGtkWindow":
            found.append(h)
        return True
    end = time.monotonic() + 10
    while not found and time.monotonic() < end:
        user.EnumWindows(look, 0)
        time.sleep(0.02)
    need(found, "the program shows no window")
    return found[0]


def colour(icon, side):
    screen = user.GetDC(None)
    memory = gdi.CreateCompatibleDC(screen)
    gdi.SelectObject(memory, gdi.CreateCompatibleBitmap(screen, side, side))
    need(user.DrawIconEx(memory, 0, 0, icon, side, side, 0, None, 3), "DrawIconEx")
    c = gdi.GetPixel(memory, side // 2, side // 2)
    return c & 255, c >> 8 & 255, c >> 16


@contextlib.contextmanager
def scratch():
    folder = pathlib.Path(tempfile.mkdtemp(prefix="lgtk-program-"))
    try:
        yield folder
    finally:
        # Windows holds a program for a moment after its end.
        end = time.monotonic() + 10
        while folder.exists():
            shutil.rmtree(folder, ignore_errors=time.monotonic() < end)
            time.sleep(0.1)


with scratch() as folder:
    small, large, wide, odd = (folder / n for n in ("small.png", "large.png", "wide.png", "odd.ico"))
    small.write_bytes(png(32, (200, 30, 20)))
    large.write_bytes(png(256, (20, 40, 200)))
    wide.write_bytes(png(300, (0, 0, 0)))
    odd.write_bytes(struct.pack("<HHHBBBBHHII", 0, 1, 1, 32, 32, 0, 0, 1, 32, 9999, 22))
    program = folder / "Grüße.exe"

    refuses("no executable", folder / "none.exe", program)
    refuses("no program", small, program)
    refuses("the same place", HELLO, HELLO)
    refuses("a large icon", HELLO, program, "--icon", wide)
    refuses("a broken icon", HELLO, program, "--icon", odd)
    refuses("two icons of one size", HELLO, program, "--icon", small, small)
    refuses("a version of words", HELLO, program, "--version", "one")
    refuses("a large version", HELLO, program, "--version", "1.70000")
    need(sorted(folder.iterdir()) == sorted([small, large, wide, odd]), "a refusal leaves a file")

    before = HELLO.read_bytes()
    result = make(HELLO, program, "--name", "Grüße & <Lean>", "--version", "1.2.3", "--icon", small, large)
    need(result.returncode == 0, result.stderr)
    need(HELLO.read_bytes() == before, "the executable of Lake changed")
    again = folder / "again.exe"
    # The .ico form of the same pictures, and a second time over the first.
    entries = b"".join(struct.pack("<BBBBHHII", s % 256, s % 256, 0, 0, 1, 32, len(p.read_bytes()), at) for s, p, at in
                       ((32, small, 38), (256, large, 38 + small.stat().st_size)))
    (folder / "both.ico").write_bytes(struct.pack("<HHH", 0, 1, 2) + entries + small.read_bytes() + large.read_bytes())
    for _ in range(2):
        result = make(HELLO, again, "--name", "Grüße & <Lean>", "--version", "1.2.3", "--icon", folder / "both.ico")
        need(result.returncode == 0, result.stderr)
    need(len(again.read_bytes()) == len(program.read_bytes()), "an .ico and its pictures give two programs")

    says = subprocess.run(["powershell", "-NoProfile", "-Command",
        "[Console]::OutputEncoding = [Text.Encoding]::UTF8; $v = (Get-Item -LiteralPath $env:LGTK_PROGRAM).VersionInfo; "
        "$v.FileDescription; $v.ProductName; $v.ProductVersion; $v.FileVersionRaw.ToString(); $v.OriginalFilename"],
        env={**os.environ, "LGTK_PROGRAM": str(program)}, capture_output=True, text=True, encoding="utf-8")
    need(says.stdout.split("\n")[:5] == ["Grüße & <Lean>"] * 2 + ["1.2.3", "1.2.3.0", "Grüße.exe"],
         f"Windows reads {says.stdout!r} {says.stderr}")

    # The executable of Lake gets a console of its own, and the program must not have one.
    for path, console in ((program, False), (HELLO.resolve(), True)):
        proc = subprocess.Popen([path], creationflags=0x10 if console else 0, close_fds=True)
        try:
            h = window_of(proc.pid)
            icon = user.GetClassLongPtrW(h, -14)  # GCLP_HICON
            if console:
                need(not icon, "an executable without an icon has one")
            else:
                side = user.GetSystemMetrics(11)  # SM_CXICON
                need(icon, "the window has no icon")
                expected = (200, 30, 20) if side <= 32 else (20, 40, 200)
                seen = colour(icon, side)
                need(all(abs(a - b) < 12 for a, b in zip(seen, expected)), f"the icon is {seen}, not {expected}")
            kernel.FreeConsole()
            attached = kernel.AttachConsole(proc.pid)
            kernel.FreeConsole()
            kernel.AttachConsole(-1)
            need(bool(attached) == console, f"{path.name}: console {bool(attached)}, expected {console}")
            user.PostMessageW(h, 0x10, 0, 0)  # WM_CLOSE
            need(proc.wait(timeout=10) == 0, f"{path.name} ended with {proc.returncode}")
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
    print("win-program: an icon, a name, a version and no console window", flush=True)

    # Printing is no error where nobody can read it. The start is that of the desktop: no handles.
    printer = pathlib.Path(sys.argv[1]).resolve()
    result = make(printer, folder / "printer.exe")
    need(result.returncode == 0, result.stderr)
    shell = subprocess.run(["powershell", "-NoProfile", "-Command",
        "$p = Start-Process -FilePath $env:LGTK_PROGRAM -WorkingDirectory $env:LGTK_FOLDER -PassThru; "
        "$null = $p.Handle; if ($p.WaitForExit(10000)) { $p.ExitCode } else { $p.Kill(); 'hangs' }"],
        env={**os.environ, "LGTK_PROGRAM": str(folder / "printer.exe"), "LGTK_FOLDER": str(folder)},
        capture_output=True, text=True)
    need(shell.stdout.strip() == "7", f"a program that prints ended with {shell.stdout.strip()} {shell.stderr}")
    need((folder / "printed.txt").read_text() == "went on 0", "the printing program did not go on")
    piped = subprocess.run([folder / "printer.exe"], input=b"hello\n", capture_output=True, cwd=folder)
    need((piped.returncode, piped.stdout, piped.stderr) == (7, b"printed\n", b"printed too\n"), f"piped: {piped}")
    need((folder / "printed.txt").read_text() == "went on 6", "the piped program did not read")
print("win-program: ok, a program may print with and without a reader")

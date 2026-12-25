"""Make a Windows program from an executable that Lake built (docs/windows.md, "Programs", task 22.13a).

  python3 scripts/win-program.py .lake/build/bin/notebook.exe Notebook.exe \\
      --name "Factor notebook" --version 1.2.0 --icon notebook.ico

The copy opens no console window and has a manifest, the name and version that Windows shows, and
an icon, also for its windows. `--icon` takes one .ico file, or square .png files of different sizes
(up to 256), for example --icon small.png large.png. The executable that Lake built stays as it is: start
that one to see what the program prints. Needs Windows and nothing else.
"""
import argparse, ctypes, ctypes.wintypes as w, os, pathlib, re, shutil, struct, sys, tempfile
from xml.sax.saxutils import escape

ICON, ICONS, VERSION, MANIFEST = 3, 14, 16, 24
NEUTRAL, ENGLISH = 0, 0x409


def stop(what):
    raise SystemExit(f"win-program: {what}")


def manifest(name):
    # Windows wants the density before the first window, and paths of more than 260 units need a word.
    return f"""<?xml version="1.0" encoding="UTF-8" standalone="yes"?>
<assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0">
  <description>{escape(name)}</description>
  <trustInfo xmlns="urn:schemas-microsoft-com:asm.v3"><security><requestedPrivileges>
    <requestedExecutionLevel level="asInvoker" uiAccess="false"/>
  </requestedPrivileges></security></trustInfo>
  <compatibility xmlns="urn:schemas-microsoft-com:compatibility.v1"><application>
    <supportedOS Id="{{8e0f7a12-bfb3-4fe8-b9a5-48fd50a15a9a}}"/>
  </application></compatibility>
  <application xmlns="urn:schemas-microsoft-com:asm.v3"><windowsSettings>
    <dpiAwareness xmlns="http://schemas.microsoft.com/SMI/2016/WindowsSettings">PerMonitorV2</dpiAwareness>
    <longPathAware xmlns="http://schemas.microsoft.com/SMI/2016/WindowsSettings">true</longPathAware>
  </windowsSettings></application>
  <dependency><dependentAssembly>
    <assemblyIdentity type="win32" name="Microsoft.Windows.Common-Controls" version="6.0.0.0"
      processorArchitecture="*" publicKeyToken="6595b64144ccf1df" language="*"/>
  </dependentAssembly></dependency>
</assembly>
""".encode()


def icons(paths):
    """Pairs of the 12 bytes that an .ico and a program share, and the picture."""
    found = []
    for path in paths:
        data = path.read_bytes()
        if data[:8] == b"\x89PNG\r\n\x1a\n" and data[12:16] == b"IHDR":
            width, height = struct.unpack(">II", data[16:24])
            if width != height or not 0 < width <= 256:
                stop(f"{path}: an icon is square and at most 256 pixels wide, not {width}x{height}")
            found.append((struct.pack("<BBBBHHI", width % 256, height % 256, 0, 0, 1, 32, len(data)), data))
        elif data[:4] == b"\0\0\1\0" and len(data) >= 6:
            count = struct.unpack_from("<H", data, 4)[0]
            for i in range(count):
                entry = data[6 + 16 * i:22 + 16 * i]
                if len(entry) != 16:
                    stop(f"{path}: a broken .ico file")
                size, start = struct.unpack("<II", entry[8:])
                if not size or start + size > len(data):
                    stop(f"{path}: a broken .ico file")
                found.append((entry[:12], data[start:start + size]))
        else:
            stop(f"{path} is neither an .ico nor a .png file")
    sizes = [e[0] for e, _ in found if e[6:8] == b"\x20\0"]
    if len(set(sizes)) != len(sizes):
        stop("two icons have the same size")
    return found


def version_info(name, version, file):
    numbers = ([int(n) for n in version.split(".")] + [0] * 4)[:4]

    def node(key, value=b"", text=False, children=()):
        body = key.encode("utf-16-le") + b"\0\0"
        body += b"\0" * (-(6 + len(body)) % 4) + value
        for child in children:
            body += b"\0" * (-(6 + len(body)) % 4) + child
        return struct.pack("<HHH", 6 + len(body), len(value) // 2 if text else len(value), text) + body

    def line(key, value):
        return node(key, value.encode("utf-16-le") + b"\0\0", True)

    high, low = numbers[0] << 16 | numbers[1], numbers[2] << 16 | numbers[3]
    fixed = struct.pack("<13I", 0xFEEF04BD, 0x10000, high, low, high, low, 0x3F, 0, 0x40004, 1, 0, 0, 0)
    lines = [line("FileDescription", name), line("FileVersion", version), line("OriginalFilename", file),
             line("ProductName", name), line("ProductVersion", version)]
    return node("VS_VERSION_INFO", fixed, children=[
        node("StringFileInfo", text=True, children=[node("040904B0", text=True, children=lines)]),
        node("VarFileInfo", text=True, children=[node("Translation", struct.pack("<HH", 0x409, 0x4B0))])])


def no_console(path):
    """Set the subsystem from 3 (a console program) to 2 (a program with windows)."""
    with open(path, "r+b") as f:
        head = f.read(4096)
        if head[:2] != b"MZ" or len(head) < 64:
            stop("the first file is not a Windows program")
        pe = struct.unpack_from("<I", head, 60)[0]
        if pe + 94 > len(head) or head[pe:pe + 4] != b"PE\0\0" or struct.unpack_from("<H", head, pe + 24)[0] != 0x20B:
            stop("the first file is not a 64-bit Windows program")
        if struct.unpack_from("<H", head, pe + 92)[0] not in (2, 3):
            stop("the first file is neither a console program nor one with windows")
        f.seek(pe + 92)
        f.write(struct.pack("<H", 2))


def add(path, resources):
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.BeginUpdateResourceW.restype = w.HANDLE
    kernel.BeginUpdateResourceW.argtypes = w.LPCWSTR, w.BOOL
    kernel.UpdateResourceW.argtypes = w.HANDLE, ctypes.c_void_p, ctypes.c_void_p, w.WORD, ctypes.c_char_p, w.DWORD
    kernel.EndUpdateResourceW.argtypes = w.HANDLE, w.BOOL
    update = kernel.BeginUpdateResourceW(str(path), False)
    if not update:
        raise ctypes.WinError(ctypes.get_last_error())
    good = all([kernel.UpdateResourceW(update, kind, number, language, data, len(data))
                for kind, number, language, data in resources])
    error = ctypes.get_last_error()
    if not kernel.EndUpdateResourceW(update, not good):
        raise ctypes.WinError(ctypes.get_last_error())
    if not good:
        raise ctypes.WinError(error)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("built", type=pathlib.Path, help="the executable that Lake built")
    parser.add_argument("program", type=pathlib.Path, help="the program to write")
    parser.add_argument("--name", help="what Windows calls it, for example in the Task Manager")
    parser.add_argument("--version", default="1.0.0", help="up to four numbers (1.0.0)")
    parser.add_argument("--icon", type=pathlib.Path, nargs="+", default=[], help="one .ico, or .png files")
    a = parser.parse_args()
    if sys.platform != "win32":
        stop("needs Windows")
    if not re.fullmatch(r"\d{1,5}(\.\d{1,5}){0,3}", a.version) or any(int(n) > 65535 for n in a.version.split(".")):
        stop("a version is up to four numbers below 65536 with dots between them")
    name = a.name or a.program.stem
    if any(ord(c) < 32 for c in name):
        stop("the name has a control character")
    for path in [a.built, *a.icon]:
        if not path.is_file():
            stop(f"{path} does not exist")
    if a.program.exists() and os.path.samefile(a.built, a.program):
        stop("give the program another place than the executable that Lake built")
    pictures = icons(a.icon)
    resources = [(MANIFEST, 1, NEUTRAL, manifest(name)),
                 (VERSION, 1, ENGLISH, version_info(name, a.version, a.program.name))]
    if pictures:
        group = struct.pack("<HHH", 0, 1, len(pictures))
        for number, (entry, data) in enumerate(pictures, 1):
            group += entry + struct.pack("<H", number)
            resources.append((ICON, number, NEUTRAL, data))
        resources.append((ICONS, 1, NEUTRAL, group))
    # Beside the target, so that the last step is a rename and a failure leaves the old program.
    handle, work = tempfile.mkstemp(suffix=".exe", dir=a.program.resolve().parent)
    os.close(handle)
    try:
        shutil.copyfile(a.built, work)
        no_console(work)
        add(work, resources)
        os.replace(work, a.program)
    except OSError as e:
        stop(e)
    finally:
        pathlib.Path(work).unlink(missing_ok=True)
    print(f"win-program: {a.program}")


if __name__ == "__main__":
    main()

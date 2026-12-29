"""Write the pins of c/lgtk_launch.c: sandbox-pins.py PROGRAM HEADER [PLACE] (docs/restricted-linux.md).

The pinned files are the program, its loader, then the libraries that the loader finds. PLACE is the path at which
the program will be installed.
"""
import hashlib
import re
import subprocess
import sys

program, header = sys.argv[1:3]
place = sys.argv[3] if len(sys.argv) > 3 else program
LOADER = "/lib/ld-linux-aarch64.so.1"
LIBRARIES = {"libc.so.6", "libm.so.6", "libpthread.so.0", "libdl.so.2", "librt.so.1"}
if (LOADER.encode() + b"\0") not in open(program, "rb").read():
    raise SystemExit(f"sandbox-pins: the program has another loader than {LOADER}")
listed = subprocess.run([LOADER, "--list", program], env={}, check=True, capture_output=True, text=True).stdout
found = dict(re.findall(r"^\s*(\S+) => (/\S+) \(0x", listed, re.M))
if set(found) != LIBRARIES:
    raise SystemExit(f"sandbox-pins: expected the libraries {sorted(LIBRARIES)}, found {sorted(found)}")


def text(path):
    return "".join(chr(b) if chr(b).isalnum() and b < 128 or chr(b) in "/._-+" else f"\\{b:03o}" for b in path.encode())


with open(header, "w", encoding="ascii") as f:
    f.write("/* Written by scripts/sandbox-pins.py. The program and the loader come first. */\n"
            "static const struct { const char *path; unsigned char sha256[32]; } lgtk_pins[] = {\n")
    for path in [place, LOADER, *(found[n] for n in sorted(found))]:
        digest = hashlib.sha256(open(program if path == place else path, "rb").read()).digest()
        f.write(f'    {{ "{text(path)}", {{ {", ".join(map(str, digest))} }} }},\n')
    f.write("};\n")

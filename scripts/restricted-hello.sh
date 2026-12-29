#!/usr/bin/env bash
# Build and start Hello in the sandbox of docs/restricted-linux.md, on the X11 display of $DISPLAY.
#   scripts/restricted-hello.sh [--build]    (--build: do not start it)
# The launcher is compiled with the SHA-256 of the program, the loader and the libraries as they are now,
# so a change of any of them needs a new build. It refuses a system without the sandbox. This script
# refuses too, with the same exit code 82, and never starts the program in another way.
# 9c.test and 9c.pin are open, so a start is no evidence for a claim about cameras.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "${1:-}" in ''|--build) ;; *) echo "usage: restricted-hello.sh [--build]" >&2; exit 64 ;; esac
if [[ "$(uname -s) $(uname -m)" != "Linux aarch64" ]]; then
  echo "restricted-hello: refused, the sandbox was tested on aarch64 Linux only, and this is $(uname -s) $(uname -m)" >&2
  exit 82
fi
lake build sealed-hello >&2
out="$PWD/.lake/build/sandbox"
mkdir -p "$out"
python3 -I - "$PWD/.lake/build/bin/sealed-hello" "$out/lgtk_pins.h" <<'PY'
"""The pinned files: the program, its loader, then the libraries that the loader finds."""
import hashlib
import re
import subprocess
import sys

program, header = sys.argv[1:]
LOADER = "/lib/ld-linux-aarch64.so.1"
LIBRARIES = {"libc.so.6", "libm.so.6", "libpthread.so.0", "libdl.so.2", "librt.so.1"}
if (LOADER.encode() + b"\0") not in open(program, "rb").read():
    raise SystemExit(f"restricted-hello: the program has another loader than {LOADER}")
listed = subprocess.run([LOADER, "--list", program], env={}, check=True, capture_output=True, text=True).stdout
found = dict(re.findall(r"^\s*(\S+) => (/\S+) \(0x", listed, re.M))
if set(found) != LIBRARIES:
    raise SystemExit(f"restricted-hello: expected the libraries {sorted(LIBRARIES)}, found {sorted(found)}")


def text(path):
    return "".join(chr(b) if chr(b).isalnum() and b < 128 or chr(b) in "/._-+" else f"\\{b:03o}" for b in path.encode())


with open(header, "w", encoding="ascii") as f:
    f.write("/* Written by scripts/restricted-hello.sh. The program and the loader come first. */\n"
            "static const struct { const char *path; unsigned char sha256[32]; } lgtk_pins[] = {\n")
    for path in [program, LOADER, *(found[n] for n in sorted(found))]:
        digest = hashlib.sha256(open(path, "rb").read()).digest()
        f.write(f'    {{ "{text(path)}", {{ {", ".join(map(str, digest))} }} }},\n')
    f.write("};\n")
PY
# Static, so that nothing but this file decides what the launcher does.
"${CC:-cc}" -std=c11 -O2 -static -Wall -Wextra -Werror -Ic "-I$out" c/lgtk_launch.c -o "$out/launch"
[[ "${1:-}" != --build ]] || exit 0

if [[ ! "${DISPLAY:-}" =~ ^:([0-9]+)(\.[0-9]+)?$ ]]; then
  echo "restricted-hello: DISPLAY must name a local display such as :0" >&2
  exit 64
fi
# The launcher refuses a terminal, because a program can type into its terminal.
"$out/launch" "${BASH_REMATCH[1]}" "${XAUTHORITY:-$HOME/.Xauthority}" 2>&1 | cat

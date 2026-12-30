#!/usr/bin/env bash
# Build and start Hello in the sandbox of docs/restricted-linux.md, on the X11 display of $DISPLAY.
#   scripts/restricted-hello.sh [--build]             (--build: do not start it)
#   scripts/restricted-hello.sh --stage PLACE FOLDER  put into FOLDER the set that root can copy to PLACE:
#                                                     sealed-hello, launch and lgtk_pins.h
# The launcher is compiled with the SHA-256 of the program, the loader and the libraries as they are now,
# so a change of any of them needs a new build. It refuses a system without the sandbox. This script
# refuses too, with the same exit code 82, and never starts the program in another way.
# A start from here is no evidence for a claim about cameras: this user can write to the files. See
# "A pinned installation" in docs/restricted-linux.md and scripts/profile-evidence.py.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "${1:-}:$#" in
  :0|--build:1) ;;
  --stage:3) [[ "$2" == /* && "$3" == /* ]] || { echo "restricted-hello: PLACE and FOLDER must start with /" >&2; exit 64; } ;;
  *) echo "usage: restricted-hello.sh [--build | --stage PLACE FOLDER]" >&2; exit 64 ;;
esac
if [[ "$(uname -s) $(uname -m)" != "Linux aarch64" ]]; then
  echo "restricted-hello: refused, the sandbox was tested on aarch64 Linux only, and this is $(uname -s) $(uname -m)" >&2
  exit 82
fi
lake build sealed-hello >&2
out="$PWD/.lake/build/sandbox"
program="$PWD/.lake/build/bin/sealed-hello" place="$PWD/.lake/build/bin/sealed-hello"
if [[ "${1:-}" == --stage ]]; then
  out="$3" place="$2/sealed-hello"
  mkdir -p "$out"
  cp "$program" "$out/sealed-hello"
fi
mkdir -p "$out"
python3 -I scripts/sandbox-pins.py "$program" "$out/lgtk_pins.h" "$place"
# Static, so that nothing but this file decides what the launcher does.
"${CC:-cc}" -std=c11 -O2 -static -Wall -Wextra -Werror -Ic "-I$out" c/lgtk_launch.c -o "$out/launch"
[[ $# == 0 ]] || exit 0

if [[ ! "${DISPLAY:-}" =~ ^:([0-9]+)(\.[0-9]+)?$ ]]; then
  echo "restricted-hello: DISPLAY must name a local display such as :0" >&2
  exit 64
fi
# The launcher refuses a terminal, because a program can type into its terminal.
"$out/launch" "${BASH_REMATCH[1]}" "${XAUTHORITY:-$HOME/.Xauthority}" 2>&1 | cat

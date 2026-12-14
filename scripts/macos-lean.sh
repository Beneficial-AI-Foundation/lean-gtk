#!/usr/bin/env bash
# Plan.md §3.4, R-NES-6. Run from the repository root using its pinned Lean.
# scripts/macos-lean.sh --test /tmp/mac-abi       # portable ABI test executable
# scripts/macos-lean.sh ROOT.c OUTPUT [LINK_INPUT...]
# Use the generated Lean executable root and the same import objects,
# archives and extra linker flags as its Lake target. Omit the original
# root object, the two AppKit objects and Linux-only transports.
# Example for a self-contained Lean smoke root:
#   lake env lean -c /tmp/Smoke.c Smoke.lean
#   scripts/macos-lean.sh /tmp/Smoke.c /tmp/Smoke
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
usage() { echo "usage: $0 --test OUTPUT | ROOT.c OUTPUT [LINK_INPUT...]" >&2; exit 2; }
[[ $# -ge 2 && -n $2 && $2 != -* ]] || usage
wrapper="$root/c/macos/lgtk_appkit_lean.c"
client=$1
output=$2
shift 2
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
# The bundled Lean compiler may have no system libc headers. Compile
# portable C with the system compiler and use leanc for runtime linkage.
cc=(cc -std=c11 -Wall -Wextra -isystem "$(lean --print-prefix)/include" -I"$root/c/macos")
"${cc[@]}" -c "$wrapper" -o "$tmp/bridge.o"
if [[ "$client" == --test ]]; then
    [[ $# == 0 ]] || usage
    "${cc[@]}" -c "$root/Tests/Backend/AppKitLean.c" -o "$tmp/test.o"
    lake env leanc "$tmp/test.o" "$tmp/bridge.o" -o "$output"
    exit 0
fi
[[ "$client" == *.c && "$client" != -* && -f "$client" ]] || usage
if [[ "$(uname -s)" != Darwin ]]; then
    echo "macos-lean: native build requires macOS and the Apple SDK" >&2
    exit 1
fi
"$root/scripts/macos-build.sh" "$tmp/appkit.o"
# Only the client root is renamed. AppKit owns main and launches the client.
lake env leanc -Dmain=lgtk_appkit_client_main -c "$client" -o "$tmp/client.o"
lake env leanc "$tmp/client.o" "$tmp/bridge.o" "$tmp/appkit.o" "$@" \
    -framework AppKit -framework QuartzCore -framework CoreGraphics \
    -framework Foundation -framework CoreFoundation -o "$output"

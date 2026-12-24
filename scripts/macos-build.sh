#!/usr/bin/env bash
# Plan.md §3.4, R-NES-6. From anywhere, with Xcode command line tools:
#   scripts/macos-build.sh                         # build the shim object
#   scripts/macos-build.sh --test /tmp/appkit-test # link the native C test
#   /tmp/appkit-test                               # requires WindowServer
# LGTK_SANITIZE=address,undefined,... builds either with sanitizers (scripts/macos-sanitize.sh).
# leanc cannot link such an object.
#
# For a Lean executable compile ONLY the generated root translation unit
# with the rename below. Link the resulting object in place of the original
# root object. Keep the normal Lean libraries, imports and other link inputs.
#   lake env leanc -Dmain=lgtk_appkit_client_main -c Root.c -o Root.mac.o
#   lake env leanc Root.mac.o ... .lake/build/c/lgtk_appkit.o \
#     -framework AppKit -framework QuartzCore -framework CoreGraphics \
#     -framework Foundation -framework CoreFoundation -framework IOSurface -o MyApp
# No custom linker entry or additional definition of main is needed.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
usage() { echo "usage: $0 [OBJECT | --test EXECUTABLE]" >&2; exit 2; }
test_mode=0
case $# in
  0) out="$root/.lake/build/c/lgtk_appkit.o" ;;
  1) [[ "$1" != -* && -n "$1" ]] || usage; out=$1 ;;
  2) [[ "$1" == --test && -n "$2" ]] || usage; test_mode=1; out=$2 ;;
  *) usage ;;
esac
if [[ "$(uname -s)" != Darwin ]]; then
    echo "macos-build: requires macOS and the Apple SDK" >&2
    exit 1
fi
mkdir -p "$(dirname "$out")"
source "$root/scripts/macos-sanitize.sh"
cc=(xcrun --sdk macosx clang -std=c11 -D_DARWIN_C_SOURCE -Wall -Wextra -I"$root/c/macos"
    ${instrument[@]+"${instrument[@]}"})
shim="$root/c/macos/lgtk_appkit.m"
if (( test_mode )); then
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT
    "${cc[@]}" -Dmain=lgtk_appkit_client_main -c "$root/Tests/Backend/AppKit.c" -o "$tmp/client.o"
    "${cc[@]}" -DLGTK_TEST -fobjc-arc -fblocks "$shim" "$tmp/client.o" -o "$out" \
        -framework AppKit -framework QuartzCore -framework CoreGraphics \
        -framework Foundation -framework CoreFoundation -framework IOSurface
else
    "${cc[@]}" -fobjc-arc -fblocks -c "$shim" -o "$out"
fi

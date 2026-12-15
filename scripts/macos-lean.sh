#!/usr/bin/env bash
# Plan.md §3.4, R-NES-6. Run from the repository root using its pinned Lean.
# scripts/macos-lean.sh --test /tmp/mac-abi       # portable ABI test executable
# scripts/macos-lean.sh --driver-test OUTPUT       # portable Lean driver executable
# scripts/macos-lean.sh --driver ROOT.lean OUTPUT  # macOS client importing LeanGtk.Driver.Mac
# scripts/macos-lean.sh ROOT.c OUTPUT [LINK_INPUT...]
# Use the generated Lean executable root and the same import objects,
# archives and extra linker flags as its Lake target. Omit the original
# root object, the two AppKit objects and Linux-only transports.
# Example for a self-contained Lean smoke root:
#   lake env lean -c /tmp/Smoke.c Smoke.lean
#   scripts/macos-lean.sh /tmp/Smoke.c /tmp/Smoke
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
usage() { echo "usage: $0 --test OUTPUT | --driver-test OUTPUT | --driver ROOT.lean OUTPUT | ROOT.c OUTPUT [LINK_INPUT...]" >&2; exit 2; }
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
if [[ "$client" != --driver-test && "$(uname -s)" != Darwin ]]; then
    echo "macos-lean: native build requires macOS and the Apple SDK" >&2
    exit 1
fi
portable=0
case "$client" in
    --driver|--driver-test)
        if [[ "$client" == --driver ]]; then
            [[ $# == 1 && -n $1 && $1 != -* ]] || usage
            source=$output
            output=$1
        else
            [[ $# == 0 ]] || usage
            source="$root/scripts/macos-fixtures/Client.lean"
            portable=1
        fi
        [[ "$source" == *.lean && -f "$source" ]] || usage
        # Lake returns the current archive, including the linked font assets.
        # Static linkage selects only objects reachable from the client root.
        library=$(lake query LeanGtk:static)
        lake env lean -R "$(dirname "$source")" -c "$tmp/root.c" "$source"
        set -- "$library"
        client="$tmp/root.c"
        ;;
    *) [[ "$client" == *.c && "$client" != -* && -f "$client" ]] || usage ;;
esac
if (( portable )); then
    "${cc[@]}" -c "$root/Tests/Backend/AppKitDriver.c" -o "$tmp/appkit.o"
else
    # leanc's bundled clang and ld64.lld do not inherit xcrun's SDK search
    # paths. Point the linker at the SDK stubs, including transitive imports.
    # This link uses only objects, so clang cannot infer the ObjC runtime.
    sdk="$(xcrun --sdk macosx --show-sdk-path)"
    if [[ "$sdk" != /* || ! -d "$sdk/System/Library/Frameworks" || ! -d "$sdk/usr/lib" ]]; then
        echo "macos-lean: invalid macOS SDK path: $sdk" >&2
        exit 1
    fi
    "$root/scripts/macos-build.sh" "$tmp/appkit.o"
    set -- "$@" --sysroot="$sdk" -F"$sdk/System/Library/Frameworks" -L"$sdk/usr/lib" -lobjc \
        -framework AppKit -framework QuartzCore -framework CoreGraphics \
        -framework Foundation -framework CoreFoundation
fi
# Only the client root is renamed. AppKit owns main and launches the client.
lake env leanc -Dmain=lgtk_appkit_client_main -c "$client" -o "$tmp/client.o"
lake env leanc "$tmp/client.o" "$tmp/bridge.o" "$tmp/appkit.o" "$@" -o "$output"

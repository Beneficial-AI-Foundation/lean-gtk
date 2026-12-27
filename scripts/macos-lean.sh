#!/usr/bin/env bash
# Plan.md §3.4, R-NES-6. Run from the repository root using its pinned Lean.
# scripts/macos-lean.sh --test /tmp/mac-abi       # portable ABI test executable
# scripts/macos-lean.sh --driver-test OUTPUT       # portable Lean driver executable
# scripts/macos-lean.sh --driver ROOT.lean OUTPUT  # macOS client importing LeanGtk.Driver.Mac
# scripts/macos-lean.sh --sound-test OUTPUT        # portable sound driver test, fake AudioToolbox
# scripts/macos-lean.sh --sound ROOT.lean OUTPUT   # macOS program with sound and no window
# scripts/macos-lean.sh ROOT.c OUTPUT [LINK_INPUT...]
# LGTK_SANITIZE=address,undefined (or thread) builds the C of --sound-test with sanitizers.
# A native build refuses it: leanc has no sanitizer runtime.
# MACOSX_DEPLOYMENT_TARGET is the oldest macOS that the program says it runs on, by default this one.
# Use the generated Lean executable root and the same import objects,
# archives and extra linker flags as its Lake target. Omit the original
# root object, the two AppKit objects and Linux-only transports.
# Example for a self-contained Lean smoke root:
#   lake env lean -c /tmp/Smoke.c Smoke.lean
#   scripts/macos-lean.sh /tmp/Smoke.c /tmp/Smoke
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
usage() { echo "usage: $0 --test OUTPUT | --driver-test OUTPUT | --driver ROOT.lean OUTPUT | --sound-test OUTPUT | --sound ROOT.lean OUTPUT | ROOT.c OUTPUT [LINK_INPUT...]" >&2; exit 2; }
[[ $# -ge 2 && -n $2 && $2 != -* ]] || usage
wrapper="$root/c/macos/lgtk_appkit_lean.c"
client=$1
output=$2
shift 2
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
# Lake compiled the archive for macOS 99.0, see below. Only the linker's note about that is left out.
link() { lake env leanc "$@" 2> >(grep -v 'was built for newer' >&2); }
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
if [[ "$client" != --driver-test && "$client" != --sound-test && "$(uname -s)" != Darwin ]]; then
    echo "macos-lean: native build requires macOS and the Apple SDK" >&2
    exit 1
fi
if [[ "$client" != --driver-test && "$client" != --sound-test && -n "${LGTK_SANITIZE:-}" ]]; then
    echo "macos-lean: no sanitizers in a native build: leanc has no runtime for them" >&2
    exit 1
fi
portable=0
window=1
case "$client" in
    --driver|--driver-test|--sound|--sound-test)
        case "$client" in --sound*) window=0 ;; esac
        if [[ "$client" == --driver || "$client" == --sound ]]; then
            [[ $# == 1 && -n $1 && $1 != -* ]] || usage
            source=$output
            output=$1
        else
            [[ $# == 0 ]] || usage
            source="$root/scripts/macos-fixtures/$([[ $window == 1 ]] && echo Client || echo Sound).lean"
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
# The sound shim and its bridge: every warning is an error.
sound=("${cc[@]}" -O2 -Werror)
if (( portable && !window )); then
    cflags=()
    if [[ -n "${LGTK_SANITIZE:-}" ]]; then
        cflags=(-g "-fsanitize=$LGTK_SANITIZE" -fno-sanitize-recover=all)
    fi
    "${sound[@]}" ${cflags[@]+"${cflags[@]}"} -c "$root/c/macos/lgtk_audio_lean.c" -o "$tmp/sound.o"
    "${sound[@]}" ${cflags[@]+"${cflags[@]}"} -c "$root/scripts/macos-fixtures/SoundFake.c" -o "$tmp/audio.o"
    lake env leanc -c "$client" -o "$tmp/client.o"
    if [[ -n "${LGTK_SANITIZE:-}" ]]; then
        # The system compiler has the sanitizer runtime; leanc has not.
        lib="$(lean --print-prefix)/lib/lean"
        cc "${cflags[@]}" "$tmp/client.o" "$tmp/sound.o" "$tmp/audio.o" "$@" -L"$lib" \
            -lleanshared -lleanshared_1 -lleanshared_2 -lInit_shared -Wl,-rpath,"$lib" -lm -pthread -o "$output"
    else
        lake env leanc "$tmp/client.o" "$tmp/sound.o" "$tmp/audio.o" "$@" -o "$output"
    fi
    exit 0
fi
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
    # Apple's linker: the bundled ld64.lld cannot read the library lists of newer SDKs
    # (macOS 27: "unknown target arm64e.x1-macos").
    ld="$(xcrun --sdk macosx --find ld)"
    # Without this leanc writes macOS 99.0 into the program. It then starts from a shell, but not from the
    # Finder or with open(1): Launch Services refuses it with error -10825.
    if [[ -z "${MACOSX_DEPLOYMENT_TARGET:-}" ]]; then
        MACOSX_DEPLOYMENT_TARGET="$(sw_vers -productVersion | cut -d. -f1,2)"
    fi
    export MACOSX_DEPLOYMENT_TARGET
    "${sound[@]}" -c "$root/c/macos/lgtk_audio_lean.c" -o "$tmp/sound.o"
    xcrun --sdk macosx clang -std=c11 -O2 -Wall -Wextra -Werror \
        -c "$root/c/macos/lgtk_audio.c" -o "$tmp/audio.o"
    if (( !window )); then
        lake env leanc -c "$client" -o "$tmp/client.o"
        link "$tmp/client.o" "$tmp/sound.o" "$tmp/audio.o" "$@" --ld-path="$ld" --sysroot="$sdk" \
            -F"$sdk/System/Library/Frameworks" -L"$sdk/usr/lib" -framework AudioToolbox -o "$output"
        exit 0
    fi
    "$root/scripts/macos-build.sh" "$tmp/appkit.o"
    set -- "$tmp/sound.o" "$tmp/audio.o" "$@" \
        --ld-path="$ld" --sysroot="$sdk" -F"$sdk/System/Library/Frameworks" -L"$sdk/usr/lib" -lobjc \
        -framework AppKit -framework QuartzCore -framework CoreGraphics \
        -framework Foundation -framework CoreFoundation -framework IOSurface \
        -framework AudioToolbox
fi
# Only the client root is renamed. AppKit owns main and launches the client.
lake env leanc -Dmain=lgtk_appkit_client_main -c "$client" -o "$tmp/client.o"
link "$tmp/client.o" "$tmp/bridge.o" "$tmp/appkit.o" "$@" -o "$output"

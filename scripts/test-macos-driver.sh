#!/usr/bin/env bash
# Portable ABI and generated worker checks. No WindowServer or Apple SDK.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
scripts/macos-lean.sh --test "$tmp/abi"
"$tmp/abi"
scripts/macos-lean.sh --driver-test "$tmp/worker"
"$tmp/worker"

# Exercise both native links without an Apple SDK. Keep the path with a
# space to catch accidental splitting of xcrun's result or client archives.
(
    export BASH_ENV="$PWD/scripts/macos-fixtures/Link.bash"
    export SDK_FIXTURE="$tmp/Apple SDK" LINK_ARGS="$tmp/args"
    mkdir -p "$SDK_FIXTURE/System/Library/Frameworks" "$SDK_FIXTURE/usr/lib"
    expected=(--sysroot="$SDK_FIXTURE" -F"$SDK_FIXTURE/System/Library/Frameworks"
        -L"$SDK_FIXTURE/usr/lib" -lobjc -framework AppKit -framework QuartzCore
        -framework CoreGraphics -framework Foundation -framework CoreFoundation)
    scripts/macos-lean.sh --driver scripts/macos-fixtures/Smoke.lean "$tmp/app"
    printf '%s\n' 'Lean library.a' "${expected[@]}" -o "$tmp/app" | diff -u - "$LINK_ARGS"
    touch "$tmp/Root.c"
    scripts/macos-lean.sh "$tmp/Root.c" "$tmp/client" 'Client archive.a' -lm
    printf '%s\n' 'Client archive.a' -lm "${expected[@]}" -o "$tmp/client" | diff -u - "$LINK_ARGS"
    if SDK_FIXTURE="$tmp/missing" scripts/macos-lean.sh "$tmp/Root.c" "$tmp/test" 2>"$tmp/error"; then
        echo 'macos-lean: accepted missing SDK' >&2
        exit 1
    fi
    grep -q 'invalid macOS SDK path' "$tmp/error"
)
echo 'AppKit native link arguments and missing SDK check OK'

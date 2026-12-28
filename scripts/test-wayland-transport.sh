#!/usr/bin/env bash
# Plan.md §3.4. Linux socket pairs and anonymous files only. Set
# LGTK_SANITIZE=1 to run the same fixture under ASan and UBSan.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
    echo "Wayland transport: Linux required, skipping"
    exit 0
fi
tmp="$(mktemp -d /tmp/lgtk-wayland.XXXXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
flags=(-std=c11 -Wall -Wextra -Werror -O2 -pthread -Ic)
if [[ "${LGTK_SANITIZE:-0}" == 1 ]]; then
    flags+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
fi
"${CC:-cc}" "${flags[@]}" c/lgtk_wl.c Tests/Backend/WaylandTransport.c -o "$tmp/transport"
timeout 15 "$tmp/transport"

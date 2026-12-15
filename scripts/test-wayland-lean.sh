#!/usr/bin/env bash
# Plan.md §3.4. Linux-only FFI check, isolated private listener, no compositor.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
    echo "Wayland Lean ABI requires Linux, skipping"
    exit 0
fi
tmp="$(mktemp -d /tmp/lgtk-wl-lean.XXXXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
flags=(-std=c11 -O2 -pthread -Wall -Wextra -Werror -Ic -isystem "$(lean --print-prefix)/include")
# System headers come from cc. The pinned leanc supplies the Lean runtime.
objects=()
for source in c/lgtk_wl.c c/lgtk_wl_lean.c Tests/Backend/WaylandLean.c; do
    obj="$tmp/$(basename "$source").o"
    "${CC:-cc}" "${flags[@]}" -c "$source" -o "$obj"
    objects+=("$obj")
done
lake env leanc "${objects[@]}" -pthread -o "$tmp/test"
timeout 15 "$tmp/test" "$tmp/socket"

#!/usr/bin/env bash
# Plan §3.4, §4.10. Link the public Linux driver with its Lake-selected
# objects and exercise both teardown paths on a fresh private socket.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
    echo "Wayland driver requires Linux, skipping"
    exit 0
fi
tmp="$(mktemp -d /tmp/lgtk-wl-driver.XXXXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
library=$(lake query LeanGtk:static)
lake env lean -R scripts/wayland-fixtures -c "$tmp/main.c" scripts/wayland-fixtures/Client.lean
lake env leanc "$tmp/main.c" "$library" -pthread -o "$tmp/client"
unset WAYLAND_DISPLAY WAYLAND_SOCKET XDG_RUNTIME_DIR
timeout -k 3 30 python3 -I scripts/wayland-fixtures/peer.py "$tmp"

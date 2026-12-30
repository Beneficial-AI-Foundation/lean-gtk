#!/usr/bin/env bash
# Plan §4.11 C-1, review/PLAN.md §5, row 5c. The Wayland driver against a private compositor, two private message
# buses and a MOCK of polkit. No real service is asked and nobody is authenticated.
# Test-only tools: dbus-daemon and its libdbus-1.so.3, Python 3.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
    echo "test-authentication: requires Linux, skipping"
    exit 0
fi
for tool in dbus-daemon python3; do
    if ! command -v "$tool" >/dev/null; then
        if [[ ${CI:-} == 1 || ${CI:-} == true ]]; then
            echo "test-authentication: missing $tool" >&2
            exit 1
        fi
        echo "test-authentication: skipped (missing $tool)"
        exit 0
    fi
done
tmp="$(mktemp -d /tmp/lgtk-auth.XXXXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
library=$(lake query LeanGtk:static)
lake env lean -R scripts/authentication-fixtures -c "$tmp/main.c" scripts/authentication-fixtures/Client.lean
lake env leanc "$tmp/main.c" "$library" -pthread -o "$tmp/client"
unset WAYLAND_DISPLAY WAYLAND_SOCKET XDG_RUNTIME_DIR DBUS_SESSION_BUS_ADDRESS DBUS_SYSTEM_BUS_ADDRESS DISPLAY
timeout -k 3 150 python3 -I scripts/authentication-fixtures/peer.py "$tmp"

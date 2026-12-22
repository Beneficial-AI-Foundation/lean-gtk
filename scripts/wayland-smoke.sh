#!/usr/bin/env bash
# Private, software-rendered Wayland smoke (Plan §3.4, §4.10 B-9).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "wayland-smoke: skipped (requires Linux)"
  exit 0
fi
for tool in weston python3; do
  if ! command -v "$tool" >/dev/null; then
    if [[ ${CI:-} == 1 || ${CI:-} == true ]]; then
      echo "wayland-smoke: missing $tool" >&2
      exit 1
    fi
    echo "wayland-smoke: skipped (missing $tool)"
    exit 0
  fi
done
tmp="$(mktemp -d /tmp/lgtk-wayland.XXXXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
library=$(lake query LeanGtk:static)
lake env lean -R scripts/wayland-fixtures -c "$tmp/main.c" scripts/wayland-fixtures/Smoke.lean
lake env leanc "$tmp/main.c" "$library" -pthread -o "$tmp/client"
python3 -I scripts/wayland-fixtures/weston.py "$tmp/client"

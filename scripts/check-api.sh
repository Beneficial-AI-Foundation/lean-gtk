#!/usr/bin/env bash
# Compare the public 0.9 names with a built checkout. Never update the freeze implicitly.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1-}" in
  ''|--print) ;;
  *) echo "usage: scripts/check-api.sh [--print]" >&2; exit 2 ;;
esac
if (( $# > 1 )); then echo "usage: scripts/check-api.sh [--print]" >&2; exit 2; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if ! lake build --no-build >"$tmp/build.log" 2>&1; then
  cat "$tmp/build.log" >&2
  echo "Build the current checkout with lake build before comparing exports." >&2
  exit 2
fi
LGTK_API_INVENTORY=1 lake env lean scripts/api-inventory.lean >"$tmp/current" || {
  cat "$tmp/current" >&2
  exit 2
}
if [[ $(head -n 1 "$tmp/current") != '## Export inventory' ]]; then
  head -n 10 "$tmp/current" >&2
  echo "Unexpected compiler output before the inventory." >&2
  exit 2
fi
if [[ ${1-} == --print ]]; then
  cat "$tmp/current"
else
  sed -n '/^## Export inventory$/,$p' docs/api-0.9.md >"$tmp/frozen"
  python3 -I scripts/api-additions.py "$tmp/frozen" >"$tmp/expected"
  diff -u "$tmp/expected" "$tmp/current"
  echo "0.9 API and reviewed additions match. $(sed -n '3p' "$tmp/current")"
fi

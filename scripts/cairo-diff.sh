#!/usr/bin/env bash
# Plan.md §7, §9. Compare all coverage bytes of 1000 deterministic random paths.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if ! command -v pkg-config >/dev/null || ! pkg-config --exists cairo; then
  echo "cairo-diff: SKIP (Cairo development files or pkg-config unavailable)"
  exit 0
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# pkg-config emits a list of compiler and linker arguments.
# shellcheck disable=SC2046
"${CC:-cc}" -std=c99 -O2 -Wall -Wextra tools/cairo-diff/compare.c \
  $(pkg-config --cflags --libs cairo) -o "$work/compare"
lake build lgtk-snap
.lake/build/bin/lgtk-snap --random-paths "${LGTK_CAIRO_SEED:-20261213}" "$work/paths.bin"
"$work/compare" < "$work/paths.bin"

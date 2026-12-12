#!/usr/bin/env bash
# Single-file check of every docs/probes/*.lean with `lake env lean`.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
shopt -s nullglob
files=(docs/probes/*.lean)
if [ "${#files[@]}" -eq 0 ]; then
  echo "check-probes: no docs/probes/*.lean files" >&2
  exit 1
fi
fail=0
for f in "${files[@]}"; do
  echo "check-probes: $f"
  if ! lake env lean "$f"; then
    echo "check-probes: FAILED: $f" >&2
    fail=1
  fi
done
if [ "$fail" -ne 0 ]; then
  echo "check-probes: FAIL" >&2
  exit 1
fi
echo "check-probes: ok (${#files[@]} files)"

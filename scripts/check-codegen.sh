#!/usr/bin/env bash
# Plan §8. Refuse stale generated C, never rebuild it in the guard.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 -I scripts/codegen.py --self-test
if ! lake build --no-build >/dev/null || ! lake build --no-build tests Tests >/dev/null; then
  echo "codegen: run 'lake build && lake build tests Tests' first" >&2
  exit 1
fi
exec python3 -I scripts/codegen.py

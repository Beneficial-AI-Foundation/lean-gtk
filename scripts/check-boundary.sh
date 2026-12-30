#!/usr/bin/env bash
# Guard: review/Boundary.lean, the examples for the safety review, still compiles, and its theorems depend on
# `propext`, `Classical.choice` and `Quot.sound` only. Needs an up-to-date `lake build`; it never builds.
#   scripts/check-boundary.sh [FILE]     FILE instead of review/Boundary.lean
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
file="${1:-review/Boundary.lean}"
if ! lake build --no-build >/dev/null 2>&1; then
  echo "check-boundary: the build is not up to date; run 'lake build' first" >&2
  exit 1
fi
if ! out="$(lake env lean "$file" 2>&1)"; then
  printf '%s\n' "$out" >&2
  echo "check-boundary: FAILED: $file does not compile" >&2
  exit 1
fi
printf '%s\n' "$out"
# Lean breaks a long list of axioms over several lines. A file without `#print axioms` says nothing, so it fails too.
python3 -I - "$out" <<'END'
import re
import sys

text = " ".join(sys.argv[1].split())
lists = re.findall(r"depends on axioms: \[([^]]*)\]", text)
bad = {a.strip() for found in lists for a in found.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
if bad:
    sys.exit(f"check-boundary: FAILED: other axioms: {', '.join(sorted(bad))}")
if not lists and "does not depend on any axioms" not in text:
    sys.exit("check-boundary: FAILED: no axioms were printed")
END
echo "check-boundary: OK"

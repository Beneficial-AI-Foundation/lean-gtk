#!/usr/bin/env bash
# Guard (Plan.md §6.1, task 0.4): specs.csv is in sync with LeanGtk/Spec, and every spec
# (`def LeanGtk.Spec.<x> : Prop`) has exactly one theorem `LeanGtk.Proofs.<x>` of that type. Each claim
# in SPEC/Challenge restates a PRIMARY spec.
# Needs an up-to-date `lake build`; it never builds. See docs/specs-howto.md.
# Works on a tree with no Spec or Proofs modules (specs.csv is then the header line alone).
set -euo pipefail
cd "$(dirname "$0")/.."

fail=0
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "check-specs: specs.csv in sync with the PRIMARY SPEC docstrings"
if ! python3 -I scripts/make_specs_csv.py --check; then fail=1; fi

have_modules=0
if [ -n "$(find LeanGtk/Spec LeanGtk/Proofs -name '*.lean' 2>/dev/null | head -n 1)" ]; then
  have_modules=1
  # The checker reads .olean files; stale ones would give a wrong answer.
  if ! lake build --no-build >"$tmp/build.log" 2>&1; then
    cat "$tmp/build.log" >&2
    echo "error: the build is not up to date; run 'lake build' first" >&2
    exit 1
  fi
fi

echo "check-specs: specs and proofs in the Lean environment (scripts/specgraph.lean)"
if ! lake env lean --run scripts/specgraph.lean >"$tmp/graph.out"; then fail=1; fi
cat "$tmp/graph.out"

if [ "$have_modules" = 1 ]; then
  echo "check-specs: PRIMARY specs agree between the source scan and the environment"
  grep '^PRIMARY ' "$tmp/graph.out" | cut -d' ' -f2 | LC_ALL=C sort >"$tmp/env.txt" || true
  if python3 -I scripts/make_specs_csv.py --list | LC_ALL=C sort >"$tmp/src.txt"; then
    if ! diff -u --label environment "$tmp/env.txt" --label source-scan "$tmp/src.txt" >&2; then
      echo "error: the PRIMARY specs found by make_specs_csv.py differ from the environment" >&2
      fail=1
    fi
  else
    fail=1
  fi
fi

if [ "$have_modules" = 1 ]; then
  # SPEC/ is in no Lake library, so nothing else reads it. VeriLib compares each claim with the
  # proved theorem of the same name.
  echo "check-specs: the claims in SPEC/Challenge restate PRIMARY specs"
  claims=0
  tr -d '\r' <"$tmp/src.txt" >"$tmp/primary.txt"  # Python on Windows writes CR LF
  for f in $(find SPEC/Challenge -name '*.lean' | LC_ALL=C sort); do
    module=$(sed -e 's|^SPEC/||' -e 's|\.lean$||' -e 's|/|.|g' <<<"$f")
    if ! grep -qxF "import $module" SPEC/Challenge.lean; then
      echo "error: SPEC/Challenge.lean does not import $module" >&2; fail=1
    fi
    if ! lake env lean "$f" >"$tmp/claims.log" 2>&1; then cat "$tmp/claims.log" >&2; fail=1; fi
    while IFS= read -r line; do
      claims=$((claims + 1))
      name=$(cut -d' ' -f2 <<<"$line")
      if [ "$line" != "theorem $name : LeanGtk.Spec.$name := sorry" ] ||
          ! grep -qxF "LeanGtk.Spec.$name" "$tmp/primary.txt"; then
        echo "error: $f: not a PRIMARY spec under its own name: $line" >&2; fail=1
      fi
    done < <(grep '^theorem ' "$f")
  done
  echo "check-specs: $claims claims"
  if [ "$claims" = 0 ]; then fail=1; fi
fi

if [ "$fail" = 0 ]; then echo "check-specs: OK"; else echo "check-specs: FAILED" >&2; fi
exit "$fail"

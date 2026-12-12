#!/usr/bin/env bash
# Self-test of the hygiene guard (task 0.2): every planted violation must be caught and the
# clean fixtures must pass. Run from anywhere; needs only python3 for the source cases.
#   scripts/test-hygiene.sh [CASE...]
# Each directory scripts/hygiene-fixtures/<case>/ is a small tree laid out like the repository
# (LeanGtk/, Tests/, apps/, scripts/) with one planted violation, or none, and a file EXPECT of
# two or more lines: the kind on line 1, then expected output lines (each must appear verbatim).
#   source  `check-hygiene.sh --root TREE --no-envscan` must FAIL and print every expected line
#   pass    `check-hygiene.sh --root TREE --no-envscan` must SUCCEED and print every expected line
# Task 0.3 adds its environment-scan kinds (fixtures compiled with `lake env lean`) as further
# branches of the `case "$kind"` below.
# The fixtures live under scripts/hygiene-fixtures/, which the real scan never reads (it takes
# only the .lean files directly in scripts/), and outside the Lake globs (LeanGtk/, Tests/).
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
fx="$here/hygiene-fixtures"

cases=("$@")
if [ ${#cases[@]} -eq 0 ]; then
  for d in "$fx"/*/; do cases+=("$(basename "$d")"); done
fi

pass=0
fail=0
report() { # name ok? detail
  if [ "$2" = 1 ]; then pass=$((pass + 1)); echo "ok    $1"
  else fail=$((fail + 1)); echo "FAIL  $1: $3"; fi
}

for c in "${cases[@]}"; do
  d="$fx/$c"
  if [ ! -f "$d/EXPECT" ]; then report "$c" 0 "no EXPECT file"; continue; fi
  kind="$(sed -n 1p "$d/EXPECT")"
  case "$kind" in
    source|pass)
      out="$("$here/check-hygiene.sh" --root "$d" --no-envscan 2>&1)"; rc=$?
      ;;
    *) report "$c" 0 "unknown kind '$kind'"; continue ;;
  esac
  missing=""
  while IFS= read -r want; do
    [ -z "$want" ] && continue
    grep -qF -- "$want" <<<"$out" || missing="$missing [$want]"
  done < <(sed -n '2,$p' "$d/EXPECT")
  if [ "$kind" = pass ]; then
    if [ $rc -eq 0 ] && [ -z "$missing" ]; then report "$c" 1 ""
    else report "$c" 0 "expected success, got exit $rc; missing:$missing; output: $(tr '\n' '|' <<<"$out")"; fi
  else
    if [ $rc -ne 0 ] && [ -z "$missing" ]; then report "$c" 1 ""
    else report "$c" 0 "expected failure, got exit $rc; missing:$missing; output: $(tr '\n' '|' <<<"$out")"; fi
  fi
done

echo "test-hygiene: $pass passed, $fail failed"
[ "$fail" -eq 0 ] && [ "$pass" -gt 0 ]

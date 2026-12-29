#!/usr/bin/env bash
# Self-test of the hygiene guard (task 0.2): every planted violation must be caught and the
# clean fixtures must pass. Run from anywhere; needs only python3 for the source cases.
#   scripts/test-hygiene.sh [CASE...]
# Each directory scripts/hygiene-fixtures/<case>/ is a small tree laid out like the repository
# (LeanGtk/, Tests/, apps/, scripts/) with one planted violation, or none, and a file EXPECT of
# two or more lines: the kind on line 1, then expected output lines (each must appear verbatim).
#   source  `check-hygiene.sh --root TREE --no-envscan` must FAIL and print every expected line
#   pass    `check-hygiene.sh --root TREE --no-envscan` must SUCCEED and print every expected line
# Environment-scan cases (task 0.3) live in scripts/envscan-fixtures/cases/<case>/EXPECT: line 1
# the kind, line 2 the arguments of `scripts/envscan.lean` (`@OUT@` = the fixture .olean dir),
# then the expected lines. The fixture modules (scripts/envscan-fixtures/EnvFx/, Fx*.lean,
# TestsFxMain.lean) are compiled once into a temporary directory (build.sh) when a case needs them.
#   envscan       `lake env lean --run scripts/envscan.lean ARGS` must exit 1 (a violation, not a
#                 usage or import error) and print every expected line
#   envscan-pass  the same must exit 0 and print every expected line
# Cases that need the built library (review/PLAN.md 9b) live in scripts/native-fixtures/<case>/, with one
# file Case.lean and its EXPECT:
#   compile       Lean must refuse Case.lean with exactly the expected errors, one on each line
#   compile-pass  Lean must accept Case.lean. It is the accepted twin of a `compile` case.
#   compile-scan  Lean must accept Case.lean, and `scripts/envscan.lean --also Case` must exit 1 and print
#                 every expected line
# The fixtures live under scripts/hygiene-fixtures/, which the real scan never reads (it takes
# only the .lean files directly in scripts/), and outside the Lake globs (LeanGtk/, Tests/).
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
fx="$here/hygiene-fixtures"
efx="$here/envscan-fixtures/cases"
nfx="$here/native-fixtures"
envout=""
scanned="$(mktemp -d)"
cleanup() { rm -rf "$scanned" ${envout:+"$envout"}; }
trap cleanup EXIT

cases=("$@")
if [ ${#cases[@]} -eq 0 ]; then
  for d in "$fx"/*/ "$efx"/*/ "$nfx"/*/; do cases+=("$(basename "$d")"); done
fi

pass=0
fail=0
report() { # name ok? detail
  if [ "$2" = 1 ]; then pass=$((pass + 1)); echo "ok    $1"
  else fail=$((fail + 1)); echo "FAIL  $1: $3"; fi
}

for c in "${cases[@]}"; do
  d="$fx/$c"
  [ -d "$d" ] || d="$efx/$c"
  [ -d "$d" ] || d="$nfx/$c"
  if [ ! -f "$d/EXPECT" ]; then report "$c" 0 "no EXPECT file"; continue; fi
  kind="$(sed -n 1p "$d/EXPECT")"
  case "$kind" in
    source|pass)
      out="$("$here/check-hygiene.sh" --root "$d" --no-envscan 2>&1)"; rc=$?
      ;;
    envscan|envscan-pass)
      if [ -z "$envout" ]; then
        envout="$(mktemp -d)"
        if ! "$here/envscan-fixtures/build.sh" "$envout/lib" >"$envout/build.out" 2>&1; then
          report "$c" 0 "cannot compile the envscan fixtures: $(tr '\n' '|' <"$envout/build.out")"
          continue
        fi
      fi
      args="$(sed -n 2p "$d/EXPECT")"
      args="${args//@OUT@/$envout/lib}"
      # shellcheck disable=SC2086
      out="$(cd "$here/.." && ENVSCAN_LIB="$envout/lib" lake env lean --run scripts/envscan.lean $args 2>&1)"; rc=$?
      ;;
    compile|compile-pass)
      out="$(cd "$here/.." && lake env lean "$d/Case.lean" 2>&1)"; rc=$?
      # Another error than the expected ones could hide that the planted line is accepted.
      errors="$(grep -cE ':[0-9]+:[0-9]+: error' <<<"$out")"
      if [ "$kind" = compile ] && [ "$errors" -ne "$(($(wc -l <"$d/EXPECT") - 1))" ]; then
        report "$c" 0 "$errors errors, not as many as expected; output: $(tr '\n' '|' <<<"$out")"
        continue
      fi
      ;;
    compile-scan)
      if ! out="$(cd "$here/.." && lake env lean -R "$d" -o "$scanned/Case.olean" "$d/Case.lean" 2>&1)"; then
        report "$c" 0 "Lean refuses the fixture, so the scan sees nothing: $(tr '\n' '|' <<<"$out")"
        continue
      fi
      out="$(cd "$here/.." && ENVSCAN_LIB="$scanned" lake env lean --run scripts/envscan.lean --also Case 2>&1)"; rc=$?
      ;;
    *) report "$c" 0 "unknown kind '$kind'"; continue ;;
  esac
  missing=""
  while IFS= read -r want; do
    [ -z "$want" ] && continue
    grep -qF -- "$want" <<<"$out" || missing="$missing [$want]"
  done < <(case "$kind" in envscan*) sed -n '3,$p' "$d/EXPECT" ;; *) sed -n '2,$p' "$d/EXPECT" ;; esac)
  if { [ "$kind" = envscan ] || [ "$kind" = compile-scan ]; } && [ $rc -ne 1 ]; then
    report "$c" 0 "expected exit 1 (violation), got exit $rc; output: $(tr '\n' '|' <<<"$out")"
  elif [ "$kind" = pass ] || [ "$kind" = envscan-pass ] || [ "$kind" = compile-pass ]; then
    if [ $rc -eq 0 ] && [ -z "$missing" ]; then report "$c" 1 ""
    else report "$c" 0 "expected success, got exit $rc; missing:$missing; output: $(tr '\n' '|' <<<"$out")"; fi
  else
    if [ $rc -ne 0 ] && [ -z "$missing" ]; then report "$c" 1 ""
    else report "$c" 0 "expected failure, got exit $rc; missing:$missing; output: $(tr '\n' '|' <<<"$out")"; fi
  fi
done

echo "test-hygiene: $pass passed, $fail failed"
[ "$fail" -eq 0 ] && [ "$pass" -gt 0 ]

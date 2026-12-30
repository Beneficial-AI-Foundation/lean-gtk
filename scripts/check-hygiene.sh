#!/usr/bin/env bash
# Hygiene guard (Plan.md sections 3.1 and 6.2; CLAUDE.md "Integrity rules"). Run from anywhere.
#   scripts/check-hygiene.sh [--root DIR] [--no-source] [--no-envscan]
# --root DIR     scan DIR instead of the repository (scripts/test-hygiene.sh uses it on fixtures)
# --no-source    skip the source scan
# --no-envscan   skip the environment scan (task 0.3)
# Steps:
#   1. source scan (task 0.2): scripts/hygiene.py scan — forbidden constructs in the verified
#      tree, `bv_decide` under LeanGtk/Proofs, `sorry`/`skipKernelTC` everywhere, and the
#      layer-import order of Plan.md section 3.1. Needs only python3.
#   2. environment and capability scans (task 0.3): scripts/envscan.lean on the built
#      environment (needs an up-to-date `lake build` and `lake build tests`; never builds).
# Exits non-zero if any step fails.
# Ported from safe-pdf scripts/check-hygiene.sh (MIT, same organisation).
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(dirname "$here")"
root="$repo"
source=1
envscan=1
while [ $# -gt 0 ]; do
  case "$1" in
    --root) root="${2:?--root needs a directory}"; shift 2 ;;
    --no-source) source=0; shift ;;
    --no-envscan) envscan=0; shift ;;
    *) echo "usage: $0 [--root DIR] [--no-source] [--no-envscan]" >&2; exit 2 ;;
  esac
done
[ -d "$root" ] || { echo "check-hygiene: no such directory: $root" >&2; exit 2; }
root="$(cd "$root" && pwd)"

status=0

# --- 1. Source scan (task 0.2) ----------------------------------------------------------------
if [ "$source" = 1 ]; then
  python3 -I "$here/hygiene.py" scan --root "$root" || status=1
fi

# --- 2. Environment and capability scans (task 0.3) -------------------------------------------
# scripts/envscan.lean reads the built .oleans and never builds; stale ones are refused first
# with `lake build --no-build` (the default target and every executable root module). Then:
#   envscan  the verified-tree modules (hygiene.py modules): axioms (incl. the S-2 gate on
#            LeanGtk.Proofs), no sorryAx/extern/implemented_by/unsafe/partial/IO; the Driver,
#            Dev and executable-root modules (and the Tests modules they import): no sorryAx;
#   --caps   every driver module and executable root apps/*.lean. Shipped roots have
#            no blanket IO permission. Only developer tools use the old root policy.
# Fixture trees (--root other than the repository) have no build: the step is skipped there;
# the environment scan's own fixtures run in scripts/test-hygiene.sh.
if [ "$envscan" = 1 ]; then
  if [ "$root" != "$(cd "$repo" && pwd)" ]; then
    echo "envscan: skipped for --root $root (no build there; see scripts/test-hygiene.sh)"
  elif ! command -v lake >/dev/null 2>&1; then
    echo "envscan: lake not found" >&2
    status=1
  else
    roots=()
    for f in "$root"/apps/*.lean; do [ -f "$f" ] && roots+=("$(basename "$f" .lean)"); done
    others=()
    caps=()
    for f in $(cd "$root" && find LeanGtk/Driver LeanGtk/Dev -name '*.lean' 2>/dev/null | LC_ALL=C sort); do
      mod="$(sed -e 's/\.lean$//' -e 's|/|.|g' <<<"$f")"
      others+=(--also "$mod")
      if [[ "$f" == LeanGtk/Driver/* ]]; then caps+=(--host "$mod"); fi
    done
    targets=()
    for r in "${roots[@]}"; do targets+=("+$r"); done
    log="$(mktemp)"
    if ! (cd "$root" && lake build --no-build "${targets[@]}" >"$log" 2>&1 \
          && lake build --no-build >>"$log" 2>&1); then
      cat "$log" >&2
      echo "envscan: the build is not up to date; run 'lake build && lake build tests' first" >&2
      status=1
    else
      # Windows reserves 4 to 5 GB for each scan (measured, 22.2b); past the limit a scan fails
      # with `failed to read file`. So as many at a time as have room there, at least one.
      jobs=3
      if command -v cygpath >/dev/null 2>&1; then
        free="$(powershell.exe -NoProfile -Command \
          '[int]((Get-CimInstance Win32_OperatingSystem).FreeVirtualMemory/1024)' | tr -d '\r')"
        jobs=$((${free:-0} / 5500))
        [ "$jobs" -ge 1 ] || jobs=1
        [ "$jobs" -le 3 ] || jobs=3
      fi
      jobs="${HYGIENE_JOBS:-$jobs}"
      # Independent processes, at most HYGIENE_JOBS (3) at a time. Every scan runs, the output
      # keeps the order below, and one failure (also a scan that left no status) fails the guard.
      scans="$(mktemp -d)"
      count=0
      scan() {
        while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n || true; done
        count=$((count + 1))
        local out="$scans/$count"
        ( code=0
          (cd "$root" && lake env lean --run scripts/envscan.lean "$@") >"$out.log" 2>&1 || code=$?
          echo "$code" >"$out.status" ) &
      }
      python3 -I "$here/hygiene.py" modules --root "$root" >"$scans/modules"
      [ -s "$scans/modules" ] || { echo "envscan: no verified modules found" >&2; status=1; }
      scan --args-from "$scans/modules" "${others[@]}"
      # One environment per executable root: every root defines `main`, so two roots cannot
      # be imported together.
      for r in "${roots[@]}"; do scan --also "$r"; done
      # Keep the combined driver check. Give each independent root its own
      # process so imported environments are released between scans.
      scan --caps "${caps[@]}"
      for r in "${roots[@]}"; do
        case "$r" in
          TestsMain|TestsSoundClient|Snap|Fuzz) mode=--exe ;;
          *) mode=--demo ;;
        esac
        scan --caps "$mode" "$r"
      done
      wait
      for ((k = 1; k <= count; k++)); do
        cat "$scans/$k.log"
        code="$(cat "$scans/$k.status" 2>/dev/null || echo none)"
        [ "$code" = 0 ] || { echo "envscan: scan $k failed (exit $code; 137 is a kill, often for lack of memory)" >&2; status=1; }
      done
      rm -rf "$scans"
    fi
    rm -f "$log"
  fi
fi

if [ "$status" = 0 ]; then echo "check-hygiene: OK"; else echo "check-hygiene: FAILED" >&2; fi
exit $status

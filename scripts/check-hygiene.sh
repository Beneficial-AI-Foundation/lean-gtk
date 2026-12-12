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
#   2. environment scan (task 0.3): runs scripts/envscan.lean on the built environment once
#      that script exists; until then it is skipped and says so (never faked).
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

# --- 2. Environment scan (task 0.3 hooks in here) ---------------------------------------------
# `python3 -I scripts/hygiene.py modules --root "$root"` lists the verified-tree modules (dotted
# names) to hand to the environment scan. Task 0.3 replaces the skip below with the real call
# (and adds its own flags, e.g. --lib for fixture .oleans, next to --no-envscan above).
if [ "$envscan" = 1 ]; then
  if [ -f "$here/envscan.lean" ]; then
    echo "envscan: scripts/envscan.lean exists but is not hooked in yet (task 0.3)" >&2
    status=1
  else
    echo "envscan: scripts/envscan.lean not present yet (task 0.3), skipped"
  fi
fi

if [ "$status" = 0 ]; then echo "check-hygiene: OK"; else echo "check-hygiene: FAILED" >&2; fi
exit $status

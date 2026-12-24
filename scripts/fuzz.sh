#!/usr/bin/env bash
# Local fuzzing, see docs/fuzzing.md.
#
#   scripts/fuzz.sh [--wall SECONDS] [TARGET [CASES [SEED [START]]]]
#       Build, then one run of one target (default: font). It is stopped after 300 s, or after
#       the given number of seconds; 0 means never.
#   scripts/fuzz.sh --campaign DIR --cpu-hours H --jobs N [--targets a,b] [more options]
#       Build, then a long run over all targets, in short chunks. The same command goes on with a
#       run that was stopped. `scripts/fuzz.sh --help` lists the options.
#   scripts/fuzz.sh --summary DIR
#       What a campaign has done so far. Works while it runs.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
helper="$root/scripts/fuzz-campaign.py"

build=yes
campaign=no
for arg in "$@"; do
  case "$arg" in
    --campaign|--campaign=*) campaign=yes ;;
    --summary|--summary=*|--help|-h) campaign=yes; build=no ;;
    --binary|--binary=*) build=no ;;
  esac
done
if [ "$campaign" = yes ]; then
  if [ "$build" = yes ]; then (cd "$root" && lake build fuzz); fi
  exec python3 -I "$helper" "$@"
fi

wall="${LGTK_FUZZ_WALL:-300}"
if [ "${1:-}" = --wall ]; then
  if [ "$#" -lt 2 ]; then echo "fuzz.sh: --wall needs a number of seconds" >&2; exit 2; fi
  wall="$2"
  shift 2
fi
case "$wall" in ''|*[!0-9]*) echo "fuzz.sh: '$wall' is no number of seconds" >&2; exit 2 ;; esac
if [ "$#" -eq 0 ]; then set -- font; fi
cd "$root"
# Build first, so that the limit covers only the run.
lake build fuzz
export LGTK_FUZZ_WALL="$wall"
exec python3 -I "$helper" --limit "$wall" -- .lake/build/bin/fuzz "$@"

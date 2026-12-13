#!/usr/bin/env bash
# Local font campaign. Build first so the deadline covers only the campaign.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [ "$#" -eq 0 ]; then set -- font; fi
lake build fuzz
exec timeout --kill-after=5s 300s .lake/build/bin/fuzz "$@"

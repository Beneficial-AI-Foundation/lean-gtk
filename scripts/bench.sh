#!/usr/bin/env bash
# Run from the repository root so relative arm paths and recorded commands agree.
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -I scripts/bench.py "$@"

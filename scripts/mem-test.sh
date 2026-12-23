#!/usr/bin/env bash
# Linux resident-memory and cold Counter checks (Plan §7–8).
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -I scripts/mem-test.py "$@"

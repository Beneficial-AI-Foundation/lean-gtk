#!/usr/bin/env bash
# Plan §8.2. Run after the timing arm has completed, never concurrently.
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -I scripts/profile_agg.py "$@"

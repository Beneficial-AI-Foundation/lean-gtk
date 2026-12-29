#!/usr/bin/env bash
# Restricted starts on a private Xvfb with the display and the authority file pinned in the grant, beside
# starts that are refused because one of them is another one (review/PLAN.md 9b, Plan.md §4.11 C-0).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "x11-native-request: skipped, restricted applications need Linux"
  exit 0
fi
lake build tests
# Several clients one after another need one continuous server.
scripts/with-xvfb.sh --noreset sh -c \
  'LGTK_TEST_DISPLAY="$DISPLAY" LGTK_TEST_AUTH="$XAUTHORITY" exec lake exe tests --native-request'

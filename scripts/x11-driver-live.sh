#!/usr/bin/env bash
# The live parts of Tests/Driver/Posix.lean and Tests/Driver/Display.lean, on a private Xvfb. An ordinary run of
# the tests leaves them out, because it never opens a display.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "x11-driver-live: skipped, these tests need Linux"
  exit 0
fi
lake build tests
# Several clients one after another need one continuous server.
scripts/with-xvfb.sh --noreset sh -c \
  'LGTK_TEST_DISPLAY="$DISPLAY" LGTK_TEST_AUTH="$XAUTHORITY" exec lake exe tests --driver-live'

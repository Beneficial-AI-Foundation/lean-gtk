#!/usr/bin/env bash
# The sandbox of docs/restricted-linux.md: a normal run of the sealed Hello, and one refused start for each
# step that can be made to fail. Private Xvfb and temporary files only. The attacks are row 9c.test.
#   scripts/test-sealed-hello.sh      (LGTK_SEALED_SET=FOLDER: test the set that is installed there)
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s) $(uname -m)" != "Linux aarch64" ]]; then
  code=0
  scripts/restricted-hello.sh 2>/dev/null || code=$?
  [[ $code == 82 ]] || { echo "sealed-hello: expected a refusal on this system, got $code" >&2; exit 1; }
  echo "sealed-hello: refused on this system as it should be. SKIPPED: everything else needs aarch64 Linux"
  exit 0
fi
for tool in python3 xdotool import Xvfb; do
  command -v "$tool" >/dev/null || { echo "sealed-hello needs $tool" >&2; exit 127; }
done
lake build demo-hello sealed-hello
[[ -n "${LGTK_SEALED_SET:-}" ]] || scripts/restricted-hello.sh --build
export LGTK_SEALED_LAUNCH="${LGTK_SEALED_SET:-$PWD/.lake/build/sandbox}/launch"
# A display that cannot exist: the launcher gets that far only on a kernel that has the sandbox.
code=0
"$LGTK_SEALED_LAUNCH" 9999999999 /none >/dev/null 2>&1 </dev/null || code=$?
if [[ $code == 65 || $code == 66 ]]; then
  echo "sealed-hello: refused on this kernel as it should be ($code). SKIPPED: everything else needs Landlock ABI 6"
  exit 0
fi
[[ $code == 69 ]] || { echo "sealed-hello: expected the refusal 69, got $code" >&2; exit 1; }
scripts/with-xvfb.sh --noreset sh -c '
  python3 -I scripts/test-restricted-hello.py "$LGTK_SEALED_LAUNCH" "${DISPLAY#:}" "$XAUTHORITY" 2>&1 | cat
  exec python3 -I scripts/test-sealed-hello.py'

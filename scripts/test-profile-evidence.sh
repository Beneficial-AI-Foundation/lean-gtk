#!/usr/bin/env bash
# Planted substitutions for scripts/profile-evidence.py (row 9c.pin): every one must be refused for its own
# reason, and the unchanged set must be accepted. No display, no network, temporary files only.
#   scripts/test-profile-evidence.sh     (LGTK_EVIDENCE_ROOT=1: also with a set that really belongs to root, in a
#                                         mount namespace of its own. This needs sudo without a password)
# The results of the sandbox tests are those of scripts/profile-evidence-fixtures/, from a real run. The tests
# themselves are other steps of the gate.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s) $(uname -m)" != "Linux aarch64" ]]; then
  said="$(python3 -I scripts/profile-evidence.py verify . /dev/null)" && code=0 || code=$?
  [[ $code == 1 && "$said" == "refused: system: "* ]] \
    || { echo "test-profile-evidence: a system without a sandbox was not refused" >&2; exit 1; }
  echo "test-profile-evidence: refused on this system as it should be. SKIPPED: everything else needs aarch64 Linux"
  exit 0
fi
lake build sealed-hello
python3 -I scripts/profile-evidence.py policy --check
work="$(mktemp -d /tmp/lgtk-evidence.XXXXXXXX)"
trap 'rm -rf "$work"' EXIT
python3 -I scripts/test-profile-evidence.py "$work"
if [[ -n "${LGTK_EVIDENCE_ROOT:-}" ]]; then
  mkdir "$work/root"
  sudo -n unshare --mount --propagation private sh -c '
    mount -t tmpfs -o mode=755 lgtk-evidence /opt && exec python3 -I "$@"' sh \
    "$PWD/scripts/test-profile-evidence.py" "$work/root" "$(id -u)" "$(id -g)"
else
  echo "  SKIPPED: a set that really belongs to root (LGTK_EVIDENCE_ROOT=1). Above the owner is a mock"
fi

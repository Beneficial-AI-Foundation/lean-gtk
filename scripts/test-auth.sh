#!/usr/bin/env bash
# review/PLAN.md §5, row 5c.live.service: the Wayland driver asks the REAL polkit, with its helper, PAM and a disposable user whose
# password is made for the run. docs/authentication.md says what is real and what is a stand-in (GNOME Shell and logind).
#   scripts/test-auth.sh --image          make the image once: network, about 90 MB from Debian, 230 MB of disk
#   scripts/test-auth.sh [--trace]        the test: no network, no privileges beyond Docker, under a minute after the build of the client
#   scripts/test-auth.sh --remove         remove the image
# Not in the gate, like scripts/sanitize.sh. Without Docker or the image it says SKIPPED and exits with 77. That is not a pass.
# scripts/test-authentication.sh is the test for the gate, with a mock.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
fixtures=$PWD/scripts/authentication-fixtures
skip() { echo "test-auth: SKIPPED, nothing was tested: $1"; exit 77; }
[[ "$(uname -s)" == Linux ]] || skip "requires Linux"
command -v docker >/dev/null || skip "no docker"
docker info >/dev/null 2>&1 || skip "the Docker daemon does not answer"
# The name follows the recipe, so an image of another recipe is never used.
image=lgtk-auth:$(cat "$fixtures/Dockerfile" "$fixtures/packages.txt" | sha256sum | cut -c1-12)
case "${1-}" in
  --image)
    tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
    cp "$fixtures/Dockerfile" "$fixtures/packages.txt" "$tmp"
    # The proxy is for this build only and does not stay in the image.
    docker build --network host --build-arg http_proxy --build-arg https_proxy --build-arg no_proxy -t "$image" "$tmp" || {
      echo "test-auth: the image could not be made. If apt does not find a version, Debian has a newer one: review packages.txt." >&2
      exit 1; }
    exit ;;
  --remove) docker image rm "$image"; exit ;;
  ''|--trace) ;;
  *) echo "usage: scripts/test-auth.sh [--image | --remove | --trace]" >&2; exit 2 ;;
esac
docker image inspect "$image" >/dev/null 2>&1 || skip "no image $image, make it with scripts/test-auth.sh --image"
[[ "$(docker info -f '{{.CgroupDriver}} {{.CgroupVersion}}')" == "cgroupfs 2" ]] ||
  skip "the stand-in for a login session needs Docker with the cgroup driver cgroupfs, version 2"

tmp=$(mktemp -d /tmp/lgtk-auth-real.XXXXXXXXXX)
name=lgtk-auth-$$
trap 'docker rm -f "$name-init" "$name" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
library=$(lake query LeanGtk:static)
lake env lean -R "$fixtures" -c "$tmp/main.c" "$fixtures/Client.lean"
lake env leanc "$tmp/main.c" "$library" -pthread -o "$tmp/client"
# The example of the page, unchanged.
awk '/^```xml$/ { on = 1; next } /^```$/ { on = 0 } on' docs/authentication.md > "$tmp/example.policy"
grep -q '<allow_active>auth_self</allow_active>' "$tmp/example.policy"
chmod 755 "$tmp" "$tmp/client"; chmod 644 "$tmp/example.policy"

common=(--rm --network none --cap-drop ALL --cap-add CHOWN --cap-add DAC_OVERRIDE --cap-add FOWNER --cap-add SETUID --cap-add SETGID
  --cap-add KILL --cap-add AUDIT_WRITE --pids-limit 200
  -v "$tmp/client:/client:ro" -v "$tmp/example.policy:/example.policy:ro"
  -v "$fixtures:/test/authentication-fixtures:ro" -v "$PWD/scripts/portal-peer.py:/test/portal-peer.py:ro"
  -v "$PWD/scripts/wayland-fixtures/peer.py:/test/wayland-fixtures/peer.py:ro")
run=("$image" python3 -I /test/authentication-fixtures/real.py)
timeout -k 5 60 docker run --name "$name" "${common[@]}" "${run[@]}" --outside "$@"
# systemd finds the session of a process by the name of its control group, unless process 1 is in the same one.
docker run -d --rm --name "$name-init" --network none "$image" sleep 200 >/dev/null
timeout -k 5 150 docker run --name "$name" "${common[@]}" --pid "container:$name-init" --cgroupns host \
  --cgroup-parent /lgtk-auth.slice/user-1000.slice/session-lgtk.scope "${run[@]}" "$@"
echo "test-auth: OK, polkit $(sed -n 's/^polkitd=//p' "$fixtures/packages.txt")"

#!/usr/bin/env bash
# Native WindowServer check (Plan.md §3.4). Use test-macos-driver.sh for the portable ABI.
# Opens small windows for a few seconds. The clipboard is not touched: the test build of the shim
# has a pasteboard of its own. A bundle that claims the made-up file type .lgtkopens is registered with
# Launch Services while files are opened with it, and unregistered at the end.
#   scripts/macos-smoke.sh
#   LGTK_SANITIZE=address,undefined,float-cast-overflow scripts/macos-smoke.sh   # C clients only
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
source scripts/macos-sanitize.sh
out="${LGTK_COVERAGE:-$tmp}"
# Not a suppression of a fault: with strict_string_checks the sanitizer reports every strndup(p, n)
# whose n bytes hold no NUL, which is legal, and CoreGraphics does it when a file panel draws an
# icon. The shim calls no function that the option checks. Reads past n are still found.
[[ -z "${ASAN_OPTIONS:-}" ]] || export ASAN_OPTIONS="$ASAN_OPTIONS:strict_string_checks=0"
scripts/macos-build.sh --test "$out/services"
# The surface primitives alone, as another client of the shim.
scripts/macos-build.sh "$tmp/appkit.o"
xcrun --sdk macosx clang -std=c11 -D_DARWIN_C_SOURCE -Wall -Wextra -Ic/macos \
    ${instrument[@]+"${instrument[@]}"} \
    -Dmain=lgtk_appkit_client_main -c scripts/macos-fixtures/Surfaces.c -o "$tmp/surfaces.o"
xcrun --sdk macosx clang "$tmp/surfaces.o" "$tmp/appkit.o" -o "$out/surfaces" \
    ${instrument[@]+"${instrument[@]}"} \
    -framework AppKit -framework QuartzCore -framework CoreGraphics \
    -framework Foundation -framework CoreFoundation -framework IOSurface -lobjc
# The same program in an app bundle, where macOS sets up the application differently.
bundle="$tmp/Smoke.app/Contents"
mkdir -p "$bundle/MacOS"
cp "$out/surfaces" "$bundle/MacOS/bundled"
cat > "$bundle/Info.plist" <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>CFBundleExecutable</key><string>bundled</string>
  <key>CFBundleIdentifier</key><string>org.leangtk.smoke</string>
  <key>CFBundleName</key><string>Smoke</string>
  <key>CFBundlePackageType</key><string>APPL</string>
</dict></plist>
PLIST
programs=("$out/services" "$out/surfaces" "$bundle/MacOS/bundled")
if [[ -n "${LGTK_SANITIZE:-}" ]]; then
    echo "macos-smoke: SKIPPED the Lean clients: leanc has no sanitizer runtime"
else
    scripts/macos-lean.sh --driver scripts/macos-fixtures/Smoke.lean "$tmp/smoke"
    # An application effect that another thread answers after 200 ms (docs/requests-plan.md §5.6).
    scripts/macos-lean.sh --driver scripts/macos-fixtures/Late.lean "$tmp/late"
    programs+=("$tmp/smoke" "$tmp/late")
fi
# Bound startup and teardown too, including a stalled AppKit main thread. Two programs wait up to 30 and 12 s
# for changes of full screen that a machine may refuse.
python3 -I - "${programs[@]}" <<'PY'
import os
import subprocess
import sys

for executable in sys.argv[1:]:
    print(f"== {executable.rsplit('/', 1)[-1]}", flush=True)
    # Only a program built with LGTK_COVERAGE writes this file.
    env = {**os.environ, "LLVM_PROFILE_FILE": executable + ".profraw"}
    subprocess.run([executable], check=True, timeout=60, env=env)
PY
[[ -z "${LGTK_SANITIZE:-}" ]] || exit 0
# Files opened with an app, as by a double click: with the app closed, with it running, three at once, and a
# name with a line break. The type and the identifiers belong to this test alone.
echo "== opened files"
opens="$tmp/LgtkOpens.app"
mkdir -p "$opens/Contents/MacOS"
scripts/macos-lean.sh --driver scripts/macos-fixtures/Opens.lean "$opens/Contents/MacOS/opens"
cat > "$opens/Contents/Info.plist" <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>CFBundleExecutable</key><string>opens</string>
  <key>CFBundleIdentifier</key><string>org.leangtk.smoke.opens</string>
  <key>CFBundleName</key><string>LgtkOpens</string>
  <key>CFBundlePackageType</key><string>APPL</string>
  <key>CFBundleDocumentTypes</key><array><dict>
    <key>CFBundleTypeName</key><string>lean-gtk test file</string>
    <key>CFBundleTypeRole</key><string>Viewer</string>
    <key>LSHandlerRank</key><string>Alternate</string>
    <key>LSItemContentTypes</key><array><string>org.leangtk.smoke.opens.file</string></array>
  </dict></array>
  <key>UTExportedTypeDeclarations</key><array><dict>
    <key>UTTypeIdentifier</key><string>org.leangtk.smoke.opens.file</string>
    <key>UTTypeDescription</key><string>lean-gtk test file</string>
    <key>UTTypeConformsTo</key><array><string>public.data</string></array>
    <key>UTTypeTagSpecification</key><dict>
      <key>public.filename-extension</key><array><string>lgtkopens</string></array>
    </dict>
  </dict></array>
</dict></plist>
PLIST
python3 -I - "$opens" "$tmp" <<'PY'
import os
import signal
import subprocess
import sys
import time

bundle, tmp = sys.argv[1], os.path.realpath(sys.argv[2])
log = os.path.join(tmp, "opened.log")
register = ("/System/Library/Frameworks/CoreServices.framework/Frameworks/LaunchServices.framework"
            "/Support/lsregister")
names = ["first", "z", "a b", "m\u00f8", "line\nbreak", "last", "unasked"]
files = {name: os.path.join(tmp, name + ".lgtkopens") for name in names}
for path in files.values():
    open(path, "w").close()


def lines():
    try:
        with open(log, encoding="utf-8") as f:
            return f.read().splitlines()
    except FileNotFoundError:
        return []


def fail(what):
    sys.exit(f"macos-smoke: opened files: {what}\nthe program wrote: {lines()}")


def launch(*which, args=()):
    command = ["open", "-a", bundle, *(files[name] for name in which), *args]
    try:
        run = subprocess.run(command, capture_output=True, text=True, timeout=15)
    except subprocess.TimeoutExpired:
        fail(f"no answer from open(1) for {which}")
    if run.returncode:
        fail(f"Launch Services refused {which}: open(1) ended with {run.returncode}: {run.stderr.strip()}")


def wait(what, count, seconds):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        found = lines()
        if len(found) >= count or any(line.startswith(("end ", "error ")) for line in found):
            return
        time.sleep(0.1)
    fail(f"{what}: nothing more came within {seconds} s")


def gone(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return True
    return False


want = ["file " + files[name] for name in ["first", "z", "a b", "m\u00f8", "last"]]
try:
    # The first argument is for the program. AppKit must not take either of them for a file to open.
    launch("first", args=["--args", log, files["unasked"]])
    wait("the app was closed", 2, 20)
    launch("z", "a b", "m\u00f8")
    wait("the app was running", 5, 10)
    launch("line\nbreak")
    launch("last")
    wait("the app was running, after a name with a line break", 7, 10)
    found = lines()
    got = [line if not line.startswith("file ") else "file " + os.path.realpath(line[5:]) for line in found[1:]]
    if got[:-1] != want or not got[-1].startswith("end 1 "):
        fail(f"expected {want} and one refusal")
finally:
    first = lines()[:1]
    if first and first[0].startswith("pid "):
        pid = int(first[0][4:])
        for _ in range(50):
            if gone(pid):
                break
            time.sleep(0.1)
        else:
            # Only this very program: the number could belong to another one by now.
            now = subprocess.run(["ps", "-p", str(pid), "-o", "comm="], capture_output=True, text=True).stdout
            if "LgtkOpens.app" in now:
                os.kill(pid, signal.SIGKILL)
                print("macos-smoke: opened files: the program did not end by itself", file=sys.stderr)
    subprocess.run([register, "-u", bundle], timeout=20, check=False)
print("macos-smoke: files opened with the app, closed and running, OK")
PY

#!/usr/bin/env bash
# Plan.md §5, task 21.4c. Does what docs/tutorial.md tells a reader to do: makes a separate Lake
# project in a new temporary folder that requires this checkout by path, builds the program of
# every step there, runs the test of step 7 without a display, and removes the folder.
# On a Mac it also builds the AppKit program of step 1. It opens no window.
#
# The library is built in this checkout's own .lake, so nothing else may build here meanwhile.
# Nothing is downloaded: the only requirement is a path.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
page="$root/docs/tutorial.md"
src="$root/Tests/Tutorial"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/lgtk-tutorial.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT
project="$tmp/notebook"
mkdir "$project"

fail() { echo "check-tutorial: FAILED: $*" >&2; exit 1; }

# The block of the page after <!-- project: NAME -->.
block() {
  awk -v mark="<!-- project: $1 -->" '
    inside && /^```/ { closed = 1; exit }
    inside { print }
    found && /^```/ { inside = 1 }
    $0 == mark { found = 1 }
    END { if (!closed) exit 1 }' "$page" || fail "no block '$1' in docs/tutorial.md"
}

# The marked part NAME of a source file.
region() {
  awk -v mark="-- doc: $2" '
    inside && $0 == "-- doc: end" { closed = 1; exit }
    inside { print }
    $0 == mark { inside = 1 }
    END { if (!closed) exit 1 }' "$src/$1" || fail "no part '$2' in Tests/Tutorial/$1"
}

# A module of this repository as the reader writes it in Main.lean: without namespace.
plain() {
  sed -e '/^import /d' -e '/^namespace /d' -e '/^end Tests\./d' -e '/^open /d' "$src/$1"
}

build() {
  echo "check-tutorial: $1"
  if ! (cd "$project" && lake build "$2") > "$tmp/log" 2>&1; then
    tail -40 "$tmp/log" >&2
    fail "$1"
  fi
  if grep -q "declaration uses .*sorry" "$tmp/log"; then fail "$1 uses sorry"; fi
}

cp "$root/lean-toolchain" "$project/"
block lakefile.toml > "$tmp/lakefile"
grep -q '^path = "../lean-gtk"$' "$tmp/lakefile" || fail "the lakefile does not name ../lean-gtk"
where="$root"
# Lake for Windows does not know /c/…
if command -v cygpath >/dev/null 2>&1; then where="$(cygpath -m "$root")"; fi
awk -v path="$where" '$0 == "path = \"../lean-gtk\"" { print "path = \"" path "\""; next } { print }' \
  "$tmp/lakefile" > "$project/lakefile.toml"

region Hello.lean hello > "$project/Main.lean"
build "step 1, a window" notebook

step() {
  { printf 'import LeanGtk\nopen LeanGtk\n\n'
    if [ "$2" = Timer.lean ]; then region Task.lean factors; fi
    plain "$2"
    block step-main; } > "$project/Main.lean"
  build "$1" notebook
}
step "step 2, state and input" Input.lean
step "step 3, messages and a list" List.lean
step "step 4, work in the background" Task.lean
step "step 5, a timer" Timer.lean

sed -e 's/Tests\.Tutorial\.//g' "$src/Notebook.lean" > "$project/Notebook.lean"
block Main.lean > "$project/Main.lean"
build "step 6, the finished program" notebook

case "$(uname -s)" in
  MINGW* | MSYS*)
    echo "check-tutorial: a program without a console, on Windows"
    line="$(block windows)"
    [ "${line/..\/lean-gtk\//}" != "$line" ] || fail "the command for Windows does not name ../lean-gtk"
    (cd "$project" && eval "${line/..\/lean-gtk\//\"$where\"/}") > "$tmp/log" 2>&1 || fail "$(cat "$tmp/log")"
    [ -s "$project/Notebook.exe" ] || fail "no Notebook.exe" ;;
esac

{ block check-head
  for part in immediate script test-main example; do region Check.lean "$part"; done
  block check-tail; } > "$project/Check.lean"
build "steps 7 and 8, the test and the proof" check
out="$(cd "$project" && env -u DISPLAY -u WAYLAND_DISPLAY lake exe check 2>&1)" || fail "lake exe check: $out"
[ "$(printf '%s\n' "$out" | tail -1)" = ok ] || fail "lake exe check printed: $out"
[ -s "$project/notebook.png" ] || fail "the test wrote no picture"

if [ "$(uname -s)" = Darwin ]; then
  echo "check-tutorial: step 1 on macOS"
  region HelloMac.lean mac > "$project/Mac.lean"
  (cd "$root" && scripts/macos-lean.sh --driver "$project/Mac.lean" "$project/hello") > "$tmp/log" 2>&1 \
    || { tail -40 "$tmp/log" >&2; fail "step 1 on macOS"; }
fi
echo "check-tutorial: ok"

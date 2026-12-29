#!/usr/bin/env bash
# Issue #39, task 23.1. A package that requires lean-gtk with the option `libraryOnly` can have its
# own modules `Tests.*`. This makes such a package from scripts/consumer-fixtures in a temporary
# folder, with the lines that docs/tutorial.md tells a reader to write, and checks that
#   1. it builds, draws a picture without a display, and uses its own Tests.Fuzz.Common;
#   2. with the option no target of lean-gtk has or imports Tests.*, and only such targets are left out;
#   3. without the option its build fails because lean-gtk claims Tests.A;
#   4. the lines for a git requirement pass the option on too;
#   5. the build of this checkout is as current as before.
#
# Run it after `lake build` and `lake build tests`; nothing else may build here meanwhile. The
# package uses the modules in this checkout's .lake/build and compiles only its own. The
# configuration that Lake makes with the option goes to the package's .lake, not to this one.
# Nothing is downloaded: the git requirement is a small repository made here.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
page="$root/docs/tutorial.md"
fixture="$root/scripts/consumer-fixtures"
url="https://github.com/Beneficial-AI-Foundation/lean-gtk"
# Set in a git hook, where they would send the commit below to this repository.
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
tmp="$(mktemp -d "${TMPDIR:-/tmp}/lgtk-consumer.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT

fail() { echo "check-consumer: FAILED: $*" >&2; exit 1; }
fail_log() { tail -40 "$tmp/log" >&2; fail "$*"; }

# Lake for Windows does not know /c/…
native() { if command -v cygpath >/dev/null 2>&1; then cygpath -m "$1"; else printf '%s\n' "$1"; fi; }

# The block of the page after <!-- project: NAME -->.
block() {
  awk -v mark="<!-- project: $1 -->" '
    inside && /^```/ { closed = 1; exit }
    inside { print }
    found && /^```/ { inside = 1 }
    $0 == mark { found = 1 }
    END { if (!closed) exit 1 }' "$page" || fail "no block '$1' in docs/tutorial.md"
}

# project NAME LAKEFILE: a copy of the package. Standard input is the requirement.
project() {
  mkdir -p "$tmp/$1/Tests/Fuzz"
  cp "$root/lean-toolchain" "$tmp/$1/"
  cp "$fixture/Tests/A.lean" "$fixture/Tests/Main.lean" "$tmp/$1/Tests/"
  cp "$fixture/Tests/Fuzz/Common.lean" "$tmp/$1/Tests/Fuzz/"
  # The fixture is lakefile.lean.txt, because VeriLib refuses a second lakefile.lean in a repository.
  local from="$fixture/$2"
  [ -f "$from" ] || from="$from.txt"
  { cat "$from"; echo; cat; } > "$tmp/$1/$2"
}

targets() {
  (cd "$tmp/$1" && lake script run targets) > "$tmp/$1.out" 2> "$tmp/log" || fail_log "listing the targets, $1"
  # Lean on Windows may write CR LF.
  tr -d '\r' < "$tmp/$1.out" | sed -n 's/^target //p' > "$tmp/$1.targets"
  grep -q '^LeanGtk clean$' "$tmp/$1.targets" || fail "$1: the library LeanGtk is not there"
}

# The requirements: the page has the git forms; the path forms differ in the source only.
block require.toml > "$tmp/git.toml"
block require.lean > "$tmp/git.lean"
for f in git.toml git.lean; do
  grep -Fq "\"$url\"" "$tmp/$f" || fail "the block for $f does not name $url"
  grep -q libraryOnly "$tmp/$f" || fail "the block for $f does not set libraryOnly"
done
where="$(native "$root")"
awk -v path="$where" '/^git = / { print "path = \"" path "\""; next } /^rev = / { next } { print }' \
  "$tmp/git.toml" > "$tmp/path.toml"
awk -v path="$where" '/^  from git / { print "  from \"" path "\""; next } { print }' \
  "$tmp/git.lean" > "$tmp/path.lean"
grep -q '^path = ' "$tmp/path.toml" || fail "no line 'git = ' in the TOML block"
grep -q '^  from "' "$tmp/path.lean" || fail "no line '  from git ' in the Lean block"

# Tests.Fuzz.Common must exist here and Tests.A must not, or the package shows nothing.
[ -f "$root/Tests/Fuzz/Common.lean" ] || fail "lean-gtk has no Tests.Fuzz.Common any more: rename the fixture's"
[ ! -e "$root/Tests/A.lean" ] || fail "lean-gtk has a Tests.A now: rename the fixture's"
current() { (cd "$root" && lake build --no-build && lake build --no-build tests) > "$tmp/log" 2>&1; }
current || fail_log "run 'lake build' and 'lake build tests' first"

echo "check-consumer: a package with its own Tests modules"
project with lakefile.toml < "$tmp/path.toml"
(cd "$tmp/with" && lake build tests) > "$tmp/log" 2>&1 || fail_log "the package does not build"
out="$(cd "$tmp/with" && env -u DISPLAY -u WAYLAND_DISPLAY lake exe tests 2>&1)" || fail "lake exe tests: $out"
printf '%s\n' "$out" | tr -d '\r' | grep -Fxq 'Tests.Fuzz.Common: consumer' || fail "lake exe tests printed: $out"
[ -s "$tmp/with/consumer.png" ] || fail "the program drew no picture"

echo "check-consumer: the targets that the option leaves out"
project listed lakefile.lean < "$tmp/path.lean"
targets listed
if grep ' tests' "$tmp/listed.targets" >&2; then
  fail "with libraryOnly these targets still need Tests.*: put them in the 'meta if' block of lakefile.lean"
fi
grep -v '^  with ' "$tmp/path.lean" | project all lakefile.lean
targets all
grep -q '^Tests tests$' "$tmp/all.targets" || fail "without the option the library Tests is not there"
grep ' clean$' "$tmp/all.targets" | sort > "$tmp/expected"
sort "$tmp/listed.targets" > "$tmp/found"
diff "$tmp/expected" "$tmp/found" >&2 || fail "libraryOnly leaves out a target that does not need Tests.*"

echo "check-consumer: without the option the build fails"
grep -v '^options = ' "$tmp/path.toml" | project without lakefile.toml
if (cd "$tmp/without" && lake build tests) > "$tmp/log" 2>&1; then
  fail "the package builds without libraryOnly, so this check shows nothing"
fi
tr -d '\r' < "$tmp/log" | tr '\\' '/' > "$tmp/slashes"
grep -q 'no such file or directory' "$tmp/slashes" && grep -Fq "file: $where/Tests/A.lean" "$tmp/slashes" \
  || fail_log "the build without libraryOnly fails for another reason"

echo "check-consumer: a git requirement"
mkdir "$tmp/repo"
cp "$root/lakefile.lean" "$root/lean-toolchain" "$tmp/repo/"
(cd "$tmp/repo" && git init -q && git symbolic-ref HEAD refs/heads/main && git add . &&
  git -c user.name=check -c user.email=check@localhost -c commit.gpgsign=false commit -q --no-verify -m lakefile) \
  > "$tmp/log" 2>&1 || fail_log "making a git repository"
repo="$(native "$tmp/repo")"
for f in toml lean; do
  awk -v from="$url" -v to="$repo" '
    { i = index($0, from); if (i) $0 = substr($0, 1, i - 1) to substr($0, i + length(from)); print }' \
    "$tmp/git.$f" | project "git-$f" "lakefile.$f"
done
# That repository has no modules, so this lists the targets and builds a module without imports.
targets git-lean
cut -d ' ' -f 1 "$tmp/listed.targets" > "$tmp/expected"
cut -d ' ' -f 1 "$tmp/git-lean.targets" | diff "$tmp/expected" - >&2 || fail "git and path give different targets"
(cd "$tmp/git-toml" && lake build +Tests.Fuzz.Common) > "$tmp/log" 2>&1 || fail_log "the git requirement in lakefile.toml"

current || fail_log "this check changed the build of the checkout"
echo "check-consumer: ok"

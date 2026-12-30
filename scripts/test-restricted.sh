#!/usr/bin/env bash
# Attacks on the sandbox of docs/restricted-linux.md, with a control for each (row 9c.test). Private Xvfb,
# temporary files and sockets, /dev/zero in the place of a camera.
#   scripts/test-restricted.sh     (LGTK_RESTRICTED_PARTS="early ends": only these parts;
#                                   LGTK_SEALED_SET=FOLDER: test the set that is installed there)
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s) $(uname -m)" != "Linux aarch64" ]]; then
  echo "test-restricted: SKIPPED, there is no tested sandbox for $(uname -s) $(uname -m)"
  exit 0
fi
for tool in python3 xdotool xprop xwininfo Xvfb; do
  command -v "$tool" >/dev/null || { echo "test-restricted needs $tool" >&2; exit 127; }
done
lake build restricted-hello sealed-hello +Tests.Backend.Restricted.Early:c.o.export
[[ -n "${LGTK_SEALED_SET:-}" ]] || scripts/restricted-hello.sh --build
export LGTK_SEALED_LAUNCH="${LGTK_SEALED_SET:-$PWD/.lake/build/sandbox}/launch"
code=0
"$LGTK_SEALED_LAUNCH" 9999999999 /none >/dev/null 2>&1 </dev/null || code=$?
if [[ $code == 65 || $code == 66 ]]; then
  echo "test-restricted: SKIPPED, the launcher refuses this kernel ($code): it needs Landlock ABI 6 and seccomp"
  exit 0
fi

work="$(mktemp -d /tmp/lgtk-restricted.XXXXXXXX)"
trap 'rm -rf "$work"' EXIT
prefix="$(lean --print-prefix)"
fixtures=Tests/Backend/Restricted
cc=("${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror)
"${cc[@]}" -static -no-pie "$fixtures/Witness.c" -o "$work/witness"
"${cc[@]}" -isystem "$prefix/include" -c "$fixtures/Early.c" -o "$work/early.o"

# link OUT SEAL MAIN [ARGS]: as Lake links sealed-hello, with another seal or another main module.
link() {
  local out="$1" seal="$2" main="$3"; shift 3
  sed -e "s|\"[^\"]*/lgtk_seal\.o\"|\"$seal\"|" -e "s|\"[^\"]*/SealedHello\.c\.o\.export\"|\"$main\"|" \
    .lake/build/bin/sealed-hello.rsp > "$out.rsp"
  "$prefix/bin/clang" -o "$out" "@$out.rsp" "$@"
}
# launcher FOLDER PROGRAM SOURCES: with the pins of the program.
launcher() {
  mkdir -p "$1"
  python3 -I scripts/sandbox-pins.py "$2" "$1/lgtk_pins.h"
  "${cc[@]}" -Wno-unused -static "-I$1" "-I$3" "$3/lgtk_launch.c" -o "$1/launch"
}
seal="$PWD/.lake/build/c/lgtk_seal.o"
early="$PWD/.lake/build/ir/Tests/Backend/Restricted/Early.c.o.export"
hello="$PWD/.lake/build/ir/SealedHello.c.o.export"
link "$work/early" "$seal" "$early" "$work/early.o"
launcher "$work/early-pins" "$work/early" c
mv "$work/early-pins/launch" "$work/launch-early"
# The same program with a libm of its own, which this user can replace.
mkdir "$work/own"
cp -L /lib/aarch64-linux-gnu/libm.so.6 "$work/own/"
link "$work/own/early" "$seal" "$early" "$work/early.o" "-Wl,-rpath,$work/own"
launcher "$work/own-pins" "$work/own/early" c
grep -q "$work/own/libm.so.6" "$work/own-pins/lgtk_pins.h" || { echo "test-restricted: the library is not its own" >&2; exit 1; }
mv "$work/own-pins/launch" "$work/launch-own"

# mutant NAME FILES PROGRAM SED…: changed sources. The change has to change something in each file.
mutant() {
  local name="$1" files="$2" file program="$3"; shift 3
  local dir="$work/mutant-$name"
  mkdir -p "$dir/c"
  cp c/lgtk_launch.c c/lgtk_seal.c c/lgtk_seal.h "$dir/c/"
  for file in $files; do
    sed -i -E "$@" "$dir/c/$file"
    ! cmp -s "c/$file" "$dir/c/$file" || { echo "test-restricted: the mutation $name changes nothing in $file" >&2; exit 1; }
  done
  if [[ "$program" == seal ]]; then
    "${cc[@]}" -Wno-unused -isystem "$prefix/include" -c "$dir/c/lgtk_seal.c" -o "$dir/seal.o"
    program="$dir/sealed-hello"
    link "$program" "$dir/seal.o" "$hello"
  fi
  launcher "$dir" "$program" "$dir/c"
}
if [[ -z "${LGTK_RESTRICTED_PARTS:-}" || " $LGTK_RESTRICTED_PARTS " == *" mutations "* ]]; then
  ours="$PWD/.lake/build/bin/sealed-hello"
  ignore='s/return refuse\(('
  # Both, because either one closes what the other left.
  mutant no-close-range lgtk_launch.c "$ours" -e 's/syscall\(SYS_close_range[^)]*\)/0/' \
    -e 's/if \(fd != LGTK_DISPLAY_FD\) return.*/if (fd != 3) { dup2(fd, 3); close(fd); fd = 3; }/'
  mutant any-output lgtk_launch.c "$ours" -e 's/\(fcntl\(fd, F_GETFL\) & O_ACCMODE\) == O_WRONLY/1/'
  mutant rings lgtk_seal.h "$work/early" -e 's/ANSWER\(io_uring_setup, .*/PASS(io_uring_setup),/'
  mutant any-open lgtk_seal.h "$work/early" -e 's/RULE\(openat, 4\).*/PASS(openat),/'
  mutant any-memory lgtk_seal.h "$work/early" -e '/lgtk_stage1/,/^};/{s/RULE\(mmap, 7\).*/PASS(mmap), PASS(mprotect),/;s/RULE\(mprotect.*//;s/^        ALLOW, REFUSE\(EPERM\),$//}'
  mutant no-landlock lgtk_launch.c "$work/early" -e 's/syscall\(SYS_landlock_restrict_self[^)]*\)/0/'
  open_filter='s/^    REFUSE\(EPERM\)$/    ALLOW/'
  mutant first-filter-permits lgtk_seal.h "$work/early" -e "$open_filter"
  # The first filter refuses the same calls, so these two rules of Landlock are seen only behind an open one.
  mutant no-scopes "lgtk_seal.h lgtk_launch.c" "$work/early" -e "$open_filter" -e 's/\{ 0xffff, 3, 3 \}/{ 0xffff, 3, 0 }/'
  mutant no-tcp-rules "lgtk_seal.h lgtk_launch.c" "$work/early" -e "$open_filter" -e 's/\{ 0xffff, 3, 3 \}/{ 0xffff, 0, 3 }/'
  mutant late-thread lgtk_seal.h seal -e 's/^    ANSWER\(faccessat, .*//'
  mutant ignored-prctl lgtk_launch.c "$ours" -e "${ignore}NO_PRIVILEGE_LOCK)/(void)(\1/"
  mutant ignored-create lgtk_launch.c "$ours" -e "${ignore}NO_RULESET)/(void)(\1/"
  mutant ignored-rule lgtk_launch.c "$ours" -e "${ignore}NO_RULE)/(void)(\1/"
  mutant ignored-restrict lgtk_launch.c "$ours" -e "${ignore}NOT_RESTRICTED)/(void)(\1/"
  mutant ignored-filter lgtk_launch.c "$ours" -e "${ignore}NO_FILTER)/(void)(\1/"
  mutant ignored-close lgtk_launch.c "$ours" -e 's/(LGTK_DISPLAY_FD \+ 1, .*) return refuse\(/\1 (void)(/'
  # In both files, because the first filter permits no other flag.
  mutant no-tsync lgtk_seal.h seal -e 's/^#define LGTK_DISPLAY_FD .*/&\n#undef SECCOMP_FILTER_FLAG_TSYNC\n#define SECCOMP_FILTER_FLAG_TSYNC 0/'
  mutant second-filter-permits lgtk_seal.h seal -e '/lgtk_stage2/,/^};/s/^    END$/    ALLOW/'
  mutant no-second-filter lgtk_seal.c seal -e 's/long left = .*/long left = 0;/'
  mutant ignored-second-filter lgtk_seal.c seal -e 's/if \(!left\)/if (left <= 0)/'
  mutant ignored-thread lgtk_seal.c seal -e 's/if \(!left\)/if (left >= 0)/'
fi

# Three groups at the same time, each with a display of its own. A group that fails shows its log like the others.
if [[ -n "${LGTK_RESTRICTED_PARTS:-}" ]]; then
  groups=("$LGTK_RESTRICTED_PARTS")
else
  groups=("after" "early supplied remaining implied alone inherited streams refused failed late ends replaced mutations" "interrupted")
fi
pids=() bad=0
for i in "${!groups[@]}"; do
  read -ra parts <<<"${groups[i]}"
  scripts/with-xvfb.sh --noreset python3 -I scripts/test-restricted.py "$work" "${parts[@]}" > "$work/log$i" 2>&1 &
  pids+=($!)
done
for i in "${!pids[@]}"; do
  wait "${pids[i]}" || bad=1
  cat "$work/log$i"
done
[[ $bad == 0 ]] || { echo "test-restricted: FAILED" >&2; exit 1; }
echo "test-restricted: all attacks refused, with their controls. A kernel feature without a control is named above"

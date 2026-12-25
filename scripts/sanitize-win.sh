#!/usr/bin/env bash
# Windows only (Git Bash, a desktop, and CLANG64 of MSYS2): the shims of c/win with the address and
# undefined-behaviour sanitizers (Plan.md §3.4, §4.13; docs/windows.md, "Sanitizers").
# `scripts/sanitize.sh` is the same for the other systems and has the table of functions and tests.
#
# * The address sanitizer cannot run beside UI Automation and the file dialogs of Windows: a program
#   without any code of ours ends too. The tests of those two have the undefined-behaviour sanitizer
#   only, and WinUiaAlone.c tests the accessibility shim with a stand-in for Windows and both.
# * It does not find leaks on Windows. Lean objects are counted by LeanRuntime.c, and the blocks of the
#   accessibility shim by WinUiaAlone.c.
# * -fsanitize=function is off: every COM call goes through a table of another type.
# Needs no build by lake. Windows and a dialog appear for some seconds, as in test-win.sh.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
case "$(uname -s)" in
  MINGW* | MSYS*) ;;
  *) echo "sanitize-win: SKIPPED, needs Windows"; exit 0 ;;
esac
clang="$(cygpath -u "${LGTK_CLANG64:-C:/msys64/clang64}")/bin"
if [ ! -x "$clang/clang.exe" ]; then
  echo "sanitize-win: SKIPPED, no clang in CLANG64 of MSYS2 (docs/windows.md)"
  [ "${1:-}" != --require ] || exit 1
  exit 0
fi
mkdir -p .lake
dir="$(mktemp -d .lake/sanitize.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
include="$(lean --print-prefix | tr -d '\r')/include"
export PATH="$clang:$PATH"
# Without the first option the sanitizer ends in the C library of Windows before `main`.
export ASAN_OPTIONS=windows_hook_rtl_allocators=true:detect_stack_use_after_return=1
export UBSAN_OPTIONS=print_stacktrace=1
flags=(-std=c11 -g -O1 -fno-omit-frame-pointer -Wall -Wextra -Werror -fprofile-instr-generate
  -fcoverage-mapping -fprofile-update=atomic -fno-sanitize-recover=all -Ic/win -isystem "$include")
undefined=(-fsanitize=undefined,float-cast-overflow -fno-sanitize=function)
both=(-fsanitize=address "${undefined[@]}")
libraries=(-lgdi32 -luser32 -lshell32 -lole32 -loleaut32 -ladvapi32 -limm32)

programs=()
# build NAME ARGUMENT...
build() {
  local name="$1"
  shift
  clang "${flags[@]}" "$@" "${libraries[@]}" -o "$dir/$name.exe" 2> "$dir/$name.build" ||
    { cat "$dir/$name.build" >&2; echo "sanitize-win: $name does not compile" >&2; return 1; }
}
# run NAME [ARGUMENT...]: its last line, or everything if it fails. Windows has code that the
# sanitizer cannot patch, and it says so in every run.
run() {
  local name="$1" status=0
  LLVM_PROFILE_FILE="$dir/$name-$#.profraw" timeout 90 "$dir/$name.exe" "${@:2}" > "$dir/$name.log" 2>&1 || status=$?
  if ((status)); then
    grep -av 'interception_win' "$dir/$name.log" | head -60 >&2 || true
    echo "sanitize-win: $* ended with $status" >&2
    return 1
  fi
  # The planted program prints nothing.
  { grep -a ': ok\|: glue ok\|^windows transport' "$dir/$name.log" || true; } | tail -1 | sed 's/^/  /'
}

cat > "$dir/planted.c" <<'C'
#include <lean/lean.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    volatile int n = argc + 6;
    lean_object *b = lean_alloc_sarray(1, 8, 8);
    switch (argc > 1 ? argv[1][0] : 0) {
    case 'w': lean_sarray_cptr(b)[n] = 1; break;            /* one byte past a ByteArray */
    case 'u': lean_dec(b); return (int)lean_sarray_size(b);  /* use after the last reference */
    case 'l': return 0;                                      /* a lost Lean object */
    case 's': n = 1 << (n + 24); break;                      /* undefined shift */
    }
    lean_dec(b);
    return 0;
}
C
runtime=Tests/Backend/LeanRuntime.c
window=(c/win/lgtk_win.c c/win/lgtk_uia.c)
# At most four compilers at once, one for each core of the smallest machine.
batch() {
  local job failed=0
  for job in "${jobs[@]}"; do wait "$job" || failed=1; done
  jobs=()
  ((!failed))
}
jobs=()
b() { build "$@" & jobs+=($!); programs+=("$1"); ((${#jobs[@]} < 4)) || batch; }
b planted "${both[@]}" "$dir/planted.c" "$runtime"
b win "${both[@]}" Tests/Backend/Win.c "${window[@]}"
b clipboard "${both[@]}" Tests/Backend/WinClipboard.c "${window[@]}"
b station -municode Tests/Backend/WinStation.c
b dead-keys "${both[@]}" Tests/Backend/WinDeadKeys.c c/win/lgtk_uia.c
b ime "${both[@]}" Tests/Backend/WinIme.c c/win/lgtk_uia.c
b appearance "${both[@]}" Tests/Backend/WinAppearance.c c/win/lgtk_uia.c
b uia-alone "${both[@]}" Tests/Backend/WinUiaAlone.c
b sound "${both[@]}" Tests/Backend/WinSound.c
b posix "${both[@]}" Tests/Backend/WinPosix.c c/win/lgtk_posix.c "$runtime"
b refusals "${both[@]}" Tests/Backend/WinLean.c c/win/lgtk_win_lean.c "$runtime"
b glue "${both[@]}" -DLGTK_WIN_NATIVE Tests/Backend/WinLean.c c/win/lgtk_win_lean.c "${window[@]}" "$runtime"
b sound-refusals "${both[@]}" Tests/Backend/WinSoundLean.c c/win/lgtk_wasapi_lean.c "$runtime"
b sound-glue "${both[@]}" -DLGTK_WIN_NATIVE Tests/Backend/WinSoundLean.c c/win/lgtk_wasapi_lean.c "$runtime"
b uia "${undefined[@]}" Tests/Backend/WinUia.c "${window[@]}"
b dialog "${undefined[@]}" Tests/Backend/WinDialog.c "${window[@]}"
batch

echo "== planted faults are caught"
run planted
for fault in "write:heap-buffer-overflow" "use:heap-use-after-free" "lost object:1 objects left" "shift:shift exponent"; do
  if LLVM_PROFILE_FILE="$dir/planted" timeout 30 "$dir/planted.exe" "$fault" > "$dir/planted.log" 2>&1 ||
      ! grep -q "${fault#*:}" "$dir/planted.log"; then
    cat "$dir/planted.log" >&2
    echo "sanitize-win: a planted fault was not caught: $fault" >&2
    exit 1
  fi
  echo "  caught: $fault"
done

echo "== both sanitizers"
run win
run station "$(cygpath -w "$PWD/$dir/clipboard.exe")"
run dead-keys
run ime
run ime real
run appearance
run uia-alone
run sound
run posix
run refusals
run glue
run sound-refusals
run sound-glue
echo "== undefined behaviour only"
run uia
run dialog

echo "== lines that ran"
llvm-profdata merge "$dir"/*.profraw -o "$dir/all.profdata"
objects=()
for name in "${programs[@]:1}"; do objects+=(-object "$dir/$name.exe"); done
llvm-cov export -format=lcov -instr-profile="$dir/all.profdata" "${objects[@]:1}" > "$dir/lines"
python3 -I - "$dir/lines" <<'PY'
import os, re, sys
lines, path = {}, ""
for record in open(sys.argv[1], encoding="utf-8"):
    kind, _, rest = record.strip().partition(":")
    if kind == "SF":
        found = re.search(r"c/win/\w+\.[ch]$", rest.replace("\\", "/"))
        path = found[0] if found else ""
    elif kind == "DA" and path:
        line, count = map(int, rest.split(",")[:2])
        of = lines.setdefault(path, {})
        of[line] = of.get(line, 0) + count
wanted = {f"c/win/{f}" for f in os.listdir("c/win") if f.endswith(".c")}
for path in sorted(lines):
    of, out = lines[path], []
    for n in sorted(n for n, c in of.items() if not c):
        if out and out[-1][1] == n - 1: out[-1][1] = n
        else: out.append([n, n])
    ran = sum(c > 0 for c in of.values())
    print(f"  {path}: {ran} of {len(of)} lines ran" + (", not " if out else "") +
          " ".join(str(a) if a == b else f"{a}-{b}" for a, b in out))
missing = wanted - lines.keys()
sys.exit(f"sanitize-win: nothing ran of {sorted(missing)}" if missing else 0)
PY
echo "sanitize-win: ok"

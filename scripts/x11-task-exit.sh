#!/usr/bin/env bash
# A program that ends while a `Cmd.task` still runs, with the real X11 driver on a private display
# (Plan.md §4.11 C-2). Linux only. The task would take practically forever. The `main` is the one that
# docs/tutorial.md tells the reader to write, so this fails if that `main` waits for the task.
# Never uses the caller's $DISPLAY.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "x11-task-exit: needs Linux, skipping"
  exit 0
fi

lake build LeanGtk:static
dir="$(mktemp -d /tmp/lgtk-task.XXXXXXXX)"
trap 'rm -rf "$dir"' EXIT
cat > "$dir/Live.lean" <<'LEAN'
import LeanGtk
open LeanGtk

def count : Nat → Nat → Nat
  | 0, sum => sum
  | n + 1, sum => count n (sum + n % 3)

def program : Program Unit Bool Empty Unit where
  init := ((),[.task ⟨fun _ => count (10^30) 0 == 0⟩,.after 500000000 true])
  update _ _ := ((),[.quit])
  scene _ := Window "Task" (Text "Working")

LEAN
awk '
  inside && /^```/ { closed = 1; exit }
  inside { print }
  found && /^```/ { inside = 1 }
  $0 == "<!-- project: step-main -->" { found = 1 }
  END { if (!closed) exit 1 }' docs/tutorial.md >> "$dir/Live.lean" \
  || { echo "x11-task-exit: no block 'step-main' in docs/tutorial.md" >&2; exit 1; }
lake env lean -R "$dir" -c "$dir/live.c" "$dir/Live.lean"
lake env leanc "$dir/live.c" -o "$dir/live" .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
code=0
scripts/with-xvfb.sh timeout -k 2 15 "$dir/live" || code=$?
case $code in
  0) echo "x11-task-exit: ok" ;;
  124 | 137) echo "x11-task-exit: FAILED: the process still ran after 15 s" >&2; exit 1 ;;
  *) echo "x11-task-exit: FAILED: the program ended with $code" >&2; exit 1 ;;
esac

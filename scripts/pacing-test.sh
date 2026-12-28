#!/usr/bin/env bash
# Frame pacing on a private Xvfb (Plan.md §8.4 "present", R-NES-1, task 19.3a). Linux only.
# Usage: scripts/pacing-test.sh [--live | --demo | --pairs N] [--seconds N] [--cadence-ns N] [LABEL=COMMAND ...]
# --live: the Present requests, events and frame clock against the server, then the X11 loop with
#   vsync on and off. A few seconds.
# --demo: the time between presented frames of each COMMAND, one after the other. The default is
#   Lantern Bay (demo-nes), 50 s at its own cadence of 60.0988 Hz. A COMMAND must show one window
#   and draw every frame somewhere in it.
# --pairs N: Lantern Bay with the timer and with vsync, N rounds in turn.
# Without either flag both run, in about a minute. Method and results: docs/perf/pacing.md.
#
# What this can show: when the client's frames reach the server, and that the protocol works.
# What it cannot show: anything about a screen. Xvfb has no refresh. Its Present extension counts
# a fake one with a timer of whole milliseconds, so its notifications jitter by themselves.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "pacing-test: needs Linux, skipping"
  exit 0
fi
for tool in python3 xvfb-run xauth; do
  if ! command -v "$tool" >/dev/null; then
    echo "pacing-test: missing $tool (install python3, xvfb and xauth)" >&2
    exit 127
  fi
done

live=1 demo=1 pairs=0
case "${1:-}" in
  --live) demo=0; shift ;;
  --demo) live=0; shift ;;
  --pairs) live=0 pairs="${2:?--pairs needs a number}"; shift 2 ;;
esac

if [[ $live == 1 || $pairs != 0 ]]; then
  lake build LeanGtk:static +Tests.Backend.X11PresentLive:o +Tests.Backend.VsyncDemo:o
  dir="$(mktemp -d /tmp/lgtk-present.XXXXXXXX)"
  trap 'rm -f "$dir/live" "$dir/vsync"; rmdir "$dir"' EXIT
  link() {
    lake env leanc ".lake/build/ir/Tests/Backend/$1.c.o.export" -o "$dir/$2" \
      .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
  }
  link VsyncDemo vsync
fi
if [[ $live == 1 ]]; then
  link X11PresentLive live
  echo "live, Present:"
  scripts/with-xvfb.sh timeout 60 "$dir/live"
  echo "live, the X11 loop:"
  # The timer client closes before the vsync client opens. A reset between
  # them can drop the second connection before it can test frame pacing.
  scripts/with-xvfb.sh --noreset timeout 60 "$dir/vsync" check
fi
if [[ $pairs != 0 ]]; then
  for ((i = 1; i <= pairs; i++)); do
    set -- "$@" "timer $i=$dir/vsync timer" "vsync $i=$dir/vsync vsync"
  done
fi
[[ $demo == 1 ]] || exit 0
if [[ $* != *=* ]]; then
  lake build demo-nes
  set -- "$@" "Lantern Bay=.lake/build/bin/demo-nes --mute"
fi

scripts/with-xvfb.sh python3 -I - "$@" <<'PY'
import argparse
import ctypes as c
import os
import select
import shlex
import signal
import statistics
import subprocess
import time

if not (os.environ.get("DISPLAY") and
        os.environ.get("LGTK_XVFB") == os.environ["DISPLAY"] + ":" + os.environ.get("XAUTHORITY", "")):
    raise SystemExit("pacing-test: expected scripts/with-xvfb.sh")


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)
try:
    x = c.CDLL("libX11.so.6")
    xd = c.CDLL("libXdamage.so.1")
except OSError as err:
    raise SystemExit(f"pacing-test: {err} (install libx11-6 and libxdamage1)")
word, ptr = c.c_ulong, c.c_void_p
x.XOpenDisplay.restype = ptr
x.XDefaultRootWindow.restype = word
x.XDefaultRootWindow.argtypes = x.XPending.argtypes = x.XConnectionNumber.argtypes = [ptr]
x.XNextEvent.argtypes = [ptr, ptr]
x.XSync.argtypes = [ptr, c.c_int]
x.XQueryTree.argtypes = [ptr, word, c.POINTER(word), c.POINTER(word),
                         c.POINTER(c.POINTER(word)), c.POINTER(c.c_uint)]
x.XFetchName.argtypes = [ptr, word, c.POINTER(c.c_char_p)]
xd.XDamageQueryExtension.argtypes = [ptr, c.POINTER(c.c_int), c.POINTER(c.c_int)]
xd.XDamageCreate.argtypes = [ptr, word, c.c_int]
xd.XDamageCreate.restype = word
# A client may exit while its window is being looked up. Report nothing for that.
handler = c.CFUNCTYPE(c.c_int, ptr, ptr)(lambda d, e: 0)
x.XSetErrorHandler(handler)
d = x.XOpenDisplay(None)
if not d:
    raise SystemExit("pacing-test: cannot open the private display")
base, errors = c.c_int(), c.c_int()
if not xd.XDamageQueryExtension(d, c.byref(base), c.byref(errors)):
    raise SystemExit("pacing-test: the server has no DAMAGE extension")
MS = 1_000_000
# Several rectangles of one frame arrive together. No demo draws two frames this close.
SAME_FRAME = MS // 2


def window():
    """The first named child of the root."""
    r, p, kids, n = word(), word(), c.POINTER(word)(), c.c_uint()
    if not x.XQueryTree(d, x.XDefaultRootWindow(d), c.byref(r), c.byref(p), c.byref(kids), c.byref(n)):
        return None
    for i in range(n.value):
        name = c.c_char_p()
        if x.XFetchName(d, kids[i], c.byref(name)) and name.value:
            return kids[i]
    return None


def observe(command, seconds):
    """Host times (ns) at which drawing in the window was reported, one for each frame."""
    proc = subprocess.Popen(shlex.split(command), stdout=subprocess.DEVNULL)
    try:
        limit = time.monotonic() + 20
        while (win := window()) is None:
            if proc.poll() is not None or time.monotonic() > limit:
                raise SystemExit(f"pacing-test: no window from {command}")
            time.sleep(0.01)
        xd.XDamageCreate(d, win, 0)  # raw rectangles: one report for every drawing request
        x.XSync(d, 0)
        fd, event, times = x.XConnectionNumber(d), (c.c_long * 24)(), []
        # Startup is not pacing. Begin a second after the window appears.
        begin = time.monotonic_ns() + 1000 * MS
        end = begin + seconds * 1000 * MS
        while (now := time.monotonic_ns()) < end:
            if not x.XPending(d):
                select.select([fd], [], [], min(0.5, (end - now) / 1e9))
                now = time.monotonic_ns()
                if proc.poll() is not None:
                    raise SystemExit(f"pacing-test: {command} ended with {proc.returncode}")
            drawn = False
            while x.XPending(d):
                x.XNextEvent(d, event)
                drawn |= c.cast(event, c.POINTER(c.c_int))[0] == base.value
            if drawn and now >= begin and (not times or now - times[-1] > SAME_FRAME):
                times.append(now)
        return times
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
        # Reports about the closed window must not reach the next client.
        x.XSync(d, 1)


def rank(xs, p):
    return sorted(xs)[max(0, -(-p * len(xs) // 100) - 1)]


def main():
    args = argparse.ArgumentParser(prog="pacing-test")
    args.add_argument("--seconds", type=int, default=50)
    args.add_argument("--cadence-ns", type=int, default=16_639_267)
    args.add_argument("arm", nargs="+")
    args = args.parse_args()
    cadence = args.cadence_ns
    rows = []
    for label, command in (a.split("=", 1) for a in args.arm):
        load = os.getloadavg()[0]
        times = observe(command, args.seconds)
        if len(times) < 10:
            raise SystemExit(f"pacing-test: {label}: only {len(times)} frames")
        gaps = [b - a for a, b in zip(times, times[1:])]
        span = times[-1] - times[0]
        missed = sum((2 * g + cadence) // (2 * cadence) - 1 for g in gaps if 2 * g >= 3 * cadence)
        rows.append((label, f"{load:.1f}", len(times), f"{len(gaps) * 1e9 / span:.2f}",
                     f"{statistics.median(gaps) / MS:.2f}",
                     f"{rank([abs(g - cadence) for g in gaps], 95) / MS:.2f}",
                     f"{max(gaps) / MS:.1f}", missed, sum(2 * g < cadence for g in gaps),
                     f"{span / cadence - len(gaps):+.0f}"))
    print(f"cadence {cadence / MS:.3f} ms ({1e9 / cadence:.4f} Hz), {args.seconds} s each")
    print("| Client | Load | Frames | Frames/s | Median ms | p95 off cadence ms | Longest ms | "
          "Missed | Doubled | Behind cadence |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for row in rows:
        print("| " + " | ".join(map(str, row)) + " |")
    print("missed: whole cadence periods skipped in a gap of 1.5 periods or more; "
          "doubled: gaps under half a period; behind: periods in the span minus the gaps")


main()
PY

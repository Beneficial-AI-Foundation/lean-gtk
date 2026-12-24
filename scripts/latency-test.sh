#!/usr/bin/env bash
# Input latency on a private Xvfb: from injection to changed pixels (Plan.md §8.4 "input", task 19.4).
# Usage: scripts/latency-test.sh [--pair] [--rounds N] [--seed N] [LABEL=COMMAND ...]
# Each COMMAND must show the Counter window. Several are interleaved. With two, the second is
# compared with the first round by round. Processor time comes from /proc.
# --log FILE: add the rounds to FILE and evaluate all rounds in it, to split a long series.
# --pair: this checkout with late latching off and on (task 19.4b).
# The default is the demo-counter of this checkout. Method: docs/perf/latency.md.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in python3 xvfb-run xauth; do
  if ! command -v "$tool" >/dev/null; then
    echo "latency-test: missing $tool (install python3, xvfb and xauth)" >&2
    exit 127
  fi
done
if [[ "${1:-}" == --pair ]]; then
  shift
  lake build LeanGtk:static +Tests.Backend.LatchDemo:o +Tests.Apps.Counter:o +Tests.Kit.Golden:o \
    +Tests.Kit.Suite:o
  dir="$(mktemp -d /tmp/lgtk-latch.XXXXXXXX)"
  trap 'rm -f "$dir/latch"; rmdir "$dir"' EXIT
  ir=.lake/build/ir/Tests
  lake env leanc "$ir/Backend/LatchDemo.c.o.export" "$ir/Apps/Counter.c.o.export" \
    "$ir/Kit/Golden.c.o.export" "$ir/Kit/Suite.c.o.export" -o "$dir/latch" \
    .lake/build/lib/liblean_x2dgtk_LeanGtk.a -pthread
  set -- "$@" "off=$dir/latch off" "on=$dir/latch on"
fi
if [[ $* != *=* ]]; then
  lake build demo-counter
  set -- "$@" counter=.lake/build/bin/demo-counter
fi

# Start a fresh authenticated display even when another test owns DISPLAY.
scripts/with-xvfb.sh python3 -I - "$@" <<'PY'
import argparse
import contextlib
import math
import ctypes as c
import json
import os
import random
import shlex
import signal
import statistics
import subprocess
import time

if not (os.environ.get("DISPLAY") and
        os.environ.get("LGTK_XVFB") == os.environ["DISPLAY"] + ":" + os.environ.get("XAUTHORITY", "")):
    raise SystemExit("latency-test: expected scripts/with-xvfb.sh")


def stop(signum, frame):
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGHUP, stop)

try:
    x = c.CDLL("libX11.so.6")
    xt = c.CDLL("libXtst.so.6")
except OSError as err:
    raise SystemExit(f"latency-test: {err} (install libx11-6 and libxtst6)")
word, ptr = c.c_ulong, c.c_void_p
x.XOpenDisplay.restype = x.XGetImage.restype = ptr
x.XDefaultRootWindow.restype = word
x.XGetImage.argtypes = [ptr, word, c.c_int, c.c_int, c.c_uint, c.c_uint, word, c.c_int]
x.XDestroyImage.argtypes = x.XFlush.argtypes = x.XDefaultRootWindow.argtypes = [ptr]
x.XSync.argtypes = [ptr, c.c_int]
x.XKeysymToKeycode.argtypes = [ptr, word]
x.XKeysymToKeycode.restype = c.c_ubyte
x.XQueryTree.argtypes = [ptr, word, c.POINTER(word), c.POINTER(word),
                         c.POINTER(c.POINTER(word)), c.POINTER(c.c_uint)]
x.XFetchName.argtypes = [ptr, word, c.POINTER(c.c_char_p)]
x.XSetInputFocus.argtypes = [ptr, word, c.c_int, word]
x.XTranslateCoordinates.argtypes = [ptr, word, word, c.c_int, c.c_int, c.POINTER(c.c_int),
                                    c.POINTER(c.c_int), c.POINTER(word)]
xt.XTestFakeMotionEvent.argtypes = [ptr, c.c_int, c.c_int, c.c_int, word]
xt.XTestFakeButtonEvent.argtypes = [ptr, c.c_uint, c.c_int, word]
xt.XTestFakeKeyEvent.argtypes = [ptr, c.c_uint, c.c_int, word]


class Image(c.Structure):
    _fields_ = [("w", c.c_int), ("h", c.c_int), ("xoffset", c.c_int), ("format", c.c_int),
                ("data", ptr), ("order", c.c_int), ("unit", c.c_int), ("bits", c.c_int),
                ("pad", c.c_int), ("depth", c.c_int), ("stride", c.c_int)]


# A client may exit while its window is being looked up. Report nothing for that.
handler = c.CFUNCTYPE(c.c_int, ptr, ptr)(lambda d, e: 0)
x.XSetErrorHandler(handler)
d = x.XOpenDisplay(None)
if not d:
    raise SystemExit("latency-test: cannot open the private display")
root = x.XDefaultRootWindow(d)

# Window coordinates in the 320x198 Counter.
PLUS, MINUS, AWAY = (213, 122), (107, 122), (300, 12)
AT_PLUS, AT_MINUS, AT_COUNT = (196, 108, 34, 28), (90, 108, 34, 28), (130, 104, 56, 36)
FLOOD = 200


def search(title):
    r, p, kids, n = word(), word(), c.POINTER(word)(), c.c_uint()
    if not x.XQueryTree(d, root, c.byref(r), c.byref(p), c.byref(kids), c.byref(n)):
        return None
    for i in range(n.value):
        name = c.c_char_p()
        if x.XFetchName(d, kids[i], c.byref(name)) and name.value == title:
            return kids[i]
    return None


class Client:
    def __init__(self, binary):
        # Start outside, so that the first hover is a real change of the picture.
        xt.XTestFakeMotionEvent(d, -1, 900, 600, 0)
        x.XSync(d, 0)
        self.binary, self.proc = binary, subprocess.Popen(shlex.split(binary))
        self.win = self.wait(lambda: search(b"Counter"), "window")
        ox, oy, child = c.c_int(), c.c_int(), word()
        x.XTranslateCoordinates(d, self.win, root, 0, 0, c.byref(ox), c.byref(oy), c.byref(child))
        self.at = (ox.value, oy.value)

    def wait(self, probe, what, seconds=10):
        limit = time.monotonic() + seconds
        while True:
            if self.proc.poll() is not None:
                raise SystemExit(f"latency-test: client exited with status {self.proc.returncode}")
            if value := probe():
                return value
            if time.monotonic() > limit:
                raise SystemExit(f"latency-test: {self.binary}: timed out waiting for {what}")
            time.sleep(0.0002)

    def pixels(self, box):
        im = x.XGetImage(d, self.win, *box, 0xffffffff, 2)
        if not im:
            return b""
        try:
            head = c.cast(im, c.POINTER(Image)).contents
            return c.string_at(head.data, head.stride * head.h)
        finally:
            x.XDestroyImage(im)

    def settle(self, box, quiet=0.08):
        """Wait until no pixel changes for the given time in seconds."""
        last, since = self.pixels(box), time.monotonic()
        limit = since + 10
        while time.monotonic() - since < quiet:
            now = self.pixels(box)
            if now != last:
                last, since = now, time.monotonic()
            if time.monotonic() > limit:
                raise SystemExit("latency-test: the window never settled")
            time.sleep(0.002)
        return last

    def move(self, p):
        xt.XTestFakeMotionEvent(d, -1, self.at[0] + p[0], self.at[1] + p[1], 0)

    def changed(self, box, base, start, what):
        self.wait(lambda: self.pixels(box) != base, what)
        return (time.monotonic_ns() - start) / 1e6

    def cpu(self):
        """Processor time of all threads in ms. The kernel counts it in ns."""
        total, base = 0, f"/proc/{self.proc.pid}/task"
        for task in os.listdir(base):
            with contextlib.suppress(FileNotFoundError), open(f"{base}/{task}/schedstat") as f:
                total += int(f.read().split()[0])
        return total / 1e6

    def wakeups(self):
        total, base = 0, f"/proc/{self.proc.pid}/task"
        for task in os.listdir(base):
            with contextlib.suppress(FileNotFoundError), open(f"{base}/{task}/status") as f:
                total += sum(int(l.split()[1]) for l in f if "ctxt_switches" in l)
        return total

    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def pause():
    # Do not lock onto the client's 16.7 ms frame clock.
    time.sleep(random.uniform(0.005, 0.03))


def prepare(app):
    """Count to one, so that both buttons are enabled, and focus the last one."""
    app.wait(lambda: len(set(app.pixels(AT_PLUS))) > 8, "the first frame")
    app.settle((0, 0, 320, 198), 0.3)
    x.XSetInputFocus(d, app.win, 1, 0)
    base = app.pixels(AT_COUNT)
    app.move(PLUS)
    for down in (1, 0):
        xt.XTestFakeButtonEvent(d, 1, down, 0)
    x.XFlush(d)
    app.wait(lambda: app.pixels(AT_COUNT) != base, "the first click")
    lit = app.settle(AT_PLUS, 0.6)
    app.move(AWAY)
    x.XFlush(d)
    app.wait(lambda: app.pixels(AT_PLUS) != lit, "the pointer to leave the first button")
    app.neutral = app.settle(AT_PLUS, 0.6)


def leave(app):
    """Park the pointer. Compare with the known unlit button instead of waiting
    for silence: a stalled client could otherwise be measured from a lit one."""
    app.move(AWAY)
    x.XFlush(d)
    app.wait(lambda: app.pixels(AT_PLUS) == app.neutral, "the unlit button")


def hover(app):
    leave(app)
    base = app.neutral
    pause()
    start = time.monotonic_ns()
    app.move(PLUS)
    x.XFlush(d)
    return app.changed(AT_PLUS, base, start, "the lit button")


def key(app):
    base = app.settle(AT_COUNT)
    code = x.XKeysymToKeycode(d, 0x20)
    pause()
    start = time.monotonic_ns()
    xt.XTestFakeKeyEvent(d, code, 1, 0)
    xt.XTestFakeKeyEvent(d, code, 0, 0)
    x.XFlush(d)
    return app.changed(AT_COUNT, base, start, "the new count")


def flood(app, final, interval):
    """Cross the edge of one button again and again, then act on something else.
    Every sample changes the hover state. Time only the last action."""
    leave(app)
    box = AT_PLUS if final == "hover" else AT_COUNT
    base = app.neutral if final == "hover" else app.settle(box)
    pause()
    due = time.monotonic_ns()
    for i in range(FLOOD):
        app.move(MINUS if i % 2 == 0 else (MINUS[0], 80 + i % 7))
        if interval:
            x.XFlush(d)
            due += interval
            while time.monotonic_ns() < due:
                pass
    x.XFlush(d)
    start = time.monotonic_ns()
    if final == "hover":
        app.move(PLUS)
    else:
        code = x.XKeysymToKeycode(d, 0x20)
        for down in (1, 0):
            xt.XTestFakeKeyEvent(d, code, down, 0)
    x.XFlush(d)
    return app.changed(box, base, start, "the end of the flood")


def flood_cpu(app):
    """All work for a burst and the key press behind it."""
    app.settle(AT_COUNT)
    before = app.cpu()
    flood(app, "key", 0)
    leave(app)
    app.settle((0, 0, 320, 198), 0.4)
    return app.cpu() - before


def sweep_cpu(app):
    """A fast hand: 2 s at 1 kHz, four sweeps a second over both buttons."""
    leave(app)
    app.settle((0, 0, 320, 198), 0.4)
    before, due = app.cpu(), time.monotonic_ns()
    for i in range(2000):
        t = i % 500
        app.move((80 + (t if t < 250 else 500 - t) * 160 // 250, 122))
        x.XFlush(d)
        due += 1_000_000
        while time.monotonic_ns() < due:
            pass
    leave(app)
    time.sleep(0.5)
    return app.cpu() - before


def idle(app, probe):
    """Three seconds without input. Reading pixels would not wake the client, but do not."""
    leave(app)
    app.settle((0, 0, 320, 198), 0.6)
    before = probe()
    time.sleep(3)
    return probe() - before


CASES = {
    "hover, idle": (20, hover),
    "key, idle": (20, key),
    "hover after 200 moves at 1 kHz": (3, lambda a: flood(a, "hover", 1_000_000)),
    "key after 200 moves at 1 kHz": (3, lambda a: flood(a, "key", 1_000_000)),
    "hover after a burst of 200 moves": (3, lambda a: flood(a, "hover", 0)),
    "key after a burst of 200 moves": (3, lambda a: flood(a, "key", 0)),
    "CPU of a burst of 200 moves and a key": (3, flood_cpu),
    "CPU of 2 s of sweeps at 1 kHz": (1, sweep_cpu),
    "CPU of 3 s idle": (1, lambda a: idle(a, a.cpu)),
    "context switches in 3 s idle": (1, lambda a: idle(a, a.wakeups)),
}


def p95(xs):
    return sorted(xs)[max(0, -(-95 * len(xs) // 100) - 1)]


def interval(xs):
    """The median of paired differences with an interval from order statistics of at least 95 %."""
    xs, n, k = sorted(xs), len(xs), 0
    while 2 * sum(math.comb(n, i) for i in range(k + 1)) / 2 ** n <= 0.05:
        k += 1
    return statistics.median(xs), (xs[k - 1], xs[n - k]) if k else None


def main():
    args = argparse.ArgumentParser(prog="latency-test")
    args.add_argument("--rounds", type=int, default=3)
    args.add_argument("--seed", type=int, default=194)
    args.add_argument("--log")
    args.add_argument("arm", nargs="+")
    args = args.parse_args()
    random.seed(args.seed)
    arms = [a.split("=", 1) for a in args.arm]
    history = []
    if args.log and os.path.exists(args.log):
        with open(args.log) as f:
            history = [json.loads(line) for line in f]
    began = time.monotonic()
    for i in range(len(history), len(history) + args.rounds):
        entry = {"load": os.getloadavg()[0], "seed": args.seed, "samples": {}}
        for label, binary in arms if i % 2 == 0 else arms[::-1]:
            with contextlib.closing(Client(binary)) as app:
                prepare(app)
                entry["samples"][label] = {case: [run(app) for _ in range(count)]
                                           for case, (count, run) in CASES.items()}
        history.append(entry)
        if args.log:
            with open(args.log, "a") as f:
                f.write(json.dumps(entry) + "\n")
    data = {(case, label): [v for e in history for v in e["samples"][label][case]]
            for case in CASES for label, _ in arms}
    rounds = {(case, label): [statistics.median(e["samples"][label][case]) for e in history]
              for case in CASES for label, _ in arms}
    loads = [e["load"] for e in history]
    print("load per round: " + " ".join(f"{v:.1f}" for v in loads))
    print(f"load average {min(loads):.1f} to {max(loads):.1f}, seed {args.seed}, "
          f"{time.monotonic() - began:.0f} s")
    print("| Case | Arm | Count | Median | p95 |")
    print("|---|---|---:|---:|---:|")
    for (case, label), xs in data.items():
        print(f"| {case} | {label} | {len(xs)} | {statistics.median(xs):.1f} | {p95(xs):.1f} |")
    if len(arms) != 2:
        return
    (a, _), (b, _) = arms
    print(f"\nmedians of {len(history)} rounds, paired; times in ms")
    print(f"| Case | {a} | {b} | {b} - {a} | 95 % interval |")
    print("|---|---:|---:|---:|---:|")
    for case in CASES:
        p, q = rounds[case, a], rounds[case, b]
        middle, bounds = interval([v - u for u, v in zip(p, q)])
        text = f"{bounds[0]:+.1f} to {bounds[1]:+.1f}" if bounds else "too few rounds"
        print(f"| {case} | {statistics.median(p):.1f} | {statistics.median(q):.1f} | {middle:+.1f} | {text} |")


main()
PY

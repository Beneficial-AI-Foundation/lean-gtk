#!/usr/bin/env bash
# How well the sound keeps up with the picture (docs/sound-plan.md sections 9 and 10; task
# 20.23): Lantern Bay plays on private sound servers, and its sound is watched from outside.
#
# Usage: scripts/audio-pacing.sh [OPTION...]
#
#   --seconds N       length of each run (default 60)
#   --server S        pulse, pipewire or both (default both, side by side)
#   --runs N          runs one after the other on each server (default 1)
#   --warm            another client's silent stream plays on the sink from 3 s before the demo
#   --load N          N busy processes run beside the demo
#   --demo PATH       a demo built elsewhere, for example with other defaults (default: build
#                     demo-nes here). It must take --measure N
#   --label TEXT      the first column of the table and the name of the curves
#   --out DIR         where the curves go (default .lake/audio-pacing)
#
# Each run has a display and a server of its own (with-xvfb.sh, with-pulse.sh) and plays on the
# null sink, which has a clock. Nothing of the caller's is used and no process is left behind
# (checked). A server that is not there is skipped with a line that says so, and is a failure
# when CI is set. Exit status: 0 measured, whatever the numbers are; 1 a run failed; 2 usage;
# 77 no server at all.
#
# How it is measured. The demo's connection goes through a relay in this script, which passes
# every byte on at once and reads along:
#
#   delivered   frames of sound the client sent
#   underruns   underflow messages of the server for the stream, with their times
#   dropped     from the sound itself: each tone of the tune is known, so what arrives tells
#               which frame of the tune it is, and what is missing before it was dropped. In a
#               rest this is only known at the next tone, up to 0.3 s later
#   accepted    calculated: 44100 for each second, which is what the demo makes, from the last
#               moment at which it was known. It is known when there was credit left after every
#               packet for 0.1 s: then the client's queue is empty and accepted = delivered +
#               dropped. The end is compared with the demo's own counters, and a queue that is
#               more than 40 ms off there is reported. While a server takes no sound, `queued`
#               includes what was dropped meanwhile
#   queued      accepted - delivered - dropped: the queue in the client
#   server_ms   the queue in the server: its buffer for the stream less the credit that is not
#               used up. It is an upper limit, since a server asks in portions
#   low_ms      the smallest server_ms since the sample before
#   told_ms     the queue the server tells another client (sink input information). PipeWire
#               always says 0
#   pause_ms    the longest time between two packets of sound since the sample before
#   switches    context switches of the client's sound thread, voluntary and involuntary, and
#               its processor time (10 ms steps), from /proc
#
#   busy        processors of the whole machine that were busy since the sample before
#
# Times count from the creation of the stream. The table gives the load average at the start and
# at the end, then the mean of `busy`. The drift is the slope of the sound that is made but not
# yet played. The queue in the server jitters by tens of milliseconds, so one minute gives it to
# about 5 ms/min only, and 20 s give nothing useful.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
command -v python3 >/dev/null || { echo "audio-pacing.sh: python3 not found" >&2; exit 1; }
exec python3 -I - "$@" <<'PY'
import argparse
import concurrent.futures
import contextlib
import csv
import os
import pathlib
import runpy
import select
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
from types import SimpleNamespace

RATE = 44100                   # the demo's sound: mono, signed 16-bit
STEP = 0.25                    # seconds between two samples
PROBE = runpy.run_path("scripts/pulse-probe.py")
STOP = threading.Event()


class Failure(Exception):
    pass


def arguments():
    p = argparse.ArgumentParser(prog="audio-pacing.sh", description="see the head of the script")
    p.add_argument("--seconds", type=int, default=60)
    p.add_argument("--server", choices=("pulse", "pipewire", "both"), default="both")
    p.add_argument("--runs", type=int, default=1)
    p.add_argument("--warm", action="store_true")
    p.add_argument("--load", type=int, default=0)
    p.add_argument("--demo", type=pathlib.Path)
    p.add_argument("--label", default="default")
    p.add_argument("--out", type=pathlib.Path, default=pathlib.Path(".lake/audio-pacing"))
    a = p.parse_args()
    if not 4 <= a.seconds <= 600 or not 1 <= a.runs <= 100 or not 0 <= a.load <= 64:
        p.error("--seconds is 4 to 600, --runs 1 to 100, --load 0 to 64")
    if "/" in a.label:
        p.error("--label becomes part of a file name")
    return a


# ---- the tune (LeanGtk/App/NesShell.lean, sampleAt without the lamp) ----------------------

NOTE = 11025
PERIODS = [200, 0, 168, 150, 134, 0, 150, 168, 225, 0, 178, 150, 134, 0, 112, 134]


def tune(frames):
    """The first frames of the demo's sound."""
    def note(i, t, period):
        phase = i % period
        return (4 * min(phase, period - phase) - period) * min(4 * t, NOTE - t) * 4000 // (period * NOTE)
    out = bytearray()
    for n in range(-(-frames // NOTE)):
        period = PERIODS[n % len(PERIODS)]
        out += struct.pack(f"<{NOTE}h", *(note(n * NOTE + t, t, period) for t in range(NOTE))
                           ) if period else bytes(2 * NOTE)
    return bytes(out)


class Listener:
    """Finds out which frames of the tune were left out."""
    REACH = 3 * RATE           # the longest gap that is recognised, in frames

    def __init__(self, pcm):
        self.pcm = pcm
        self.position, self.dropped, self.gaps = 0, 0, []
        self.waiting = []      # packets that do not continue the sound

    def hear(self, t, packet):
        at = 2 * self.position
        if not self.waiting and self.pcm[at:at + len(packet)] == packet:
            self.position += len(packet) // 2
            return
        self.waiting.append((t, packet))
        # 1000 frames of a tone are found in one place only. After a second gap the packets
        # before it do not fit: then the search is for those behind it.
        skipped = 0
        for n, (_, first) in enumerate(self.waiting):
            sound = b"".join(p for _, p in self.waiting[n:])
            if sum(map(bool, struct.unpack(f"<{len(sound) // 2}h", sound))) < 1000:
                break
            window = self.pcm[at:at + len(sound) + 2 * self.REACH]
            found = window.find(sound)
            while found % 2 == 1:
                found = window.find(sound, found + 1)
            if found >= 0:
                missing = found // 2 - skipped
                self.dropped += missing
                self.gaps.append((self.waiting[0][0], missing))
                self.position += (found + len(sound)) // 2
                self.waiting = []
                return
            skipped += len(first) // 2
        if len(self.waiting) > 2000:
            raise Failure("the sound cannot be followed")


# ---- the relay ---------------------------------------------------------------------------

class Relay(threading.Thread):
    """Between the demo and the server. Passes on first and reads afterwards."""
    def __init__(self, path, server, pcm):
        super().__init__(daemon=True)
        self.path, self.server = path, server
        self.lock = threading.Lock()
        self.listener = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.listener.bind(str(path))
        self.listener.listen(1)
        self.error = None
        self.created = self.index = self.channel = self.request = None
        self.target = self.credit = self.delivered = self.least = 0
        self.underruns, self.packets, self.closed = [], 0, False
        self.last, self.pause = None, 0.0
        self.sound = Listener(pcm)
        self.anchor = None     # (time, accepted), the last time it was known
        self.full = 0.0        # when the credit was last used up

    def run(self):
        try:
            self.listener.settimeout(20)
            client, _ = self.listener.accept()
            with client, socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as up:
                up.connect(self.server)
                self.carry(client, up)
        except Exception as e:
            self.error = f"relay: {e!r}"
        finally:
            self.closed = True
            self.listener.close()

    def carry(self, client, up):
        rest = {client: b"", up: b""}
        while not STOP.is_set():
            for s in select.select([client, up], [], [], 0.5)[0]:
                try:
                    data = s.recv(1 << 18)
                except ConnectionResetError:
                    data = b""
                if not data:
                    return
                try:
                    (up if s is client else client).sendall(data)
                except (BrokenPipeError, ConnectionResetError):
                    return
                t = time.monotonic()
                b = rest[s] + data
                at = 0
                while len(b) - at >= 20:
                    size, channel = struct.unpack_from(">2I", b, at)
                    if len(b) - at < 20 + size:
                        break
                    payload = b[at + 20:at + 20 + size]
                    at += 20 + size
                    with self.lock:
                        if s is client:
                            self.said(t, channel, payload)
                        else:
                            self.answered(t, channel, payload)
                rest[s] = b[at:]

    def said(self, t, channel, payload):
        if channel != PROBE["CONTROL"]:
            self.delivered += len(payload) // 2
            self.credit -= len(payload)
            self.packets += 1
            self.pause = max(self.pause, t - (self.last or t))
            self.last = t
            self.sound.hear(t, payload)
            if self.credit <= 0:
                self.full = t
            # Credit that is a moment old proves nothing: the client may not have it yet.
            known = self.delivered + self.sound.dropped
            if not self.anchor or t - self.full > 0.1 or known > self.made(t):
                self.anchor = (t, known)
            return
        r = PROBE["Reader"](payload)
        command, tag = r.get(), r.get()
        if command == PROBE["CREATE_PLAYBACK"]:
            if self.request is not None:
                raise Failure("the demo opened a second stream")
            self.request = tag

    def answered(self, t, channel, payload):
        if channel != PROBE["CONTROL"]:
            return
        r = PROBE["Reader"](payload)
        command, tag = r.get(), r.get()
        if command == PROBE["REPLY"] and tag == self.request and self.created is None:
            # channel, index, first credit; then the buffer sizes the server chose
            self.channel, self.index, missing, _, self.target = r.rest()[:5]
            self.credit += missing
            self.created = t
            self.least = self.target
        elif command == PROBE["REQUEST"]:
            self.credit += r.rest()[1]
            self.least = min(self.least, self.target - self.credit)
        elif command == PROBE["UNDERFLOW"]:
            self.underruns.append(t)

    def made(self, t):
        return self.anchor[1] + (t - self.anchor[0]) * RATE

    def state(self):
        """What is known now; `low` starts again."""
        with self.lock:
            if self.error:
                raise Failure(self.error)
            t, dropped = time.monotonic(), self.sound.dropped
            queued = 0
            if self.anchor:
                queued = max(0, round(self.made(t) - self.delivered - dropped))
            low, now = self.least, self.target - self.credit
            pause = max(self.pause, t - self.last if self.last else 0.0)
            self.least, self.pause = now, 0.0
            return SimpleNamespace(
                pause=pause * 1000, low=low * 500 / RATE, server=now * 500 / RATE,
                t=t, delivered=self.delivered, dropped=dropped, queued=queued,
                accepted=self.delivered + dropped + queued, underruns=len(self.underruns))


# ---- processes ---------------------------------------------------------------------------

@contextlib.contextmanager
def process(args, grace=5.0, **options):
    p = subprocess.Popen(args, **options)
    try:
        yield p
    finally:
        if p.stdin:
            with contextlib.suppress(OSError):
                p.stdin.close()
        for end in (p.terminate, p.kill, None):
            try:
                p.wait(grace)
                break
            except subprocess.TimeoutExpired:
                if end:
                    end()
        if p.stdout:
            p.stdout.close()


def until(what, condition, limit):
    end = time.monotonic() + limit
    while not (value := condition()):
        if STOP.is_set():
            raise Failure("stopped")
        if time.monotonic() >= end:
            raise Failure(f"no {what} within {limit} s")
        time.sleep(0.01)
    return value


@contextlib.contextmanager
def server(kind, work):
    """A private server with the null sink as its default; its variables as attributes."""
    log = work / "server.log"
    with open(log, "wb") as errors, process(
            ["scripts/with-pulse.sh", "--server", kind, "--default-sink", "null", "sh", "-c",
             'env | grep "^LGTK_PULSE_" >"$1.tmp"; mv "$1.tmp" "$1"; exec cat', "sh",
             str(work / "server")],
            grace=15.0, env={**os.environ, "TMPDIR": str(work)}, stdin=subprocess.PIPE,
            stdout=subprocess.DEVNULL, stderr=errors) as p:
        until("private server", lambda: (work / "server").exists() or p.poll() is not None, 90)
        if not (work / "server").exists():
            raise Failure(f"no private server: {log.read_text()[-2000:]}")
        found = dict(line.removeprefix("LGTK_PULSE_").split("=", 1)
                     for line in (work / "server").read_text().splitlines())
        yield SimpleNamespace(**{k.lower(): v for k, v in found.items()})


def connect(where, name):
    return PROBE["connect"](SimpleNamespace(socket=where.socket, cookie=where.cookie,
                                            zero_cookie=False, version=13, reply_timeout=5.0), name)


@contextlib.contextmanager
def warm(where):
    """Another client plays silence, so the sink is running when the demo starts."""
    c = connect(where, "lgtk-pacing-warm")
    done, problem = threading.Event(), []

    def feed():
        try:
            channel = c.create("null", 48000, 2, 38400, name="warm")[0]
            while not done.is_set():
                if c.credit >= 4:
                    n = c.credit - c.credit % 4
                    c.send_audio(channel, bytes(n))
                    c.credit -= n
                c.pump(0.2)
        except Exception as e:
            problem.append(e)
    t = threading.Thread(target=feed, daemon=True)
    t.start()
    try:
        time.sleep(3)
        yield
        if problem:
            raise Failure(f"the other stream ended: {problem[0]}")
    finally:
        done.set()
        t.join(5)
        c.close()


# ---- one run -----------------------------------------------------------------------------

STARTING = threading.Lock()    # `xvfb-run -a` looks for a free number: one at a time


def sound_thread(pid):
    """The demo has five threads. The last one is the client's, which starts after the one that
    runs `main`; `measure` checks that it woke up about as often as sound was sent."""
    threads = sorted(int(t.name) for t in pathlib.Path(f"/proc/{pid}/task").iterdir())
    if len(threads) != 5:
        raise Failure(f"the demo has {len(threads)} threads, not 5: which one is the sound's?")
    return threads[-1]


def counters(pid, tid):
    """Voluntary and involuntary context switches, and processor time in milliseconds."""
    base = pathlib.Path(f"/proc/{pid}/task/{tid}")
    status = dict(line.split(":", 1) for line in (base / "status").read_text().splitlines())
    fields = (base / "stat").read_text().rsplit(")", 1)[1].split()
    return (int(status["voluntary_ctxt_switches"]), int(status["nonvoluntary_ctxt_switches"]),
            (int(fields[11]) + int(fields[12])) * 1000 // os.sysconf("SC_CLK_TCK"))


COLUMNS = ["t", "accepted", "delivered", "dropped", "queued", "server_ms", "low_ms", "told_ms",
           "underruns", "pause_ms", "switches", "involuntary", "cpu_ms", "busy", "load"]


def machine():
    """Processor time of the whole machine that was not idle, in seconds."""
    with open("/proc/stat") as f:
        ticks = list(map(int, f.readline().split()[1:9]))
    return (sum(ticks) - ticks[3] - ticks[4]) / os.sysconf("SC_CLK_TCK")


def watch(p, relay, where, pid, seconds):
    """A row for every STEP until the demo closes its connection."""
    until("sound from the demo", lambda: relay.error or relay.packets, 30)
    relay.state()              # raises the relay's error
    tid, info = sound_thread(pid), connect(where, "lgtk-pacing-watch")
    before = (time.monotonic(), machine())
    rows, due, end = [], time.monotonic(), time.monotonic() + seconds + 30
    try:
        while not relay.closed:
            if STOP.is_set() or time.monotonic() > end:
                raise Failure("the demo did not end in time")
            try:
                # index, name, module, client, sink, format, map, volume, buffer (us), ...
                buffered = info.call(29, PROBE["u32"](relay.index))[8]
                switches = counters(pid, tid)
            except (PROBE["Failure"], OSError):
                break          # the stream or the demo has just ended
            s = relay.state()
            now = (time.monotonic(), machine())
            used, before = (now[1] - before[1]) / (now[0] - before[0]), now
            rows.append([round(s.t - relay.created, 3), s.accepted, s.delivered, s.dropped,
                         s.queued, round(s.server, 1), round(s.low, 1), round(buffered / 1000, 1),
                         s.underruns, round(s.pause), *switches, round(used, 2),
                         round(os.getloadavg()[0], 2)])
            due += STEP
            while (left := due - time.monotonic()) > 0 and not relay.closed:
                time.sleep(min(left, 0.05))
    finally:
        info.close()
    if len(rows) * STEP < seconds / 2:
        raise Failure(f"only {len(rows)} samples: {p.poll()}")
    return rows


@contextlib.contextmanager
def busy(n):
    with contextlib.ExitStack() as stack:
        for _ in range(n):
            stack.enter_context(process([sys.executable, "-I", "-c", "while True: pass"], grace=0.01))
        yield


def slope(points):
    """Least squares, per unit of the first coordinate."""
    n = len(points)
    mx, my = sum(x for x, _ in points) / n, sum(y for _, y in points) / n
    return sum((x - mx) * (y - my) for x, y in points) / sum((x - mx) ** 2 for x, _ in points)


HEAD = ("| run | server | load | busy | underruns in 1 s | later | accepted | delivered | dropped "
        "| of these after 3 s | client queue max ms | server queue ms, least / median | longest pause ms | drift ms/min "
        "| wake-ups/s | involuntary/s | cpu ms/s |\n|" + "---|" * 17)


@contextlib.contextmanager
def ending(pid_file):
    """Ends the demo itself: ending `xvfb-run` leaves its command running. Then `xvfb-run` ends
    by itself and stops its display."""
    try:
        yield
    finally:
        with contextlib.suppress(OSError):
            pid = int(pid_file.read_text())
            if str(pid_file.parent).encode() in pathlib.Path(f"/proc/{pid}/environ").read_bytes():
                os.kill(pid, signal.SIGTERM)


def measure(a, demo, pcm, kind, number, work):
    work.mkdir()
    (work / "run").mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PULSE_", "LGTK_"))}
    with server(kind, work) as where, (warm(where) if a.warm else contextlib.nullcontext()):
        relay = Relay(work / "relay", where.socket, pcm)
        env.update(PULSE_SERVER=f"unix:{work / 'relay'}", PULSE_COOKIE=where.cookie,
                   HOME=str(work), XDG_RUNTIME_DIR=str(work / "run"))
        with busy(a.load), open(work / "out", "wb") as out, open(work / "err", "wb") as err:
            relay.start()
            said = lambda: (work / "out").read_text() + (work / "err").read_text()[-2000:]
            with contextlib.ExitStack() as stack:
                with STARTING:
                    p = stack.enter_context(process(
                        ["scripts/with-xvfb.sh", "sh", "-c", 'echo $$ >"$1.tmp"; mv "$1.tmp" "$1"; '
                         'shift; exec "$@"', "sh", str(work / "pid"), str(demo), "--measure",
                         str(a.seconds)], env=env, stdout=out, stderr=err))
                    stack.enter_context(ending(work / "pid"))
                    until("demo", lambda: (work / "pid").exists() or p.poll() is not None, 30)
                if not (work / "pid").exists():
                    raise Failure(f"the demo did not start: {said()}")
                try:
                    rows = watch(p, relay, where, int((work / "pid").read_text()), a.seconds)
                    code = p.wait(15)
                except (Failure, subprocess.TimeoutExpired) as e:
                    raise Failure(f"{e}; the demo said: {said()}") from None
            relay.join(5)
    told = dict(w.split("=") for line in said().splitlines() if line.startswith("Lantern Bay sound")
                for w in line.split() if "=" in w)
    if code or not told:
        raise Failure(f"the demo ended with {code}: {said()}")
    told = {k: int(v) for k, v in told.items()}

    # The demo's counters are exact; what was followed from outside has to agree with them.
    if relay.delivered != told["delivered"] or len(relay.underruns) != told["underruns"]:
        raise Failure(f"the relay saw {relay.delivered} frames and {len(relay.underruns)} "
                      f"underruns, the demo counted {told}")
    accepted, dropped = rows[-1][1], relay.sound.dropped
    # The program drops at its end what is still queued. Drops in the last rest are not heard.
    if abs(told["accepted"] - accepted) > RATE or not 0 <= told["dropped"] - dropped <= RATE // 2:
        raise Failure(f"calculated: {accepted} accepted, {dropped} dropped; the demo: {told}")
    off = (rows[-1][4] - (told["dropped"] - dropped)) * 1000 / RATE

    path = a.out / f"{a.label}-{kind}-{number}.csv"
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(COLUMNS)
        w.writerows(rows)
    late = [dict(zip(COLUMNS, r)) for r in rows if r[0] >= 3]
    first, last = late[0], late[-1]
    grown = lambda name: last[name] - first[name]
    if grown("switches") < relay.packets / 4:
        raise Failure("the thread taken for the sound's slept while sound was sent")
    # accepted - played: grows when the demo makes sound faster than the server plays it.
    # Dropped sound counts as ahead, so that a drop is no step in the curve.
    ahead = [(r["t"] / 60, (r["accepted"] - r["delivered"]) * 1000 / RATE + r["server_ms"])
             for r in late]
    low, middle = min(r["low_ms"] for r in late), sorted(r["server_ms"] for r in late)[len(late) // 2]
    early = sum(u - relay.created <= 1 for u in relay.underruns)
    line = (f"| {a.label} {number} | {kind} | {rows[0][-1]:.1f}-{rows[-1][-1]:.1f} "
            f"| {sum(r['busy'] for r in late) / len(late):.1f} | {early} "
            f"| {len(relay.underruns) - early} | {told['accepted']} | {told['delivered']} "
            f"| {told['dropped']} | {grown('dropped')} "
            f"| {max(r['queued'] for r in late) * 1000 / RATE:.0f} | {low:.0f} / {middle:.0f} "
            f"| {max(r['pause_ms'] for r in late)} "
            f"| {slope(ahead):+.1f} | {grown('switches') / grown('t'):.0f} "
            f"| {grown('involuntary') / grown('t'):.1f} | {grown('cpu_ms') / grown('t'):.1f} |")
    notes = [f"stream buffer in the server {relay.target / 2 / RATE * 1000:.0f} ms"]
    if abs(off) > 40:
        notes.append(f"QUEUE OFF by {off:+.0f} ms at the end")
    for name, events in (("underruns at", [f"{u - relay.created:.2f}" for u in relay.underruns]),
                         ("gaps (s: ms)", [f"{t - relay.created:.2f}: {n * 1000 / RATE:.0f}"
                                           for t, n in relay.sound.gaps])):
        if events:
            notes.append(f"{name} {', '.join(events[:12])}" + (" ..." if len(events) > 12 else ""))
    return f"{line}\n    {path}; " + "; ".join(notes)


# ---- all runs ----------------------------------------------------------------------------

def leftovers(work):
    """Processes that came from here have the work directory in their arguments or environment."""
    found = []
    for p in pathlib.Path("/proc").iterdir():
        if p.name.isdigit() and int(p.name) != os.getpid():
            with contextlib.suppress(OSError):
                if str(work).encode() in (p / "cmdline").read_bytes() + (p / "environ").read_bytes():
                    found.append(p.name)
    return found


def present(kind):
    p = subprocess.run(["scripts/with-pulse.sh", "--server", kind, "true"], text=True,
                       stdin=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=400)
    if p.returncode == 77:
        print(p.stderr.strip())
        return False
    if p.returncode:
        raise Failure(p.stderr.strip())
    return True


def main():
    def stop(signum, _frame):
        STOP.set()
        raise SystemExit(128 + signum)
    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(s, stop)
    a = arguments()
    kinds = [k for k in ("pulse", "pipewire") if a.server in (k, "both") and present(k)]
    if not kinds:
        return 77
    if a.demo is None:
        subprocess.run(["lake", "build", "demo-nes"], check=True, stdout=subprocess.DEVNULL)
    demo = (a.demo or pathlib.Path(".lake/build/bin/demo-nes")).resolve()
    a.out.mkdir(parents=True, exist_ok=True)
    pcm = tune((a.seconds + 5) * RATE)
    work = pathlib.Path(tempfile.mkdtemp(prefix="lgpc.", dir="/tmp"))   # short: it holds sockets
    good = True

    def runs(kind):
        fine = True
        for n in range(1, a.runs + 1):
            try:
                text = measure(a, demo, pcm, kind, n, work / f"{kind}{n}")
            except Exception as e:
                fine, text = False, f"audio-pacing: FAILED: {a.label} {n} on {kind}: {e}"
            if STOP.is_set():
                return False
            print(text, flush=True)
        return fine
    print(HEAD, flush=True)
    pool = concurrent.futures.ThreadPoolExecutor(len(kinds))
    try:
        jobs = [pool.submit(runs, k) for k in kinds]
        good = all([j.result() for j in jobs])
    finally:
        # Reached early only by a signal: the threads see STOP and end their processes.
        pool.shutdown()
        end = time.monotonic() + 5
        while (left := leftovers(work)) and time.monotonic() < end:
            time.sleep(0.05)
        shutil.rmtree(work, ignore_errors=True)
        if left:
            print(f"audio-pacing: FAILED: still running: {' '.join(left)}")
    return 0 if good and not left else 1


try:
    sys.exit(main())
except (Failure, subprocess.SubprocessError) as e:
    print(f"audio-pacing: FAILED: {e}", file=sys.stderr)
    sys.exit(1)
PY

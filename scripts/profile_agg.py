"""Profile bench under GDB in a separate run (Plan §8.2–3).

lake build bench
scripts/profile.sh --out .lake/profiles.md
scripts/profile.sh --scene S3 --frames S3=3 --interval-ms 50 --out .lake/s3.md
scripts/profile.sh --reference bin/base --candidate bin/trial --scene S2
scripts/bench.sh --resume --profiles .lake/profiles.md

Use the same revision and binaries as the timing run. Repeat that run's
bench.sh options when resuming. Each profile spans startup through normal
exit, including setup and warm-up. All threads contribute at every stop.
Only the aggregate is retained. Standard output defaults to Markdown.
"""

import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time

SCENES = ("S1", "S1.4k", "S2", "S3", "S4", "S5", "S6", "S7", "S8", "S9",
          "S1.bgrx", "S1.4k.bgrx", "S3.bgrx", "S4.bgrx", "S6.bgrx",
          "S10.move", "S10.scale2", "S10.pinch", "S10.bgra", "S10.scroll")
DEFAULTS = {"S2": 20, "S5": 20, "S6": 200, "S7": 2, "S9": 100, "S6.bgrx": 200,
            "S10.move": 100, "S10.scale2": 100, "S10.pinch": 100, "S10.bgra": 100,
            "S10.scroll": 100}
WAIT = re.compile(r"futex|pthread_(?:cond_wait|cond_timedwait|clockjoin|join)|"
                  r"nanosleep|(?:^|_)(?:p?poll|epoll_pwait|epoll_wait|p?select)(?:$|_)")
FUNCTION = re.compile(r',func="((?:[^"\\]|\\.)*)"')


def threads(record):
    ids = re.findall(r'[{,]thread-id="([0-9]+)"', record)
    count = re.search(r'number-of-threads="([0-9]+)"', record)
    if not ids or not count or len(ids) != int(count[1]) or len(set(ids)) != len(ids):
        raise ValueError(f"incomplete GDB thread list: {record}")
    return ids


def symbols(record):
    names = tuple(FUNCTION.findall(record))
    if not names or len(names) != record.count("frame={"):
        raise ValueError(f"incomplete GDB stack: {record}")
    return names


def quote(value):
    return "`" + str(value).replace("`", "'").replace("|", r"\|").replace("\n", " ") + "`"


class Profile:
    """Aggregate stack prefixes and inclusive function hits without saving dumps."""

    def __init__(self):
        self.stops = 0
        self.leaves = defaultdict(Counter)
        self.waits = Counter()
        self.stacks = Counter()
        self.inclusive = Counter()

    def observe(self, snapshot):
        if not snapshot:
            raise ValueError("empty profile stop")
        self.stops += 1
        for tid, stack in snapshot.items():
            self.leaves[tid][stack[0]] += 1
            waiting = any(WAIT.search(name) for name in stack)
            self.waits[tid] += int(waiting)
            self.stacks[waiting, stack[:5]] += 1
            if not waiting:
                self.inclusive.update(sorted(set(stack)))

    def markdown(self, top):
        if not self.stops:
            raise ValueError("no samples before exit, reduce --interval-ms or increase --frames")
        total = self.stacks.total()
        waits = self.waits.total()
        lines = [f"{self.stops} stops, {total} thread observations, {waits} with wait symbols.",
                 "", "| GDB thread | Observations | Wait | Other | Most frequent leaf |",
                 "|---:|---:|---:|---:|---|"]
        for tid in sorted(self.leaves, key=int):
            counts = self.leaves[tid]
            n, w = counts.total(), self.waits[tid]
            leaf, hits = counts.most_common(1)[0]
            lines.append(f"| {tid} | {n} | {w} | {n-w} | {quote(leaf)} ({hits}) |")
        lines += ["", "| Inclusive hits outside waits | Function |", "|---:|---|"]
        for name, n in self.inclusive.most_common(top):
            lines.append(f"| {n} | {quote(name)} |")
        lines += ["", "| Group | Hits | Leaf ← callers |", "|---|---:|---|"]
        for waiting, group in [(False, "Other"), (True, "Wait")]:
            ranks = Counter({s: n for (w, s), n in self.stacks.items() if w == waiting})
            for stack, n in ranks.most_common(top):
                lines.append(f"| {group} | {n} | {quote(' ← '.join(stack))} |")
        return "\n".join(lines)


def command(debugger, request):
    """Wait for both acknowledgement and the asynchronous all-stop event.

    A short-lived process may exit before the next interruption. Its exit
    notification precedes any error for interrupting an absent inferior.
    """
    debugger.stdin.write(request + "\n")
    debugger.stdin.flush()
    result = None
    stopped = request != "-exec-interrupt --all"
    for line in debugger.stdout:
        line = line.rstrip()
        if line.startswith('*stopped,reason="exited-normally"'):
            return None
        if line.startswith("*stopped"):
            if stopped or 'signal-name="SIGINT"' not in line or 'stopped-threads="all"' not in line:
                raise RuntimeError(f"unexpected target stop: {line}")
            stopped = True
        elif line.startswith("^"):
            expected = "^running" if request in ("-exec-run", "-exec-continue --all") else "^done"
            if not line.startswith(expected):
                raise RuntimeError(f"GDB {request}: {line}")
            result = line
        if result is not None and stopped:
            return result
    raise RuntimeError(f"GDB closed during {request}")


def sample(argv, interval_ms, depth):
    env = dict(os.environ, LC_ALL="C", DEBUGINFOD_URLS="")
    profile = Profile()
    with subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          start_new_session=True, env=env, text=True, errors="replace") as gdb:
        try:
            for request in ("-gdb-set confirm off", "-gdb-set disable-randomization off",
                            "-gdb-set mi-async on", "-inferior-tty-set /dev/null", "-exec-run"):
                command(gdb, request)
            while True:
                time.sleep(interval_ms / 1000)
                if command(gdb, "-exec-interrupt --all") is None:
                    break
                ids = threads(command(gdb, "-thread-list-ids"))
                profile.observe({tid: symbols(command(gdb, f"-stack-list-frames --thread {tid} 0 {depth-1}"))
                                 for tid in ids})
                command(gdb, "-exec-continue --all")
        finally:
            # Allow GDB to reap its inferior and xvfb-run to remove its cookie
            # even when parsing fails or the operator interrupts the sampler.
            try:
                if gdb.poll() is None:
                    gdb.communicate("-gdb-exit\n", timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(gdb.pid, signal.SIGKILL)
                raise
        if gdb.returncode:
            raise RuntimeError("GDB failed at shutdown")
    return profile


def options():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, help="Markdown file for bench.sh --profiles")
    parser.add_argument("--scene", choices=SCENES, action="append", help="repeat to profile a subset")
    parser.add_argument("--frames", action="append", default=[], metavar="SCENE=N",
                        help=f"repeatable (seconds for S9), default one except {DEFAULTS} and fixed-duration S8")
    parser.add_argument("--interval-ms", type=int, default=50, help="sleep after each resume (default 50)")
    parser.add_argument("--depth", type=int, default=24, help="frames per thread (default 24)")
    parser.add_argument("--top", type=int, default=8, help="rows per ranking (default 8)")
    parser.add_argument("--reference", type=Path, default=Path(".lake/build/bin/bench"))
    parser.add_argument("--candidate", type=Path, help="optional second binary from the same commit")
    args = parser.parse_args()
    if not (1 <= args.interval_ms <= 60000 and 1 <= args.depth <= 512 and args.top > 0):
        parser.error("expected interval 1–60000 ms, depth 1–512 and positive --top")
    args.scene = args.scene or SCENES
    if len(set(args.scene)) != len(args.scene):
        parser.error("duplicate scene")
    frames = {s: DEFAULTS.get(s, 1) for s in args.scene if s != "S8"}
    for assignment in args.frames:
        name, _, n = assignment.partition("=")
        if name not in frames or not re.fullmatch("[1-9][0-9]*", n):
            parser.error(f"invalid frame selection {assignment}")
        frames[name] = int(n)
        if name == "S7" and frames[name] % 2:
            parser.error("S7 needs an even frame count")
    args.frames = frames
    return args


def main():
    args = options()
    if not shutil.which("gdb"):
        sys.exit("profile: GDB unavailable, install gdb to collect profiles")
    version = subprocess.check_output(["gdb", "-nx", "--version"], text=True).splitlines()[0]
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    lines = ["### All-thread stack sampling", "",
             f"Collected {datetime.now(timezone.utc).isoformat()} at {quote(revision)} "
             f"on {quote(platform.platform())} with {quote(version)}.", "",
             quote(shlex.join(["scripts/profile.sh", *sys.argv[1:]])), "",
             f"GDB pauses every thread after {args.interval_ms} ms of requested run time per stop. "
             f"The depth limit is {args.depth}. The top {args.top} entries per ranking are shown. "
             "Sampling spans process startup, setup, warm-up and measured work through exit. "
             "Debugger pauses invalidate frame timings.", "",
             "One observation is one thread at one stop. Wait stacks contain a recognized futex, "
             "condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. "
             "Inclusive counts credit each distinct function once per other stack. Stack rankings "
             "group the first five frames starting at the leaf.", ""]
    arms = {"reference": args.reference}
    if args.candidate:
        arms["candidate"] = args.candidate
    for arm, path in arms.items():
        if not path.is_file() or not os.access(path, os.X_OK):
            raise ValueError(f"missing executable {path}, build with lake build bench")
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        lines += [f"### {arm.capitalize()} arm", "", f"{quote(path)} SHA-256 {quote(digest)}", ""]
        for scene in args.scene:
            argv = ["gdb", "-nx", "-q", "-iex", "set auto-load off", "-iex",
                    "set debuginfod enabled off", "--interpreter=mi2", "--args", str(path),
                    "S9-control" if scene == "S9" else scene]
            if scene == "S8":
                argv.insert(0, "scripts/with-xvfb.sh")
            else:
                argv.append(str(args.frames[scene]))
            print(f"profiling {arm} {scene}", file=sys.stderr, flush=True)
            result = sample(argv, args.interval_ms, args.depth)
            lines += [f"#### {scene}", "", quote(shlex.join(argv)), "", result.markdown(args.top), ""]
    report = "\n".join(lines)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", dir=args.out.parent, delete=False, encoding="utf-8") as f:
            f.write(report)
        os.replace(f.name, args.out)
    else:
        sys.stdout.write(report)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"profile: {exc}")

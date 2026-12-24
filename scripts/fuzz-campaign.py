#!/usr/bin/env python3
"""Long fuzz campaigns: the engine of scripts/fuzz.sh. See docs/fuzzing.md.

A campaign is many short runs ("chunks") of the fuzz executable. Each chunk has a target, a number
and a seed of its own. The state is one file, DIR/state.json, which is replaced as a whole after
every chunk. A chunk counts when it is in that file and not before, so a campaign can be stopped
at any time, even with SIGKILL, and loses only the chunks that were running.

Standard library only. Needs Python 3.8 on macOS or Linux.
"""

import argparse
import datetime
import fcntl
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The only file that a target reads. Paths are relative to the directory of the run.
FIXTURES = ["Tests/X11/Fixtures/window.bin"]

# target: (share of the CPU time, fewest cases of a chunk)
# One share for each kind of case: wayland has three (messages, keymaps, sessions) and pulse two
# (bytes, sessions). A target checks that it reached every outcome only from a number of cases on,
# so no chunk is smaller than that. diff has no such rule.
TARGETS = {
    "font": (1, 100000),
    "events": (1, 100000),
    "x11": (1, 100000),
    "x11ext": (1, 20000),
    "wayland": (3, 20000),
    "pulse": (2, 20000),
    "wav": (1, 100000),
    "png": (1, 20000),
    "dbus": (1, 20000),
    "desktop": (1, 20000),
    "win": (1, 20000),
    "diff": (1, 64),
}

CLEAN, FAILED, USAGE, STOPPED = 0, 1, 2, 3
OUTPUT_LIMIT = 16 * 2**20
SETTINGS = ["cpu_hours", "targets", "chunk_seconds", "wall", "memory_mb", "max_failures", "seed"]


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


def refuse(message):
    print("fuzz-campaign: " + message, file=sys.stderr)
    sys.exit(USAGE)


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as f:
        for part in iter(lambda: f.read(1 << 20), b""):
            digest.update(part)
    return digest.hexdigest()


def git(*args):
    try:
        run = subprocess.run(["git", "-C", ROOT, *args], stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, check=True)
        return run.stdout.decode().strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def machine():
    cpu = platform.processor() or platform.machine()
    try:
        if sys.platform == "darwin":
            cpu = subprocess.check_output(["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"],
                                          stderr=subprocess.DEVNULL).decode().strip()
        else:
            with open("/proc/cpuinfo") as f:
                cpu = next((x.split(":", 1)[1].strip() for x in f if x.startswith("model name")), cpu)
    except (OSError, subprocess.CalledProcessError):
        pass
    return "%s, %s logical CPUs, %s" % (cpu, os.cpu_count(), platform.platform())


# ---------------------------------------------------------------------------------------------
# State

def write_atomically(path, value):
    temporary = path + ".new"
    with open(temporary, "w") as f:
        json.dump(value, f, indent=1)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary, path)


def load(directory):
    path = os.path.join(directory, "state.json")
    if not os.path.exists(path):
        return None
    try:
        with open(path) as f:
            return json.load(f)
    except ValueError as e:
        refuse("%s is damaged: %s" % (path, e))


def lock(directory):
    """The open lock file, or None if a campaign runs in this directory."""
    f = open(os.path.join(directory, "lock"), "a")
    for _ in range(5):  # a summary holds it for a moment
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return f
        except OSError:
            time.sleep(0.1)
    f.close()
    return None


def seed_of(base, target, number):
    """Seeds are far apart, so that two chunks never share a case."""
    text = "%d/%s/%d" % (base, target, number)
    return int.from_bytes(hashlib.sha256(text.encode()).digest()[:6], "big")


def shares(state):
    """The CPU seconds that each target must reach with clean chunks."""
    weights = {t: TARGETS[t][0] for t in state["settings"]["targets"]}
    whole = 3600.0 * state["settings"]["cpu_hours"]
    return {t: whole * w / sum(weights.values()) for t, w in weights.items()}


def totals(state):
    out = {}
    for t in state["settings"]["targets"]:
        mine = [c for c in state["chunks"] if c["target"] == t]
        clean = [c for c in mine if c["verdict"] == "clean"]
        out[t] = {
            "cpu": sum(c["cpu"] for c in clean),
            "cases": sum(c["cases"] for c in clean),
            "clean": len(clean),
            "failures": len(mine) - len(clean),
            "failed_cpu": sum(c["cpu"] for c in mine if c["verdict"] != "clean"),
        }
    return out


def given_up(state, t, sums):
    return sums[t]["failures"] >= state["settings"]["max_failures"]


# ---------------------------------------------------------------------------------------------
# One child

def start(command, cwd, out, wall, env=None):
    """A child in a process group of its own, so that all of it can be stopped."""
    def prepare():
        os.nice(10)
        # If this program is killed, nobody watches the child any more. This ends it then.
        if wall:
            _, hard = resource.getrlimit(resource.RLIMIT_CPU)
            limit = int(wall) + 60
            if hard == resource.RLIM_INFINITY or hard > limit:
                resource.setrlimit(resource.RLIMIT_CPU, (limit, hard))
    return subprocess.Popen(command, cwd=cwd, stdin=subprocess.DEVNULL, stdout=out,
                            stderr=subprocess.STDOUT, start_new_session=True, env=env,
                            preexec_fn=prepare)


def signal_group(child, number):
    try:
        os.killpg(child.pid, number)
    except (ProcessLookupError, PermissionError):
        pass


def reap(child, block=False):
    """Waits for this child only. Its own CPU time and memory come with it."""
    pid, status, usage = os.wait4(child.pid, 0 if block else os.WNOHANG)
    if pid == 0:
        return None
    code = -os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status)
    child.returncode = code  # subprocess must not wait for it again
    unit = 1 if sys.platform == "darwin" else 1024
    return code, usage.ru_utime + usage.ru_stime, usage.ru_maxrss * unit


def resident(pids):
    """Bytes of memory in use now, by process."""
    if not pids:
        return {}
    run = subprocess.run(["ps", "-o", "pid=,rss=", "-p", ",".join(map(str, pids))],
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    rows = [line.split() for line in run.stdout.decode().splitlines()]
    return {int(r[0]): int(r[1]) * 1024 for r in rows if len(r) == 2}


def limited(seconds, command):
    """Runs one command with a wall limit, for the plain use of fuzz.sh. macOS has no `timeout`."""
    child = subprocess.Popen(command)
    def stop(number, _):
        child.send_signal(number)
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    try:
        code = child.wait(timeout=seconds or None)
        return 128 - code if code < 0 else code
    except subprocess.TimeoutExpired:
        child.terminate()
        try:
            child.wait(timeout=5)
        except subprocess.TimeoutExpired:
            child.kill()
            child.wait()
        print("fuzz.sh: stopped after %d s" % seconds, file=sys.stderr)
        return 124


# ---------------------------------------------------------------------------------------------
# Judging a chunk

def judge(target, cases, seed, code, reason, text):
    """Why a finished chunk is not clean, or None. A chunk is clean only if it says so itself: the
    exit code is 0, no line has FAIL, the first line repeats the request, and the last line of a
    finished run is there."""
    if reason:
        return reason
    if code < 0:
        try:
            name = signal.Signals(-code).name
        except ValueError:
            name = str(-code)
        return "crashed with signal " + name
    if re.search(r"\bFAIL\b", text):
        line = next(x for x in text.splitlines() if re.search(r"\bFAIL\b", x))
        return line.strip()[:300]
    if code != 0:
        last = text.strip().splitlines()[-1:] or ["no output"]
        return "exit code %d: %s" % (code, last[0][:300])
    head = r"^%s seed=%d start=0 (?:cases|streams|files|scenes)=%d\b" % (target, seed, cases)
    done = r"negativeControl=passed\s*$" if target == "diff" else r"elapsedMs=\d+\s*$"
    if not re.search(head, text, re.M) or not re.search(done, text):
        return "exit code 0, but the output does not say that all cases ran"
    return None


# ---------------------------------------------------------------------------------------------
# The campaign

class Campaign:
    def __init__(self, directory, state, jobs):
        self.directory = directory
        self.state = state
        self.jobs = jobs
        self.running = []
        self.stopping = None
        self.taken = {}
        for c in state["chunks"]:
            self.taken.setdefault(c["target"], set()).add(c["number"])

    def save(self):
        self.state["sessions"][-1]["end"] = now()
        write_atomically(os.path.join(self.directory, "state.json"), self.state)

    def next_target(self):
        """The target that is furthest behind its share, counting what runs now."""
        sums, want = totals(self.state), shares(self.state)
        best = None
        for t in self.state["settings"]["targets"]:
            mine = [r for r in self.running if r["target"] == t]
            if sums[t]["failures"] + len(mine) >= self.state["settings"]["max_failures"] and \
                    sums[t]["failures"] > 0:
                continue
            part = (sums[t]["cpu"] + sum(r["expected"] for r in mine)) / want[t]
            if part < 1 and (best is None or part < best[0]):
                best = (part, t)
        return best and best[1]

    def launch(self, t):
        taken = self.taken.setdefault(t, set())
        number = next(n for n in range(len(taken) + 1) if n not in taken)
        taken.add(number)
        seed = seed_of(self.state["settings"]["seed"], t, number)
        # The speed so far says how many cases fill a chunk.
        cases, expected = TARGETS[t][1], float(self.state["settings"]["chunk_seconds"])
        sums = totals(self.state)[t]
        if sums["cpu"] > 0:
            speed = sums["cases"] / sums["cpu"]
            # The last chunk of a target is as long as what is missing.
            missing = shares(self.state)[t] - sums["cpu"] - sum(
                r["expected"] for r in self.running if r["target"] == t)
            cases = max(cases, int(speed * min(expected, 1.02 * missing + 1)))
            expected = cases / speed
        elif t != "diff":
            expected = min(expected, 10.0)
        log = os.path.join(self.directory, "out", "%s-%d.txt" % (t, number))
        env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SYSROOT")}
        env["LGTK_FUZZ_WALL"] = "0"  # the limit of this program counts
        if os.path.exists(log):
            os.unlink(log)  # a child that outlived a killed campaign may still write to it
        with open(log, "wb") as out:
            child = start(["./fuzz", t, str(cases), str(seed), "0"],
                          os.path.join(self.directory, "run"), out,
                          self.state["settings"]["wall"], env)
        self.running.append({
            "target": t, "number": number, "seed": seed, "cases": cases, "expected": expected,
            "child": child, "log": log, "since": time.monotonic(), "begin": now(), "reason": None})

    def finish(self, r, code, cpu, memory):
        size = os.path.getsize(r["log"])
        with open(r["log"], "rb") as f:
            text = f.read(OUTPUT_LIMIT).decode("utf-8", "replace")
        limit = self.state["settings"]["memory_mb"]
        if not r["reason"] and memory > limit * 2**20:
            r["reason"] = "used %d MB of memory, more than %d" % (memory >> 20, limit)
        if not r["reason"] and size > OUTPUT_LIMIT:
            r["reason"] = "printed more than %d bytes" % OUTPUT_LIMIT
        why = judge(r["target"], r["cases"], r["seed"], code, r["reason"], text)
        chunk = {k: r[k] for k in ("target", "number", "seed", "cases", "begin")}
        chunk.update(cpu=round(cpu, 3), wall=round(time.monotonic() - r["since"], 3),
                     memory_mb=round(memory / 2**20, 1), verdict="clean" if why is None else "failed")
        if why is not None:
            whole = "%s %d %d 0" % (r["target"], r["cases"], r["seed"])
            one = re.search(r"replay: lake exe fuzz (\w+ 1 \d+ \d+)", text)
            chunk.update(reason=why, exit=code, output=os.path.relpath(r["log"], self.directory),
                         replay="lake exe fuzz " + (one.group(1) if one else whole),
                         chunk="lake exe fuzz " + whole)
            print("FAILURE %s, chunk %d: %s\n  replay: %s\n  output: %s" % (
                r["target"], r["number"], why, chunk["replay"], r["log"]), flush=True)
        self.state["chunks"].append(chunk)
        self.save()
        if why is None:
            os.unlink(r["log"])

    def poll(self, look_at_memory):
        memory = resident([r["child"].pid for r in self.running]) if look_at_memory else {}
        wall, limit = (self.state["settings"][k] for k in ("wall", "memory_mb"))
        for r in list(self.running):
            ended = reap(r["child"])
            if ended:
                self.running.remove(r)
                self.finish(r, *ended)
                continue
            if r["reason"]:
                signal_group(r["child"], signal.SIGKILL)
            elif time.monotonic() - r["since"] > wall:
                r["reason"] = "still running after %g s, stopped" % wall
            elif memory.get(r["child"].pid, 0) > limit * 2**20:
                r["reason"] = "used %d MB of memory, more than %d" % (
                    memory[r["child"].pid] >> 20, limit)
            elif os.path.getsize(r["log"]) > OUTPUT_LIMIT:
                r["reason"] = "printed more than %d bytes" % OUTPUT_LIMIT

    def stop_children(self):
        """Ends what still runs. These chunks do not count and will run again."""
        for r in self.running:
            signal_group(r["child"], signal.SIGTERM)
        until = time.monotonic() + 3
        lost = 0.0
        for r in self.running:
            ended = reap(r["child"])
            while not ended and time.monotonic() < until:
                time.sleep(0.02)
                ended = reap(r["child"])
            if not ended:
                signal_group(r["child"], signal.SIGKILL)
                ended = reap(r["child"], block=True)
            signal_group(r["child"], signal.SIGKILL)  # whatever it started itself
            lost += ended[1]
            os.unlink(r["log"])
        if self.running:
            print("stopped %d running chunks (%.0f CPU seconds lost)" % (len(self.running), lost))
        self.running = []

    def line(self):
        sums = totals(self.state)
        cpu = sum(s["cpu"] for s in sums.values())
        print("%s  %.2f of %g CPU hours, %d chunks, %d failures" % (
            now(), cpu / 3600, self.state["settings"]["cpu_hours"],
            len(self.state["chunks"]), sum(s["failures"] for s in sums.values())), flush=True)

    def run(self):
        def stop(number, _):
            self.stopping = signal.Signals(number).name
        for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            signal.signal(number, stop)
        self.state["sessions"].append({"begin": now(), "end": now(), "jobs": self.jobs})
        self.save()
        said = looked = time.monotonic()
        try:
            while not self.stopping:
                while len(self.running) < self.jobs and not self.stopping:
                    t = self.next_target()
                    if t is None:
                        break
                    self.launch(t)
                if not self.running:
                    break
                time.sleep(0.05)
                look = time.monotonic() - looked > 1
                if look:
                    looked = time.monotonic()
                self.poll(look)
                if time.monotonic() - said > 60:
                    said = time.monotonic()
                    self.line()
        finally:
            self.stop_children()
            self.save()
        if self.stopping:
            print("stopped by %s. The same command goes on." % self.stopping)


# ---------------------------------------------------------------------------------------------
# The summary

def status(state, busy):
    """The words for the summary, and the exit code."""
    sums, want = totals(state), shares(state)
    behind = [t for t in want if sums[t]["cpu"] < want[t]]
    failures = sum(s["failures"] for s in sums.values())
    if busy:
        return "running", FAILED if failures else CLEAN
    if behind and all(given_up(state, t, sums) for t in behind):
        return "ENDED WITH FAILURES, some targets given up", FAILED
    if behind:
        return "STOPPED BEFORE THE END", FAILED if failures else STOPPED
    return ("complete, WITH FAILURES", FAILED) if failures else ("complete, no failure", CLEAN)


def summary(directory, state, busy):
    sums, want = totals(state), shares(state)
    words, code = status(state, busy)
    cpu = sum(s["cpu"] for s in sums.values())
    s = state["settings"]
    out = ["Campaign: %s" % words, ""]
    out += ["| Target | CPU time | Share reached | Cases | Clean chunks | Failures |",
            "|---|---:|---:|---:|---:|---:|"]
    def clock(x):
        return "%d:%02d:%02d" % (x // 3600, x // 60 % 60, x % 60)
    for t, x in sums.items():
        note = " (given up)" if given_up(state, t, sums) else ""
        out.append("| %s | %s | %d %% | %d | %d | %d%s |" % (
            t, clock(x["cpu"]), 100 * x["cpu"] / want[t], x["cases"], x["clean"], x["failures"],
            note))
    out.append("| **all** | %s | %d %% | %d | %d | %d |" % (
        clock(cpu), 100 * cpu / (3600 * s["cpu_hours"]), sum(x["cases"] for x in sums.values()),
        sum(x["clean"] for x in sums.values()), sum(x["failures"] for x in sums.values())))
    out += ["", "* CPU time of clean chunks: %.2f h of %g h. Failed chunks used %.2f h more." % (
        cpu / 3600, s["cpu_hours"], sum(x["failed_cpu"] for x in sums.values()) / 3600)]
    out += ["* Commit: %s%s" % (state["commit"], ", with local changes" if state["dirty"] else ""),
            "* Binary: SHA-256 %s" % state["binary"],
            "* Machine: %s" % state["machine"],
            "* Settings: seed %d, chunks of about %g s, wall limit %g s, memory limit %d MB" % (
                s["seed"], s["chunk_seconds"], s["wall"], s["memory_mb"]),
            "* Sessions: " + "; ".join("%s to %s with %d jobs" % (
                x["begin"], x["end"], x["jobs"]) for x in state["sessions"])]
    failed = [c for c in state["chunks"] if c["verdict"] != "clean"]
    if failed:
        out += ["", "Failures:", ""]
        for c in failed:
            out.append("* %s, chunk %d, %s: %s" % (c["target"], c["number"], c["begin"], c["reason"]))
            out.append("  * replay: `%s`" % c["replay"])
            if c["chunk"] != c["replay"]:
                out.append("  * whole chunk: `%s`" % c["chunk"])
            out.append("  * the same with the binary of the campaign: `cd %s && ./fuzz%s`" % (
                os.path.join(directory, "run"), c["replay"][len("lake exe fuzz"):]))
            out.append("  * output: %s" % os.path.join(directory, c["output"]))
    print("\n".join(out), flush=True)
    return code


# ---------------------------------------------------------------------------------------------

def prepare(args):
    """The state of a new campaign, or of one that goes on. Refuses to mix two campaigns."""
    directory = args.campaign
    binary = os.path.abspath(args.binary or os.path.join(ROOT, ".lake/build/bin/fuzz"))
    if not os.path.isfile(binary):
        refuse("no binary %s" % binary)
    settings = {k: getattr(args, k) for k in SETTINGS}
    found = {"binary": sha256(binary), "commit": git("rev-parse", "HEAD") or "unknown"}
    state = load(directory)
    run = os.path.join(directory, "run")
    if state is not None:
        wrong = [k for k in SETTINGS if state["settings"].get(k) != settings[k]]
        said = ["%s was %s, now %s" % (k, state["settings"].get(k), settings[k]) for k in wrong]
        said += ["%s was %s, now %s" % (k, state[k], found[k]) for k in found if state[k] != found[k]]
        if said:
            refuse("%s holds another campaign:\n  %s\nTake a new directory." % (
                directory, "\n  ".join(said)))
        if sha256(os.path.join(run, "fuzz")) != state["binary"]:
            refuse("%s was changed. Take a new directory." % os.path.join(run, "fuzz"))
        return state
    if set(os.listdir(directory)) - {"lock", "run", "out", "state.json.new"}:
        refuse("%s is not empty and holds no campaign" % directory)
    # The state is written last, so a directory without one was never used.
    shutil.rmtree(run, ignore_errors=True)
    os.makedirs(run)
    os.makedirs(os.path.join(directory, "out"), exist_ok=True)
    shutil.copy(binary, os.path.join(run, "fuzz"))
    if sha256(os.path.join(run, "fuzz")) != found["binary"]:
        refuse("the binary changed while it was copied")
    for f in FIXTURES:
        os.makedirs(os.path.dirname(os.path.join(run, f)), exist_ok=True)
        shutil.copy(os.path.join(ROOT, f), os.path.join(run, f))
    return dict(found, settings=settings, machine=machine(), begin=now(), sessions=[], chunks=[],
                dirty=bool(git("status", "--porcelain", "--untracked-files=no")))


def positive(kind):
    def read(text):
        value = kind(text)
        if not 0 < value < float("inf"):
            raise argparse.ArgumentTypeError("must be above 0")
        return value
    return read


def targets(text):
    names = text.split(",")
    for n in names:
        if n not in TARGETS:
            raise argparse.ArgumentTypeError("no target '%s'" % n)
    if len(set(names)) != len(names):
        raise argparse.ArgumentTypeError("a target is there twice")
    return [t for t in TARGETS if t in names]


def main():
    if sys.argv[1:2] == ["--limit"]:
        return limited(int(sys.argv[2]), sys.argv[4:])
    p = argparse.ArgumentParser(
        prog="scripts/fuzz.sh", allow_abbrev=False,
        description="Exit codes: 0 all done and clean, 1 failures, 2 refused, 3 stopped before the end.")
    what = p.add_mutually_exclusive_group(required=True)
    what.add_argument("--campaign", metavar="DIR", help="start or continue the campaign in DIR")
    what.add_argument("--summary", metavar="DIR", help="print what the campaign in DIR has done")
    p.add_argument("--cpu-hours", type=positive(float), help="CPU time of all clean chunks together")
    p.add_argument("--jobs", type=positive(int), help="chunks at the same time (may change)")
    p.add_argument("--targets", type=targets, default=list(TARGETS), help="default: all")
    p.add_argument("--seed", type=int, default=20261224, help="the seeds of the chunks follow from it")
    p.add_argument("--chunk-seconds", type=positive(float), default=60.0, help="default 60")
    p.add_argument("--wall", type=positive(float), default=900.0,
                   help="seconds after which a chunk has failed, default 900")
    p.add_argument("--memory-mb", type=positive(int), default=1024, help="default 1024")
    p.add_argument("--max-failures", type=positive(int), default=10,
                   help="failed chunks after which a target is given up, default 10")
    p.add_argument("--binary", help="another fuzz executable; nothing is built")
    args = p.parse_args()
    if args.summary:
        directory = os.path.abspath(args.summary)
        state = load(directory) if os.path.isdir(directory) else None
        if state is None:
            refuse("no campaign in %s" % directory)
        held = lock(directory)
        if held:
            held.close()
        return summary(directory, state, held is None)
    if args.cpu_hours is None or args.jobs is None:
        p.error("--campaign needs --cpu-hours and --jobs")
    args.campaign = os.path.abspath(args.campaign)
    os.makedirs(args.campaign, exist_ok=True)
    held = lock(args.campaign)
    if held is None:
        refuse("a campaign is running in %s" % args.campaign)
    state = prepare(args)
    Campaign(args.campaign, state, args.jobs).run()
    return summary(args.campaign, state, False)


if __name__ == "__main__":
    sys.exit(main())

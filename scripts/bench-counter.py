#!/usr/bin/env python3
"""Measure S8 in a fresh Counter process on private Xvfb (Plan §8.3).

Time from immediately before process creation to the driver's first
complete socket upload. Xvfb startup and server scanout are excluded.
Observe the sleeping event thread externally for five seconds, starting
two seconds after launch. Verify settlement and stop margins against the
driver's CLOCK_MONOTONIC timestamps. Sample whole-process RSS once midway.
"""

import os
from pathlib import Path
import subprocess
import sys
import time


def now():
    return time.clock_gettime_ns(time.CLOCK_MONOTONIC)


def switches(proc):
    # /proc/PID/status reports the leader, which runs the display loop.
    # With the thread asleep at both endpoints, each wake followed by a
    # return to sleep adds one voluntary switch. Ignore preemptions and
    # unrelated Lean worker threads.
    status = dict(line.split(":", 1) for line in (proc / "status").read_text().splitlines())
    if status["State"].split()[0] != "S":
        raise RuntimeError("Counter main thread not asleep at sampling boundary")
    return int(status["voluntary_ctxt_switches"])


def resident(proc):
    for line in (proc / "smaps_rollup").read_text().splitlines():
        if line.startswith("Rss:"):
            _, amount, unit = line.split()
            if unit == "kB" and int(amount) > 0:
                return int(amount) * 1024
    raise RuntimeError("missing process RSS")


def measure(bench):
    launch = now()
    with subprocess.Popen([bench, "S8"], stdout=subprocess.PIPE, text=True) as child:
        try:
            proc = Path("/proc") / str(child.pid)
            time.sleep(2)
            begin = now()
            initial = switches(proc)
            time.sleep(2.5)
            rss = resident(proc)
            time.sleep(max(0, 5 - (now() - begin) / 1e9))
            wakes = switches(proc) - initial
            end = now()
            output, _ = child.communicate(timeout=10)
            if child.returncode:
                raise RuntimeError(f"Counter exited with status {child.returncode}")
        finally:
            if child.poll() is None:
                child.kill()
    first, last, stop = map(int, output.strip().split(","))
    if not (launch < first <= last and first + 10**9 <= begin and end < stop and wakes >= 0):
        raise RuntimeError("invalid Counter startup or idle sampling interval")
    # Stats retains only the endpoints. A late upload invalidates the run
    # because we cannot recover an exact count from the total frame count.
    if last >= begin:
        raise RuntimeError("Counter uploaded after settling, cannot certify zero idle frames")
    print(f"S8,{first - launch},0,{wakes},{rss}")


def main():
    if len(sys.argv) == 2:
        script = Path(__file__).resolve()
        wrapper = script.with_name("with-xvfb.sh")
        os.execv(wrapper, [wrapper, sys.executable, "-I", script, "--private", sys.argv[1]])
    if len(sys.argv) != 3 or sys.argv[1] != "--private":
        sys.exit("usage: python3 -I scripts/bench-counter.py PATH_TO_BENCH")
    if os.getenv("LGTK_XVFB") != f"{os.environ['DISPLAY']}:{os.environ['XAUTHORITY']}":
        sys.exit("S8 requires a private Xvfb display")
    measure(Path(sys.argv[2]).resolve(strict=True))


if __name__ == "__main__":
    main()

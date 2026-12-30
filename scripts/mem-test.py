"""Check Plan §7–8 steady RSS and Counter startup. See docs/perf/phase18-memory.md."""

import argparse
import csv
from datetime import datetime, timezone
from decimal import Decimal
import json
import os
from pathlib import Path
import platform
import runpy
from select import select
import shutil
from statistics import median
import subprocess
import sys
import tempfile

WARMUP = 400
FRAMES = 10000
STARTS = 10
MIB = 1 << 20
BUILD = Path(".lake/build")
BENCH = BUILD / "bin/bench"
HERE = Path(__file__).resolve().parent
runner = runpy.run_path(str(HERE / "bench.py"))
resident = runpy.run_path(str(HERE / "bench-counter.py"))["resident"]

# A test-only root keeps stdin and the acknowledgement protocol outside Bench.
ROOT = r'''import Tests.Bench.Images
import Tests.Bench.Motion

def main (args : List String) : IO Unit := do
  let [scene, count] := args | throw (.userError "expected scene and count")
  let some frames := count.toNat? | throw (.userError "invalid frame count")
  let input ← IO.getStdin
  let output ← IO.getStdout
  let boundary := fun (i : Nat) => do
    output.putStrLn (toString i)
    output.flush
    unless (← input.getLine) == "\n" do throw (.userError "missing frame acknowledgement")
  match scene with
  | "S3" => Tests.Bench.Images.memory frames boundary
  | "S6" => Tests.Bench.Motion.memory frames boundary
  | _ => throw (.userError "expected S3 or S6")
'''


def build(directory):
    subprocess.run(["lake", "build", "bench", "LeanGtk:static"], check=True)
    source = directory / "MemProbe.lean"
    source.write_text(ROOT)
    binary = directory / "mem-probe"
    subprocess.run(["lake", "env", "lean", "-c", source.with_suffix(".c"), source], check=True)
    objects = BUILD / "ir/Tests/Bench"
    subprocess.run(["lake", "env", "leanc", "-O3", "-o", binary, source.with_suffix(".c"),
                    objects / "Images.c.o.export", objects / "Motion.c.o.export", objects / "Wire.c.o.export",
                    BUILD / "lib/liblean_x2dgtk_LeanGtk.a"], check=True)
    return binary


def spread(samples):
    if len(samples) != FRAMES or min(samples) <= 0:
        raise ValueError("missing or invalid RSS observations")
    return max(samples) - min(samples)


def collect(probe, scene, writer):
    total = WARMUP + FRAMES
    samples = []
    with subprocess.Popen([probe, scene, str(total)], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as child:
        try:
            proc = Path("/proc") / str(child.pid)
            for i in range(1, total + 1):
                if not select([child.stdout], [], [], 30)[0]:
                    raise TimeoutError(f"{scene} frame {i} timed out")
                if child.stdout.readline(32) != f"{i}\n".encode():
                    raise ValueError(f"missing or unexpected {scene} frame {i}")
                rss = resident(proc)
                writer.writerow([scene, i, int(i > WARMUP), rss])
                if i > WARMUP:
                    samples.append(rss)
                child.stdin.write(b"\n")
                child.stdin.flush()
            extra, _ = child.communicate(timeout=30)
            if child.returncode or extra:
                raise ValueError(f"{scene} invalid completion, exit {child.returncode}")
        finally:
            if child.poll() is None:
                child.kill()
    delta = spread(samples)
    print(f"{scene} {len(samples)} frames, min {min(samples)}, max {max(samples)}, "
          f"spread {delta} bytes", flush=True)
    return delta <= MIB


def counter(path):
    times, memory, idle = [], [], []
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["start", "elapsed_ns", "idle_frames", "idle_wakes", "rss_bytes"])
        for i in range(1, STARTS + 1):
            data = subprocess.check_output([sys.executable, "-I", HERE / "bench-counter.py", BENCH],
                                           text=True, timeout=40)
            row, = runner["parse"]("S8", 1, data)
            writer.writerow([i, *row[1:]])
            stream.flush()
            elapsed, frames, wakes, rss = map(int, row[1:])
            times.append(Decimal(elapsed) / 1000000)
            memory.append(Decimal(rss) / MIB)
            idle.append(frames + wakes)
    for unit, values in [("ms", times), ("MiB", memory)]:
        print(f"S8 {len(times)} starts, median [95% interval] {runner['interval'](values)} {unit}")
    print(f"S8 total idle frames plus wakes {sum(idle)}")
    return median(times) <= 100 and median(memory) <= 40 and not any(idle)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(".lake/mem-test"), help="new run directory")
    args = parser.parse_args()
    if not Path("/proc/self/smaps_rollup").is_file() or not shutil.which("xvfb-run"):
        raise RuntimeError("requires Linux smaps_rollup and xvfb-run")
    args.out.mkdir(parents=True, exist_ok=False)
    BUILD.parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=".lake") as tmp:
        probe = build(Path(tmp))
        manifest = {
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
            "machine": platform.platform(), "cpus": os.cpu_count(),
            "toolchain": Path("lean-toolchain").read_text().strip(),
            "started": datetime.now(timezone.utc).isoformat(), "load": os.getloadavg(),
            "warmup": WARMUP, "frames": FRAMES, "starts": STARTS,
            "bench": runner["digest"](BENCH), "probe": runner["digest"](probe),
            "collector": runner["digest"](Path(__file__)),
        }
        (args.out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        with (args.out / "rss.csv").open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(["scene", "frame", "counted", "rss_bytes"])
            results = {s: collect(probe, s, writer) for s in ("S3", "S6")}
        results["S8"] = counter(args.out / "counter.csv")
        for scene, ok in results.items():
            print(scene, "PASS" if ok else "FAIL")
        return int(not all(results.values()))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError, ValueError, csv.Error, subprocess.SubprocessError) as exc:
        print(f"mem-test: {exc}", file=sys.stderr)
        sys.exit(2)

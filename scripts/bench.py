"""Collect interleaved scenes for Plan §8.1–3. See docs/perf/protocol.md.

scripts/bench.sh --smoke
scripts/bench.sh --out .lake/april --frames S7=4
scripts/bench.sh --out .lake/april --frames S7=4 --resume --profiles profiles.md
scripts/bench.sh --reference bin/base --candidate bin/trial --out .lake/comparison
scripts/perf-gate.sh --pairs .lake/comparison/pairs.csv

Repeat all measurement options when resuming. A checkpoint contains both arms
or neither. An interruption during the second arm therefore repeats the pair.
"""

import argparse
import csv
import hashlib
import io
import json
import os
import platform
import re
import shlex
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path
from statistics import median

DEFAULTS = {"S1": 1, "S1.4k": 1, "S2": 20, "S3": 20, "S4": 20,
            "S5": 20, "S6": 40, "S7": 2, "S9": 5, "S1.bgrx": 1, "S1.4k.bgrx": 1,
            "S3.bgrx": 20, "S4.bgrx": 20, "S6.bgrx": 40,
            "S10.move": 20, "S10.scale2": 20, "S10.pinch": 20, "S10.bgra": 20,
            "S10.scroll": 20}
COUNTER = Path(__file__).with_name("bench-counter.py")
BASELINE = Path("docs/perf/baseline.md")
MS = Decimal(1000000)


def options():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--smoke", action="store_true", help="one short round, no baseline or intervals")
    parser.add_argument("--rounds", type=int, help="complete rounds, minimum and default 10")
    parser.add_argument("--frames", action="append", default=[], metavar="SCENE=N",
                        help=f"override frames per round (seconds for S9), repeatable. Defaults: {DEFAULTS}")
    parser.add_argument("--reference", type=Path, help="prebuilt binary instead of lake build bench")
    parser.add_argument("--candidate", type=Path, help="second prebuilt binary from the same commit")
    parser.add_argument("--out", type=Path, help="run directory, default .lake/bench/<mode>")
    parser.add_argument("--resume", action="store_true", help="reuse complete scene checkpoints")
    parser.add_argument("--report", type=Path, help="override the full single-arm report destination")
    parser.add_argument("--profiles", type=Path, help="append separately collected Markdown profiles")
    args = parser.parse_args()
    if args.smoke and (args.rounds is not None or args.profiles):
        parser.error("smoke uses one round without profiles")
    if args.report and (args.smoke or args.candidate):
        parser.error("--report applies only to a full single-arm run")
    args.rounds = 1 if args.smoke else (10 if args.rounds is None else args.rounds)
    if not args.smoke and args.rounds < 10:
        parser.error("at least ten rounds required")
    frames = {s: (2 if s == "S7" else 1) for s in DEFAULTS} if args.smoke else DEFAULTS.copy()
    for assignment in args.frames:
        name, _, value = assignment.partition("=")
        if name not in frames or not re.fullmatch("[1-9][0-9]*", value):
            parser.error(f"invalid frame selection {assignment}")
        frames[name] = int(value)
    if frames["S7"] % 2:
        parser.error("S7 needs an even count for both resize directions")
    args.frames = frames
    args.mode = ("paired" if args.candidate else "baseline") if not args.smoke else "smoke"
    args.out = args.out or Path(".lake/bench") / args.mode
    args.report = args.report or (BASELINE if args.mode == "baseline" else args.out / (args.mode + ".md"))
    return args


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as stream:
        stream.write(text)
    os.replace(stream.name, path)


def decimal(value):
    return format(value, "f")


def parse(scene, count, output):
    """Validate complete frame sequences, including on restart."""
    if not isinstance(output, str):
        raise ValueError(f"{scene} invalid checkpoint content")
    rows = list(csv.reader(io.StringIO(output), strict=True))
    if len(rows) != count:
        raise ValueError(f"{scene} expected {count} rows, got {len(rows)}")
    for i, row in enumerate(rows, 1):
        if (len(row) != (5 if scene in ("S8", "S9") else 4) or row[0] != scene or
                not all(re.fullmatch("[0-9]+", x) for x in row[1:])):
            raise ValueError(f"{scene} malformed row {i}: {row}")
        if scene == "S8":
            if int(row[1]) == 0 or int(row[-1]) == 0:
                raise ValueError("Counter needs positive launch time and RSS")
        elif scene == "S9":
            if int(row[1]) != i or int(row[2]) == 0 or row[3:] != ["433844864", "192000"]:
                raise ValueError(f"S9 invalid sample or unexpected audio checksum/length {row}")
        elif int(row[1]) != i or int(row[2]) == 0 or (scene not in ("S3", "S3.bgrx") and int(row[3]) != 0):
            raise ValueError(f"{scene} invalid sample {row}")
    return rows


def p95(samples):
    return sorted(samples)[(95 * len(samples) - 1) // 100]


def summarize(scene, rows):
    if scene == "S8":
        elapsed, idle, wakes, rss = map(Decimal, rows[0][1:])
        return {"S8.ms": elapsed / MS, "idle.frames": idle, "idle.wakes": wakes,
                "memory.MiB": rss / (1024 * 1024)}
    ns = [Decimal(row[2]) for row in rows]
    if scene == "S9":
        return {"S9.cpu.pct": median(ns) * 100 / 1000000000}
    base = scene.removesuffix(".bgrx")
    if base == "S6":
        return {scene + ".fps": Decimal(len(ns) * 1000000000) / sum(ns)}
    if base in ("S2", "S4", "S5") or base.startswith("S10."):
        return {scene + ".p95.ms": p95(ns) / MS}
    metrics = {scene + ".ms": median(ns) / MS}
    if base == "S3":
        metrics[scene + ".jitter.p95.ms"] = p95([Decimal(row[3]) for row in rows]) / MS
    return metrics


def collect(args, arms, number, scene):
    path = args.out / f"round-{number:03}-{scene}.json"
    order = list(arms) if number % 2 else list(reversed(arms))
    count = args.frames.get(scene, 1)
    if path.exists():
        saved = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(saved, dict) or list(saved) != order:
            raise ValueError(f"unexpected arm order in {path}")
    else:
        saved = {}
        for arm in order:
            command = (["python3", "-I", str(COUNTER), str(arms[arm])] if scene == "S8"
                       else [str(arms[arm]), "S9-control" if scene == "S9" else scene, str(count)])
            print(f"round {number}/{args.rounds} {arm} {scene}", file=sys.stderr, flush=True)
            data = subprocess.check_output(command, text=True)
            parse(scene, count, data)
            saved[arm] = data
        write(path, json.dumps(saved) + "\n")
    return {arm: parse(scene, count, saved[arm]) for arm in order}


def interval(values):
    """Exact central sign interval for the population median."""
    n = len(values)
    if n == 1:
        return decimal(values[0])
    k, tail, term = 0, 0, 1
    while 40 * (tail + term) <= 2 ** n:
        tail += term
        term = term * (n - k) // (k + 1)
        k += 1
    ordered = sorted(values)
    return f"{median(values):.6f} [{ordered[k-1]:.6f}, {ordered[-k]:.6f}]"


def save_csv(path, rows):
    stream = io.StringIO()
    csv.writer(stream, lineterminator="\n").writerows(rows)
    write(path, stream.getvalue())


def report(args, manifest, values):
    arms = list(values)
    title = {"paired": "Paired comparison", "baseline": "Performance baseline",
             "smoke": "Smoke run — single observations only"}[args.mode]
    protocol = os.path.relpath("docs/perf/protocol.md", args.report.parent)
    lines = ["# " + title, "", f"Commit `{manifest['commit']}` on {manifest['machine']}.",
             f"Toolchain `{manifest['toolchain']}`. Logical CPUs {manifest['cpus']}.",
             f"Collection started at {manifest['started']}.",
             "", "## Collection", "", f"Command `{manifest['command']}`.", "",
             f"Measured {args.rounds} round{'s' if args.rounds != 1 else ''}." +
             (" Each round rotates the first scene by one." if args.rounds > 1 else "") +
             (" Paired runs reverse the arm order on even rounds." if args.candidate else ""),
             "Frame counts per round (seconds for S9) " + ", ".join(f"{s} × {n}" for s, n in args.frames.items()) +
             ". Counter runs once per arm and round under private Xvfb.", "",
             f"Raw observations and execution order are in `{args.out / 'raw.csv'}`. "
             f"The run manifest is `{args.out / 'manifest.json'}`.", ""]
    for arm, data in manifest["arms"].items():
        executable = os.path.relpath(data["path"])
        lines.append(f"- {arm.capitalize()} `{executable}`, SHA-256 `{data['sha256']}`")
    lines += ["", "## Measurements", "",
              "S2, S3 jitter, S4, S5 and S10 use nearest-rank p95 per round. S6 divides frames by "
              "total measured seconds. Other multi-frame times use the within-round median. "
              "S3, S4 and S10 each discard one changed frame after setup. S1 uses cold frames. "
              "S1–S7 and S10 time CPU presentation preparation, S10.bgra with the "
              "conversion for macOS. S8 observes Counter on X11. "
              "S9.cpu.pct estimates the percentage of one core from the median elapsed render "
              "time per second of offline audio after one warm-up second. Each second mixes "
              "eight looping mono 44.1 kHz voices to stereo 48 kHz.", ""]
    if not args.smoke:
        lines += ["Each cell gives the median across rounds and a central 95% interval "
                  f"using binomial order statistics. See [the protocol]({protocol}).", ""]
    lines += ["| Metric | " + " | ".join(arms) + " |", "|---|" + "---:|" * len(arms)]
    for metric in values["reference"]:
        cells = [interval(values[arm][metric]) for arm in arms]
        lines.append(f"| {metric} | " + " | ".join(cells) + " |")
    if not args.smoke:
        lines += [""]
        for arm in arms:
            frames = max(values[arm]["idle.frames"])
            wakes = max(values[arm]["idle.wakes"])
            lines.append(f"Maximum idle activity for {arm} over a five-second sample "
                         f"was {frames} frames and {wakes} wake-ups.")
        lines += ["", "## Profiles", ""]
        if args.profiles:
            lines.append(args.profiles.read_text(encoding="utf-8").strip())
        else:
            lines.append("Profiles pending separate all-thread sampling. Re-run with "
                         "`--resume --profiles FILE` to include them without repeating timings.")
    write(args.report, "\n".join(lines) + "\n")


def main():
    args = options()
    if not args.reference:
        args.reference = Path(".lake/build/bin/bench")
        if not args.resume:
            subprocess.run(["lake", "build", "bench"], check=True)
    arms = {"reference": args.reference.resolve()}
    if args.candidate:
        arms["candidate"] = args.candidate.resolve()
    config = {
        "mode": args.mode, "rounds": args.rounds, "frames": args.frames,
        "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "machine": platform.platform(), "cpus": os.cpu_count(),
        "toolchain": Path("lean-toolchain").read_text().strip(),
        "arms": {arm: {"path": str(path), "sha256": digest(path)} for arm, path in arms.items()},
        "counter": digest(COUNTER), "runner": digest(Path(__file__)),
    }
    path = args.out / "manifest.json"
    if args.resume:
        manifest = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(manifest, dict) or not {"command", "started"} <= manifest.keys():
            raise ValueError("invalid checkpoint manifest")
        if any(manifest.get(k) != v for k, v in config.items()):
            raise ValueError("run configuration, revision, machine or binary changed")
    else:
        args.out.mkdir(parents=True, exist_ok=True)
        if any(args.out.iterdir()):
            raise ValueError(f"{args.out} is not empty. Use --resume or choose a new --out")
        manifest = dict(config, command=shlex.join(["scripts/bench.sh", *sys.argv[1:]]),
                        started=datetime.now(timezone.utc).isoformat())
        write(path, json.dumps(manifest, indent=2) + "\n")
    raw = [["round", "arm", "scene", "index", "elapsed_ns", "jitter_ns",
            "idle_frames", "idle_wakes", "rss_bytes"]]
    values = {arm: {} for arm in arms}
    scenes = [s for s in DEFAULTS if s != "S9"] + ["S8", "S9"]
    for i in range(args.rounds):
        offset = i % len(scenes)
        for scene in scenes[offset:] + scenes[:offset]:
            for arm, rows in collect(args, arms, i + 1, scene).items():
                for row in rows:
                    if scene == "S8":
                        fields = [1, row[1], 0, *row[2:]]
                    elif scene == "S9":
                        fields = [row[1], row[2], 0, "", "", ""]
                    else:
                        fields = [*row[1:], "", "", ""]
                    raw.append([i + 1, arm, scene, *fields])
                for metric, value in summarize(scene, rows).items():
                    values[arm].setdefault(metric, []).append(value)
    save_csv(args.out / "raw.csv", raw)
    summaries = [["metric", "round", *arms]]
    for metric in values["reference"]:
        for i in range(args.rounds):
            summaries.append([metric, i + 1, *(decimal(values[a][metric][i]) for a in arms)])
    save_csv(args.out / ("pairs.csv" if args.mode == "paired" else "rounds.csv"), summaries)
    report(args, manifest, values)
    print(f"{args.mode} complete: {args.report}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, csv.Error, subprocess.CalledProcessError) as exc:
        sys.exit(f"bench: {exc}")

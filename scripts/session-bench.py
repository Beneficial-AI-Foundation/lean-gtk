"""Time isolated placement, keyed updates and host batches. Run from the repository root."""
import csv
import hashlib
import os
from pathlib import Path
import runpy
import shlex
from statistics import median
import subprocess
import sys
import time

SCENES = {"placement": 1000, "snapshot": 40, "motion": 1500}
BINARY = Path(".lake/session-probe")
ARMS = ("ref", "fast")


def build():
    subprocess.run(["lake", "build", "LeanGtk:static", "Tests.Tree.UpdateSession:c.o.export",
                    "Tests.Kit.Suite:c.o.export"], check=True)
    subprocess.run(["lake", "env", "lean", "-c", f"{BINARY}.c", "scripts/session-probe.lean"],
                   check=True)
    subprocess.run(["lake", "env", "leanc", "-O3", "-o", BINARY, f"{BINARY}.c",
                    ".lake/build/ir/Tests/Tree/UpdateSession.c.o.export",
                    ".lake/build/ir/Tests/Kit/Suite.c.o.export",
                    ".lake/build/lib/liblean_x2dgtk_LeanGtk.a"], check=True)


def pair(scene, rounds, order):
    while True:
        while os.getloadavg()[0] > 2.5:
            time.sleep(10)
        samples = {}
        for arm in order:
            value = int(subprocess.check_output([BINARY, scene, arm, str(rounds)]))
            if value <= 0:
                raise ValueError("invalid timing")
            samples[arm] = value / 1_000_000
        if os.getloadavg()[0] <= 4:
            return [samples[a] for a in ARMS]


def main(path):
    build()
    interval = runpy.run_path("scripts/bench.py")["interval"]
    sample = runpy.run_path("scripts/profile_agg.py")["sample"]
    path.mkdir(parents=True, exist_ok=True)
    scenes = list(SCENES)
    rows = []
    for i in range(20):
        for j in range(len(scenes)):
            scene = scenes[(i+j) % len(scenes)]
            values = pair(scene, SCENES[scene], ARMS if i % 2 == 0 else ARMS[::-1])
            rows.append([scene, i+1, *values])
    with (path / "sessions.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["scene", "round", "reference_ms", "candidate_ms"])
        writer.writerows(rows)
    for scene in scenes:
        ref, fast = zip(*(r[2:] for r in rows if r[0] == scene))
        delta = (median(fast) / median(ref) - 1) * 100
        print(f"| {scene} | {SCENES[scene]} | {interval(ref)} | {interval(fast)} | {delta:+.2f}% |")
    with BINARY.open("rb") as f:
        sha = hashlib.file_digest(f, "sha256").hexdigest()
    lines = ["# Session profiles", "", f"Both arms use SHA-256 `{sha}`.", ""]
    for scene in scenes:
        for arm in ARMS:
            count = SCENES[scene] * ({"placement": 2000, "motion": 30, "snapshot": 10}[scene] if arm == "fast" else 3)
            argv = ["gdb", "-nx", "-q", "-iex", "set auto-load off", "-iex",
                    "set debuginfod enabled off", "--interpreter=mi2", "--args",
                    str(BINARY), scene, arm, str(count)]
            profile = sample(argv, 5, 32)
            lines.extend([f"## {scene} {arm}", "", f"`{shlex.join(argv)}`", "",
                          profile.markdown(8), ""])
    (path / "sessions-profiles.md").write_text("\n".join(lines))


if __name__ == "__main__":
    main(Path(sys.argv[1]))

#!/usr/bin/env bash
# Optional local comparison of paired observations (Plan.md §8.1–§8.3).
# Reading a CSV never builds, starts or links either arm.
set -euo pipefail
exec python3 -I - "$@" <<'PY'
import argparse
import csv
import io
import re
import sys
from fractions import Fraction
from statistics import median

METRICS = (
    "S1.ms", "S1.4k.ms", "S2.p95.ms", "S3.ms", "S3.jitter.p95.ms",
    "S4.p95.ms", "S5.p95.ms", "S6.fps", "S7.ms", "S8.ms",
    "idle.frames", "idle.wakes", "memory.MiB", "S9.cpu.pct",
    "S1.bgrx.ms", "S1.4k.bgrx.ms", "S3.bgrx.ms", "S3.bgrx.jitter.p95.ms",
    "S4.bgrx.p95.ms", "S6.bgrx.fps",
    "S10.move.p95.ms", "S10.scale2.p95.ms", "S10.pinch.p95.ms", "S10.bgra.p95.ms",
    "S10.scroll.p95.ms",
)
BGRX = tuple(name for name in METRICS if ".bgrx" in name)
PAGE = tuple(name for name in METRICS if name.startswith("S10."))
IDLE = {"idle.frames", "idle.wakes"}
HEADER = ["metric", "round", "reference", "candidate"]


def read_pairs(stream):
    rows = csv.reader(stream, strict=True)
    if next(rows, None) != HEADER:
        raise ValueError("expected " + ",".join(HEADER))
    pairs = {name: {} for name in METRICS}
    for row in rows:
        if len(row) != 4:
            raise ValueError(f"line {rows.line_num}: expected four fields")
        name, number, a, b = row
        if name not in pairs or not re.fullmatch(r"[1-9][0-9]*", number):
            raise ValueError(f"line {rows.line_num}: unknown metric or invalid round")
        i = int(number)
        if i in pairs[name]:
            raise ValueError(f"line {rows.line_num}: duplicate {name} round {i}")
        if not all(re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", v) for v in (a, b)):
            raise ValueError(f"line {rows.line_num}: expected nonnegative decimals")
        values = Fraction(a), Fraction(b)
        if name in IDLE and any(v.denominator != 1 for v in values):
            raise ValueError(f"line {rows.line_num}: fractional idle count")
        if name not in IDLE | {"S3.jitter.p95.ms", "S3.bgrx.jitter.p95.ms"} and min(values) == 0:
            raise ValueError(f"line {rows.line_num}: expected positive measurements")
        pairs[name][i] = values
    # Historical CSVs predate sound. Once present S9 must cover every round.
    if not pairs["S9.cpu.pct"]:
        del pairs["S9.cpu.pct"]
    # The plain scroll came after the other scenes of the moved page.
    if not pairs["S10.scroll.p95.ms"]:
        del pairs["S10.scroll.p95.ms"]
    # Likewise for the scenes in the window format of X11 and for the moved page.
    for group in (BGRX, PAGE):
        if not any(pairs.get(name) for name in group):
            for name in group:
                pairs.pop(name, None)
    n = len(pairs[METRICS[0]])
    if n < 10:
        raise ValueError("need at least ten complete paired rounds")
    for name, rounds in pairs.items():
        if rounds.keys() != set(range(1, n + 1)):
            raise ValueError(f"{name}: expected one pair for every round 1..{n}")
    return pairs


def rank(n):
    # Largest k with 2 * Pr[Binomial(n, 1/2) < k] <= 0.05.
    tail, term, k = 0, 1, 0
    while 40 * (tail + term) <= 2 ** n:
        tail += term
        term = term * (n - k) // (k + 1)
        k += 1
    return k


def compare(pairs, output):
    n = len(pairs[METRICS[0]])
    k = rank(n)

    def show(values):
        ordered = sorted(values)
        low, high = ordered[k - 1], ordered[-k]
        return f"{float(median(ordered)):.6g} [{float(low):.6g}, {float(high):.6g}]"

    print(f"{n} pairs | median [95% interval] | positive change means slower or worse", file=output)
    if "S9.cpu.pct" not in pairs:
        print("Legacy CSV omits S9. Sound performance was not checked.", file=output)
    print("metric | reference | candidate | regression | result", file=output)
    failed = False
    for name, rounds in pairs.items():
        a, b = zip(*rounds.values())
        base, trial = median(a), median(b)
        loss = base - trial if name.endswith(".fps") else trial - base
        bad = 100 * loss > 2 * base
        change = f"{float(100 * loss / base):+.6g}%" if base else ("increase" if trial else "0%")
        result = "REGRESSION" if bad else "ok"
        if name in IDLE and any(b):
            bad, result = True, "NONZERO IDLE"
        print(f"{name} | {show(a)} | {show(b)} | {change} | {result}", file=output)
        failed |= bad
    return int(failed)


def self_test():
    def sample(overrides=None):
        data = [",".join(HEADER)]
        for name in METRICS:
            for i in range(1, 11):
                value = "0" if name in IDLE else "100"
                a, b = (overrides or {}).get(name, (value, value))
                data.append(f"{name},{i},{a},{b}")
        return "\n".join(data) + "\n"

    for overrides, expected in [
        ({"S1.ms": ("100", "102"), "S6.fps": ("100", "98")}, 0),
        ({"S1.ms": ("100", "102.0001")}, 1),
        ({"S6.fps": ("100", "97.9999")}, 1),
        ({"S10.bgra.p95.ms": ("100", "102")}, 0),
        ({"S10.move.p95.ms": ("100", "102.0001")}, 1),
        ({"S10.scroll.p95.ms": ("100", "102.0001")}, 1),
        ({"S9.cpu.pct": ("0.7", "0.714")}, 0),
        ({"S9.cpu.pct": ("0.7", "0.7141")}, 1),
        ({"S3.jitter.p95.ms": ("0", "0.1")}, 1),
    ]:
        if compare(read_pairs(io.StringIO(sample(overrides))), io.StringIO()) != expected:
            raise ValueError(f"unexpected decision for {overrides}")
    raw = sample()
    legacy = re.sub(r"^S9[.]cpu[.]pct,.*\n", "", raw, flags=re.M)
    report = io.StringIO()
    if compare(read_pairs(io.StringIO(legacy)), report) or "Legacy" not in report.getvalue():
        raise ValueError("legacy CSV check failed")
    for prefix, group in ((r"S10[.]", PAGE), (r"[^,\n]*[.]bgrx[.]", BGRX)):
        older = read_pairs(io.StringIO(re.sub(rf"^{prefix}.*\n", "", raw, flags=re.M)))
        if older.keys() != set(METRICS) - set(group):
            raise ValueError("a CSV without " + group[0] + " is not read as an older one")
    older = read_pairs(io.StringIO(re.sub(r"^S10[.]scroll[.].*\n", "", raw, flags=re.M)))
    if older.keys() != set(METRICS) - {"S10.scroll.p95.ms"}:
        raise ValueError("a CSV without S10.scroll is not read as an older one")
    noisy = raw.replace("idle.wakes,1,0,0", "idle.wakes,1,0,1")
    if rank(10) != 2 or not compare(read_pairs(io.StringIO(noisy)), io.StringIO()):
        raise ValueError("interval or idle check failed")
    for invalid in (raw.replace("S9.cpu.pct,1,100,100\n", ""),
                    raw.replace("S9.cpu.pct,1,100,100", "S9.cpu.pct,1,100,0"),
                    raw + "S1.ms,1,1,1\n", raw.replace("S10.pinch.p95.ms,1,100,100\n", ""),
                    raw.replace("S10.scroll.p95.ms,1,100,100\n", ""),
                    raw.replace("S2.p95.ms,1,100,100\n", ""),
                    raw.replace("100", "NaN", 1), raw.replace("S1.ms,10,100,100\n", "")):
        try:
            read_pairs(io.StringIO(invalid))
        except ValueError:
            continue
        raise ValueError("malformed data passed validation")
    print("perf-gate: self-test passed")


parser = argparse.ArgumentParser(description="Check paired local measurements against Plan.md §8.")
group = parser.add_mutually_exclusive_group(required=True)
group.add_argument("--self-test", action="store_true", help="exercise synthetic inputs only")
group.add_argument("--pairs", metavar="CSV", help="complete paired CSV, see docs/perf/protocol.md")
args = parser.parse_args()
try:
    if args.self_test:
        self_test()
    else:
        with open(args.pairs, encoding="utf-8", newline="") as stream:
            sys.exit(compare(read_pairs(stream), sys.stdout))
except (OSError, ValueError, OverflowError, csv.Error) as exc:
    parser.error(str(exc))
PY

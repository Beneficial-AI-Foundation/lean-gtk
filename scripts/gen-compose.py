#!/usr/bin/env python3
"""Regenerate the Compose table offline or re-extract the pinned source subset."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "assets/compose"
OUTPUT = ROOT / "LeanGtk/Event/Compose.lean"
SOURCE_SHA = "cba1921a6b927218a9d4c2888454ec4970ce976842ba7a6a1dc018220bf55ac0"
KEYSYM_SHA = "4ba0724695c817a08b4ea3a79c5e8a52e0798cc8d5906281b10f89dc6225208d"
START = "-- BEGIN generated Compose table"
END = "-- END generated Compose table"


def checked(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch for {path}")
    return raw.decode("utf-8")


def parse(text):
    header = checked(ROOT / "assets/x11/keysymdef.h", KEYSYM_SHA)
    symbols = {name: int(value, 16) for name, value in re.findall(
        r"^#define XK_(\w+)\s+(0x[0-9a-fA-F]+)", header, re.M)}
    rows = {}
    lines = []
    for line in text.splitlines():
        if not line.startswith("<"):
            continue
        lhs, _, rhs = line.partition(":")
        names = re.findall(r"<(\w+)>", lhs)
        keys = [symbols.get(n, -1) for n in names]
        if len(keys) == 3 and names[0] == "Multi_key" and all(32 <= k <= 126 for k in keys[1:]):
            first, last = keys[1:]
        elif len(keys) == 2 and names[0].startswith("dead_") and keys[0] >= 0xfe50:
            first, last = keys
            if last == first:
                last = 0
            elif not 32 <= last <= 126:
                continue
        else:
            continue
        if re.sub(r"<\w+>", "", lhs).strip():
            raise SystemExit(f"unexpected modifiers: {line}")
        value, _ = json.JSONDecoder().raw_decode(rhs.lstrip())
        if not isinstance(value, str) or not value or any(ord(c) < 32 for c in value):
            raise SystemExit(f"invalid commit: {line}")
        index = first * 128 + last
        if index in rows:
            raise SystemExit(f"duplicate symbol sequence: {line}")
        rows[index] = value
        lines.append(lhs.strip().replace("\t", " ") + " : " + json.dumps(value, ensure_ascii=False))
    return rows, "\n".join(lines) + "\n"


def table(rows):
    def array(name, ty, items):
        result, parts = [], []
        for i in range(0, len(items), 40):
            part = items[i:i+40]
            parts.append(f"{name}{i}")
            result.append(f"private def {name}{i} : Array {ty} :=\n  #[" + ",\n    ".join(
                ",".join(part[j:j+4]) for j in range(0, len(part), 4)
            ) + "]")
        result.append(f"private def {name} : Array {ty} :=\n  " + " ++\n  ".join(parts))
        return "\n".join(result)
    prefixes = sorted({i // 128 for i in rows})
    entries = [f"({i},{json.dumps(rows[i], ensure_ascii=False)})" for i in sorted(rows)]
    return (START + "\n" + array("leaders", "Nat", list(map(str, prefixes))) +
            "\n\n" + array("results", "(Nat × String)", entries) + "\n" + END)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="extract the subset from pinned libX11 Compose.pre")
    parser.add_argument("--check", action="store_true", help="fail on stale output without writing")
    args = parser.parse_args()
    pins = {name: sha for sha, name in (line.split() for line in
            (DATA / "SHA256SUMS").read_text(encoding="utf-8").splitlines())}
    checked(DATA / "COPYING", pins["COPYING"])
    if args.source:
        _, subset = parse(checked(args.source, SOURCE_SHA))
        if hashlib.sha256(subset.encode()).hexdigest() != pins["Compose"]:
            raise SystemExit("subset differs from pinned Compose")
        if not args.check:
            (DATA / "Compose").write_bytes(subset.encode())
    content = checked(DATA / "Compose", pins["Compose"])
    rows, normalized = parse(content)
    if content != normalized:
        raise SystemExit("unexpected rows in pinned Compose")
    text = OUTPUT.read_text(encoding="utf-8")
    if text.count(START) != 1 or text.count(END) != 1:
        raise SystemExit("missing or duplicate table delimiters")
    generated = text[:text.index(START)] + table(rows) + text[text.index(END)+len(END):]
    if args.check:
        if generated != text:
            raise SystemExit("stale Compose table: run python3 -I scripts/gen-compose.py")
    else:
        OUTPUT.write_bytes(generated.encode())
    print(f"Compose: {len(rows)} pinned sequences")


if __name__ == "__main__":
    main()

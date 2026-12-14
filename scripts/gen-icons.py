#!/usr/bin/env python3
"""Generate typed Lean paths from the pinned Lucide SVG subset offline."""
import argparse
import hashlib
import math
from pathlib import Path
import re
import tarfile
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
ICONS = ROOT / "assets/icons"
OUTPUT = ROOT / "LeanGtk/Style/Symbols.lean"
REV = "7961637f99e08acb2077d3c1565582f0aec8cd5e"
ARCHIVE_SHA256 = "e566dbd0c203a4135baabfcc6dcf36bd595cbecc82dec251132e9adac3ff9c32"
TOKEN = re.compile(r"[a-zA-Z]|[+-]?(?:\d*\.\d+|\d+)")
SVG = "{http://www.w3.org/2000/svg}"


def check(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch: {name}")
    return data


def inputs(archive):
    entries = []
    for line in (ICONS / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        if not re.fullmatch(r"LICENSE|[a-z0-9-]+\.svg", name):
            raise ValueError(name)
        entries.append((digest, name))
    if archive:
        check(archive.read_bytes(), ARCHIVE_SHA256, archive)
        with tarfile.open(archive) as src:
            for digest, name in entries:
                path = name if name == "LICENSE" else "icons/" + name
                item = src.getmember(f"lucide-{REV}/{path}")
                if not item.isfile():
                    raise ValueError(path)
                data = check(src.extractfile(item).read(), digest, name)
                (ICONS / name).write_bytes(data)
    for digest, name in entries:
        data = check((ICONS / name).read_bytes(), digest, name)
        if name != "LICENSE":
            yield name[:-4], data


def point(p):
    # Store coordinates to 1/10000 of a viewBox unit, all arithmetic at runtime is exact.
    return f"(pt {round(p.real * 10000)} {round(p.imag * 10000)})"


def cubic(a, b, p):
    return f".cubicTo {point(a)} {point(b)} {point(p)}"


def arc(a, b, rx, ry, rotation, large, sweep):
    """SVG endpoint-to-center conversion for axis-aligned elliptical arcs.
    Use a cubic per quadrant or smaller, preserving the exact end point.
    """
    if rotation or min(rx, ry) <= 0 or large not in (0, 1) or sweep not in (0, 1):
        raise ValueError("unsupported arc")
    if a == b:
        return
    half = (a - b) / 2
    d = complex(half.real / rx, half.imag / ry)
    scale = max(1, abs(d))
    d /= scale
    offset = (-1j if large != sweep else 1j) * d * math.sqrt(max(0, abs(d) ** -2 - 1))
    start, stop = d - offset, -d - offset
    ratio = stop / start
    span = math.atan2(ratio.imag, ratio.real)
    if (span > 0) != bool(sweep):
        span += math.tau if sweep else -math.tau
    steps = max(1, math.ceil(abs(span) / (math.pi / 2) - 1e-10))
    angle = span / steps
    rotate = complex(math.cos(angle), math.sin(angle))
    tangent = 4j / 3 * math.tan(angle / 4)

    def project(q):
        z = q + offset
        return (a + b) / 2 + scale * complex(rx * z.real, ry * z.imag)

    for i in range(steps):
        end = start * rotate
        yield cubic(project(start * (1 + tangent)), project(end * (1 - tangent)),
                    b if i + 1 == steps else project(end))
        start = end


def commands(data):
    if TOKEN.sub("", data).strip(" ,\r\n\t"):
        raise ValueError(data)
    tokens = TOKEN.findall(data)[::-1]
    p = origin = 0j
    op = ""
    while tokens:
        if tokens[-1].isalpha():
            op = tokens.pop()
        base = p if op.islower() else 0j

        def number():
            return float(tokens.pop())

        def pair():
            return base + complex(number(), number())

        kind = op.upper()
        if kind == "M":
            p = origin = pair()
            yield f".moveTo {point(p)}"
            op = "l" if op.islower() else "L"
        elif kind in ("L", "H", "V"):
            if kind == "H":
                p = complex(base.real + number(), p.imag)
            elif kind == "V":
                p = complex(p.real, base.imag + number())
            else:
                p = pair()
            yield f".lineTo {point(p)}"
        elif kind == "C":
            a, b, p = pair(), pair(), pair()
            yield cubic(a, b, p)
        elif kind == "A":
            params = [number() for _ in range(5)]
            prev, p = p, pair()
            yield from arc(prev, p, *params)
        elif kind == "Z":
            p, op = origin, ""
            yield ".close"
        else:
            raise ValueError(f"unsupported command {op} in {data}")


def geometry(data):
    root = ET.fromstring(data)
    if root.tag != SVG + "svg" or root.attrib != {
        "width": "24", "height": "24", "viewBox": "0 0 24 24", "fill": "none",
        "stroke": "currentColor", "stroke-width": "2", "stroke-linecap": "round",
        "stroke-linejoin": "round",
    }:
        raise ValueError(root.attrib)
    parts = []
    for el in root:
        attrs = dict(el.attrib)
        if el.tag == SVG + "path":
            cmds = commands(attrs.pop("d"))
        elif el.tag == SVG + "line":
            cmds = commands("M{} {}L{} {}".format(*(attrs.pop(k) for k in ("x1","y1","x2","y2"))))
        elif el.tag == SVG + "circle":
            x, y, r = [attrs.pop(k) for k in ("cx", "cy", "r")]
            parts.append(f"Path.ellipse {x} {y} {r} {r}")
            cmds = None
        elif el.tag == SVG + "rect":
            x, y, w, h = [attrs.pop(k) for k in ("x", "y", "width", "height")]
            r = attrs.pop("rx", "0")
            if attrs.pop("ry", r) != r:
                raise ValueError("asymmetric rect")
            parts.append(f"Path.roundedRect {x} {y} {w} {h} {r}")
            cmds = None
        else:
            raise ValueError(el.tag)
        if attrs or len(el):
            raise ValueError(el.attrib)
        if cmds:
            parts.append("Path.mk #[\n      " + ",\n      ".join(cmds) + "]")
    if not parts:
        raise ValueError("missing geometry")
    return " ++\n    ".join(parts)


def symbol(name):
    if name == "triangle-exclamation-point":
        return "exclamationmarkTriangle"
    head, *tail = name.split("-")
    return head + "".join(word.capitalize() for word in tail)


def generate(paths):
    lines = ["import LeanGtk.Graphics.Path", "",
             "/-! # Lucide symbols (Plan.md §5.5)",
             "", "Generated by scripts/gen-icons.py. See assets/icons/LICENSE (ISC and MIT).",
             f"Source: https://github.com/lucide-icons/lucide/tree/{REV}/icons",
             "-/", "", "namespace LeanGtk", "",
             "/-- Bundled Lucide symbols. Every constructor has an outline. -/",
             "inductive Symbol where"]
    lines.extend(f"  | {name}" for name in paths)
    lines.extend(["  deriving DecidableEq, Repr, Inhabited", "", "namespace Symbol", "",
                  "/-- Every bundled symbol, in upstream filename order. -/",
                  "def all : Array Symbol := #["])
    lines.append(",\n".join("  " + ", ".join("." + n for n in list(paths)[i:i+6])
                            for i in range(0, len(paths), 6)) + "]")
    lines.extend(["", "private def pt (x y : Int) : Pt := ⟨(x : Rat) / 10000, (y : Rat) / 10000⟩", "",
                  "/-- Centerlines in the original 24 × 24 view box. -/",
                  "def path : Symbol → Path"])
    for name, path in paths.items():
        lines.append(f"  | .{name} =>\n    {path}")
    return "\n".join(lines + ["", "end Symbol", "", "end LeanGtk", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="restore inputs from the pinned tar.gz")
    parser.add_argument("--check", action="store_true", help="fail on stale output")
    args = parser.parse_args()
    paths = {}
    for name, data in inputs(args.archive):
        key = symbol(name)
        if key in paths:
            raise ValueError(key)
        paths[key] = geometry(data)
    result = generate(paths).encode()
    if args.check:
        if OUTPUT.read_bytes() != result:
            raise SystemExit("stale LeanGtk/Style/Symbols.lean")
    else:
        OUTPUT.write_bytes(result)
    print(f"Lucide: {len(paths)} icons, verified SHA-256")


if __name__ == "__main__":
    main()

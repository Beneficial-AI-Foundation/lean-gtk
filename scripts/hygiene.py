#!/usr/bin/env python3
"""Source-scan guard for lean-gtk (task 0.2; Plan.md sections 3.1, 6.2 and 12).

Standard library only; run with `python3 -I`.

  hygiene.py scan [--root DIR]      scan the Lean sources under DIR (default `.`) and print one
                                    line `path:line: forbidden <rule>` per violation; exit 1 if any
  hygiene.py modules [--root DIR]   print the dotted names of the verified-tree modules, one per
                                    line (input for the environment scan of task 0.3)

What is scanned: `LeanGtk.lean`, every `.lean` file under `LeanGtk/`, `Tests/` and `apps/`, and the
`.lean` files directly in `scripts/` (not its subdirectories, so the planted fixtures under
`scripts/hygiene-fixtures/` are never part of the real scan). `docs/` is not scanned, nor `SPEC/`, whose
claims for VeriLib leave out their proofs (docs/specs-howto.md). Comments,
string literals and character literals are blanked out before matching, so prose may name the
forbidden constructs.

Rules (CLAUDE.md "Integrity rules", Plan.md section 6.2):

* Verified tree = `LeanGtk/` except `LeanGtk/Driver/` and `LeanGtk/Dev/`. Forbidden there: `IO`
  (also `EIO`, `BaseIO`), `partial`, `unsafe` (also `unsafeIO`, `unsafeBaseIO`, ...), `extern`,
  `implemented_by`, `axiom` declarations, `sorry`/`admit`, `panic!`, `unreachable!`, any `!`
  accessor (`get!`, `.get!`, `head!`, `xs[i]!`, ...; the interpolation macros `s!`, `m!`, `f!` are
  allowed), `native_decide`, `decide +native` (and `native := true`), `ofReduceBool`, `Float`
  (also `Float32`, `Float64`), `skipKernelTC`.
* Under `LeanGtk/Proofs/` also `bv_decide` and `bv_check`.
* Everywhere scanned: `sorry`/`admit`, `skipKernelTC`.
* Layer-import order (Plan.md section 3.1), for modules under `LeanGtk/`: a module of a layer
  imports only modules of its own layer or of a lower one (LAYER_RANK below). `Audio/` stands
  beside `Graphics/` and imports only `Core/` and itself (LAYER_ONLY below). `LeanGtk/Spec/`
  may import any layer; `LeanGtk/Proofs/` any layer and `Spec`; code imports neither `Spec`
  nor `Proofs`, and `Spec` does not import `Proofs`. Nothing in the verified tree imports
  `LeanGtk/Driver/`, `LeanGtk/Dev/` or the umbrella `LeanGtk`. A directory or file directly
  under `LeanGtk/` that is none of these is itself a violation (Plan.md section 12).
  `Driver/` and `Dev/` may import anything. Imports from outside `LeanGtk` (Init, Std, Lean)
  are not restricted here.

Not checked here: "iteration over a hash map whose order can reach an output" (not decidable
from source text; left to review), and anything about the built environment (axioms of
theorems, constants introduced by macros): that is the environment scan of task 0.3.

Ported from safe-pdf `scripts/hygiene.py` (MIT, same organisation), commit
17ee5870c85d53182e8fcacd99195873e75b8221.
"""
import os
import re
import sys

# ---------------------------------------------------------------------------------------------
# Layers (Plan.md section 3.1 and progress.md decision 8). Event needs the laid-out tree,
# A11y derives from Tree and Widgets uses View. A module
# may import its own rank or lower. `App/` and `Backend/` "may import everything above them",
# and each other. `Test/` (public UITest harness, Plan.md section 12) drives the headless
# backend, so it sits on top. Audio (Plan.md sections 3.1 and 4.15) stands beside Graphics:
# the same rank, so everything above Graphics may import it and Core may not.
LAYER_RANK = {
    "Core": 0,
    "Graphics": 1,
    "Audio": 1,
    "Text": 2,
    "Style": 3,
    "Anim": 4,
    "Layout": 5,
    "Tree": 6,
    "A11y": 7,
    "Event": 8,
    "View": 9,
    "Widgets": 10,
    "App": 11,
    "Backend": 11,
    "Test": 12,
}
# Layers that the rank alone does not pin down: a module of the key imports only the listed
# layers. Plan.md section 3.1: "`Audio/` stands beside `Graphics/` and imports only `Core/`",
# so the sound pipeline never depends on drawing code although the two share a rank.
LAYER_ONLY = {
    "Audio": ("Core", "Audio"),
}
SPEC, PROOFS = "Spec", "Proofs"
UNVERIFIED = ("Driver", "Dev")  # under LeanGtk/, outside the verified tree
UMBRELLA = "<umbrella>"          # the module `LeanGtk` itself

# ---------------------------------------------------------------------------------------------
# Source rules. Each is (name, regex) matched against one comment- and string-stripped line.
SORRY = ("sorry", re.compile(r"\b(?:sorry|sorryAx|admit)\b"))
SKIP_KERNEL = ("skipKernelTC", re.compile(r"\bskipKernelTC\b"))

EVERYWHERE_RULES = [SORRY, SKIP_KERNEL]

VERIFIED_RULES = [
    ("IO", re.compile(r"\b(?:E|Base)?IO\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("unsafe", re.compile(r"\bunsafe\w*")),
    ("extern", re.compile(r"\bextern\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("axiom declaration", re.compile(r"(?<![\w.'#])axiom\b")),
    SORRY,
    ("panic!", re.compile(r"\bpanic!")),
    ("unreachable!", re.compile(r"\bunreachable!")),
    # Any `ident!` (get!, head!, getElem!, back!, ...). `s!`/`m!`/`f!` are string-interpolation
    # macros (`s!"…"`), and panic!/unreachable! have their own rules above.
    ("`!` accessor (get!/head!/...)",
     re.compile(r"(?<![\w'.])(?![smf]!)(?!panic!)(?!unreachable!)[\w.']*[A-Za-z_][\w']*!(?!=)")),
    ("`!` accessor (`xs[i]!`)", re.compile(r"[\]\)]!(?!=)")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("decide +native", re.compile(r"\bdecide\s*\+\s*native\b|\bnative\s*:=\s*true\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("Float", re.compile(r"\bFloat(?:32|64)?\b")),
    SKIP_KERNEL,
]

PROOFS_RULES = VERIFIED_RULES + [
    ("bv_decide", re.compile(r"\bbv_(?:decide|check)\b")),
]

# An import line: optional `public`/`private`, optional `meta`, `import`, optional `all`, then
# one or more module names.
IMPORT_RX = re.compile(r"^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)$")
MODULE_NAME_RX = re.compile(r"[^\s]+")


def blank(ch):
    return "\n" if ch == "\n" else " "


def strip_code(src):
    """Replace comments and string/char literals by spaces, preserving newlines."""
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        two = src[i:i + 2]
        if two == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif two == "/-":
            depth = 0
            while i < n:
                if src[i:i + 2] == "/-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif src[i:i + 2] == "-/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                    if depth == 0:
                        break
                else:
                    out.append(blank(src[i]))
                    i += 1
        elif c == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")) \
                and re.match(r'r#*"', src[i:]):
            m = re.match(r'r(#*)"', src[i:])
            close = '"' + m.group(1)
            j = src.find(close, i + m.end())
            j = n if j < 0 else j + len(close)
            out.extend(blank(ch) for ch in src[i:j])
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            out.extend(blank(ch) for ch in src[i:j])
            i = j
        elif c == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'", src[i:])
            if m:
                out.append(" " * m.end())
                i += m.end()
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def lean_files(path, recursive=True):
    if os.path.isfile(path):
        return [path] if path.endswith(".lean") else []
    if not os.path.isdir(path):
        return []
    if not recursive:
        return [os.path.join(path, f) for f in sorted(os.listdir(path))
                if f.endswith(".lean") and os.path.isfile(os.path.join(path, f))]
    found = []
    for d, dirs, files in os.walk(path):
        dirs[:] = sorted(x for x in dirs if x not in (".lake", ".git"))
        found += [os.path.join(d, f) for f in sorted(files) if f.endswith(".lean")]
    return found


def scanned_files(root):
    """Every file the scan covers, as paths relative to `root` with `/` separators."""
    files = []
    files += lean_files(os.path.join(root, "LeanGtk.lean"))
    for t in ("LeanGtk", "Tests", "apps"):
        files += lean_files(os.path.join(root, t))
    files += lean_files(os.path.join(root, "scripts"), recursive=False)
    return sorted(os.path.relpath(f, root).replace(os.sep, "/") for f in files)


def group_of_path(rel):
    """The group of a file under `LeanGtk/`: a layer name, Spec, Proofs, Driver, Dev, or None
    when the file is not under `LeanGtk/` (or is the umbrella), or "?" when unknown."""
    parts = rel.split("/")
    if parts[0] != "LeanGtk" or len(parts) < 2:
        return None
    if len(parts) == 2:  # a file directly under LeanGtk/
        return "?"
    return parts[1]


def group_of_module(mod):
    """The group of an imported module name, or None when it is outside `LeanGtk`."""
    parts = mod.split(".")
    if parts[0] != "LeanGtk":
        return None
    if len(parts) == 1:
        return UMBRELLA
    if len(parts) == 2:
        return "?"
    return parts[1]


def is_known(group):
    return group in LAYER_RANK or group in (SPEC, PROOFS) or group in UNVERIFIED


def import_violation(src_group, dst_group):
    """None if a module of `src_group` may import one of `dst_group`, else the reason."""
    if dst_group is None or src_group in UNVERIFIED:
        return None
    if dst_group == UMBRELLA:
        return "import of the umbrella module LeanGtk"
    if dst_group in UNVERIFIED:
        return "import of LeanGtk.%s from the verified tree" % dst_group
    if dst_group == "?" or not is_known(dst_group):
        return "import of a module outside the layers of Plan.md 3.1"
    if src_group == PROOFS:
        return None
    if src_group == SPEC:
        return "import of Proofs from Spec" if dst_group == PROOFS else None
    if dst_group in (SPEC, PROOFS):
        return "import of %s from code" % dst_group
    if LAYER_RANK[dst_group] > LAYER_RANK[src_group]:
        return "layer order: %s imports higher layer %s" % (src_group, dst_group)
    only = LAYER_ONLY.get(src_group)
    if only is not None and dst_group not in only:
        return "layer order: %s imports only %s, not %s" % (
            src_group, " and ".join(only), dst_group)
    return None


def scan_file(rel, code):
    """Violations of one file (`rel` relative to the root, `code` already stripped)."""
    group = group_of_path(rel)
    if group is None or group in UNVERIFIED:
        rules = EVERYWHERE_RULES
    elif group == PROOFS:
        rules = PROOFS_RULES
    else:
        rules = VERIFIED_RULES
    out = []
    if group is not None and not is_known(group):
        out.append("%s:1: forbidden location: not a layer, Spec, Proofs, Driver or Dev "
                   "(Plan.md 3.1, 12)" % rel)
    for ln, line in enumerate(code.split("\n"), 1):
        for name, rx in rules:
            if rx.search(line):
                out.append("%s:%d: forbidden %s" % (rel, ln, name))
        if group is not None and is_known(group):
            m = IMPORT_RX.match(line)
            if m:
                for mod in MODULE_NAME_RX.findall(m.group(1)):
                    why = import_violation(group, group_of_module(mod))
                    if why:
                        out.append("%s:%d: forbidden %s (%s)" % (rel, ln, why, mod))
    return out


def scan(root):
    violations = []
    for rel in scanned_files(root):
        with open(os.path.join(root, rel), encoding="utf-8", errors="replace") as fh:
            code = strip_code(fh.read())
        violations += scan_file(rel, code)
    return violations


def verified_modules(root):
    """Dotted names of the verified-tree modules under `root` (for task 0.3's environment scan)."""
    mods = []
    for rel in scanned_files(root):
        g = group_of_path(rel)
        if g is not None and g not in UNVERIFIED:
            mods.append(rel[:-len(".lean")].replace("/", "."))
    return mods


def root_arg(argv):
    if "--root" in argv:
        i = argv.index("--root")
        if i + 1 < len(argv):
            return argv[i + 1]
    return "."


def main(argv):
    # The same bytes on Windows, where Python would write CRLF in the code page of the system.
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8", newline="\n")
    if len(argv) >= 2 and argv[1] == "scan":
        root = root_arg(argv)
        if not os.path.isdir(root):
            print("hygiene: no such directory: %s" % root, file=sys.stderr)
            return 2
        v = scan(root)
        for line in v:
            print(line)
        if v:
            print("hygiene: %d violation(s)" % len(v), file=sys.stderr)
            return 1
        print("hygiene: source scan OK (%d files)" % len(scanned_files(root)))
        return 0
    if len(argv) >= 2 and argv[1] == "modules":
        for m in verified_modules(root_arg(argv)):
            print(m)
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))

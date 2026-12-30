#!/usr/bin/env python3
"""Guard (Plan.md section 4, task 21.3a): docs/property-map.md is complete and names real things.

Run with `python3 -I scripts/check-property-map.py [MAP]`. Standard library only; reads source
text, so it needs no build. It checks that

* every property ID of Plan.md section 4 has exactly one row, in the section of its letter's
  heading, and no row has another ID;
* every verdict is one of VERDICTS, and the summary table has the right counts;
* every name in the "Statements" column is a `def ... : Prop` under LeanGtk/Spec with a theorem of
  the same name under LeanGtk/Proofs, and a PROVED or PARTLY PROVED row has at least one;
* everywhere else in the map, a name in backticks that looks like a statement (lower case with
  underscores) exists in the same way, `suite X` is a test suite of a file under Tests/, `fuzz X` is
  a target of apps/Fuzz.lean, a path exists, and the last part of a dotted name (`Runtime.stepWith`)
  occurs in LeanGtk/;
* every property that is PARTLY PROVED, TESTED ONLY, DEFERRED or NOT APPLICABLE has one entry, a
  line that starts `* **ID**`, under the heading of open properties, and no PROVED one has.

It also compares the numbers of lines in the tables of docs/safety.md and docs/shims.md with the files, and wants a row
of docs/safety.md for each C file and each module of LeanGtk/Driver.

It cannot judge whether a verdict is right: that is the reader's work.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERDICTS = ["PROVED", "PARTLY PROVED", "TESTED ONLY", "DEFERRED", "NOT APPLICABLE"]
OPEN_HEADING = "Deferred and partly proved"
ID = r"[A-Z]-\d+"


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def line_counts(errors):
    """`c/a.c`, `.h` | 10, 20 | in the first two cells means that c/a.c has 10 lines and c/a.h has 20."""
    listed = {}
    for doc in ("docs/safety.md", "docs/shims.md"):
        for row in re.findall(r"^\| (`(?:c|scripts|LeanGtk)/.*?) \| ([\d, ]+) \|", read(os.path.join(ROOT, doc)), re.M):
            names = re.findall(r"`([^`]+)`", row[0])
            names = [names[0]] + [os.path.splitext(names[0])[0] + n for n in names[1:]]
            sizes = [len(read(os.path.join(ROOT, n)).splitlines()) if os.path.isfile(os.path.join(ROOT, n)) else None
                     for n in names]
            if ", ".join(map(str, sizes)) != row[1]:
                errors.append(f"{doc}: {', '.join(names)} has {sizes} lines, the table says {row[1]}")
            listed.setdefault(doc, []).extend(names)
    # The tables name files with "/", also on Windows.
    def name(f):
        return os.path.relpath(f, ROOT).replace(os.sep, "/")

    files = [name(f) for f in glob.glob(os.path.join(ROOT, "c", "**", "*.*"), recursive=True)
             if f.endswith((".c", ".h", ".m", ".inc"))]
    drivers = [name(f) for f in lean_files("LeanGtk", "Driver")]
    for f in sorted(set(files + drivers) - set(listed["docs/safety.md"])):
        errors.append(f"docs/safety.md: the trusted code has no row for {f}")
    total = sum(len(read(os.path.join(ROOT, f)).splitlines()) for f in drivers)
    if f"| **Lean driver total** | **{total}** |" not in read(os.path.join(ROOT, "docs/safety.md")):
        errors.append(f"docs/safety.md: the Lean drivers have {total} lines")


def lean_files(*parts):
    return sorted(glob.glob(os.path.join(ROOT, *parts, "**", "*.lean"), recursive=True))


def plan_ids():
    """IDs in the first column of the tables of Plan.md section 4, with their subsection title."""
    ids, inside, title = {}, False, ""
    for line in read(os.path.join(ROOT, "Plan.md")).splitlines():
        if line.startswith("## "):
            inside = line.startswith("## 4.")
        elif inside and line.startswith("### "):
            title = line[4:].strip()
        elif inside and (m := re.match(r"\| (%s) \|" % ID, line)):
            if m[1] in ids:
                sys.exit(f"error: Plan.md lists {m[1]} twice")
            ids[m[1]] = title
    if not ids:
        sys.exit("error: no property ID found in Plan.md section 4")
    return ids


def declared(folder, keyword):
    """Full names, relative to LeanGtk.<folder>, of the declarations with this keyword."""
    names = set()
    for path in lean_files("LeanGtk", folder):
        stack = []
        text = re.sub(r"/-.*?-/", "", read(path), flags=re.S)
        for line in text.splitlines():
            if m := re.match(r"\s*(?:noncomputable )?(namespace|section|end)\b ?(\S*)", line):
                if m[1] == "end":
                    if stack:
                        stack.pop()
                else:
                    stack.append(m[2] if m[1] == "namespace" else "")
            elif m := re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:protected )?%s ([^\s:({\[]+)" % keyword, line):
                full = ".".join([s for s in stack if s] + [m[1]])
                names.add(re.sub(r"^LeanGtk\.%s\." % folder, "", full))
    return names


def suites():
    names = set()
    for path in lean_files("Tests"):
        for m in re.finditer(r'def suite\b[^"]*"([^"]+)"', read(path)):
            names.add(m[1])
    return names


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "docs", "property-map.md")
    errors = []
    ids = plan_ids()
    specs, proofs = declared("Spec", "def"), declared("Proofs", "theorem")
    suite_names = suites()
    fuzz_targets = set(re.findall(r'"([a-z0-9]+)"', read(os.path.join(ROOT, "apps", "Fuzz.lean"))))
    words = set()
    for f in lean_files("LeanGtk"):
        words.update(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", read(f)))

    def statement(name, where):
        hits = [s for s in specs if s == name or s.endswith("." + name)]
        if not hits:
            errors.append(f"{where}: no statement `{name}` in LeanGtk/Spec")
        elif len(hits) > 1:
            errors.append(f"{where}: `{name}` is ambiguous: {', '.join(sorted(hits))}")
        elif hits[0] not in proofs:
            errors.append(f"{where}: no theorem `{hits[0]}` in LeanGtk/Proofs")

    def reference(token, where):
        if m := re.fullmatch(r"suite (.+)", token):
            if m[1] not in suite_names:
                errors.append(f"{where}: no test suite `{m[1]}` in Tests/")
        elif m := re.fullmatch(r"fuzz ([a-z0-9]+)", token):
            if m[1] not in fuzz_targets:
                errors.append(f"{where}: no fuzz target `{m[1]}` in apps/Fuzz.lean")
        elif re.match(r"(scripts|Tests|LeanGtk|docs|apps|c|\.github)/", token):
            if not os.path.exists(os.path.join(ROOT, token.split()[0])):
                errors.append(f"{where}: no file `{token}`")
        elif re.fullmatch(r"[a-z][A-Za-z0-9]*(_[A-Za-z0-9]+)+", token):
            statement(token, where)
        elif re.fullmatch(r"[A-Z]\w*(\.\w+)+", token):
            if token.split(".")[-1] not in words:
                errors.append(f"{where}: `{token}` does not occur in LeanGtk/")

    rows, summary, opened, section, order = {}, {}, [], "", []
    for number, line in enumerate(read(path).splitlines(), 1):
        where = f"{os.path.basename(path)}:{number}"
        if line.startswith("#"):
            section = line.lstrip("#").strip()
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if line.startswith("| ") and re.fullmatch(ID, cells[0]):
            name = cells[0]
            if len(cells) != 5:
                errors.append(f"{where}: {name} has {len(cells)} columns, expected 5")
                continue
            if name in rows:
                errors.append(f"{where}: {name} is listed twice")
            if name not in ids:
                errors.append(f"{where}: {name} is not in Plan.md section 4")
            elif section != ids[name]:
                errors.append(f"{where}: {name} belongs under \"{ids[name]}\"")
            rows[name] = cells[2]
            order.append(name)
            if cells[2] not in VERDICTS:
                errors.append(f"{where}: {name} has the unknown verdict \"{cells[2]}\"")
            named = re.findall(r"`([^`]+)`", cells[3])
            for s in named:
                statement(s, f"{where}: {name}")
            if cells[2] in VERDICTS[:2] and not named:
                errors.append(f"{where}: {name} is {cells[2]} but names no statement")
            line = cells[1] + cells[4]
        elif line.startswith("| ") and cells[0].strip("*") in VERDICTS + ["Total"]:
            summary[cells[0].strip("*")] = cells[1].strip("*")
        elif section == OPEN_HEADING and (m := re.match(r"\* \*\*(%s)\*\*" % ID, line)):
            opened.append(m[1])
        for token in re.findall(r"`([^`]+)`", line):
            reference(token, where)

    for name in ids:
        if name not in rows:
            errors.append(f"{name} (Plan.md section 4) has no row in the map")
    counts = {v: sum(1 for r in rows.values() if r == v) for v in VERDICTS}
    counts["Total"] = len(rows)
    for key, count in counts.items():
        if summary.get(key) != str(count):
            errors.append(f"summary: {key} says {summary.get(key)}, the tables have {count}")
    for name, verdict in rows.items():
        want = 0 if verdict == "PROVED" else 1
        if opened.count(name) != want:
            errors.append(f"{name} is {verdict} and has {opened.count(name)} entries under "
                          f"\"{OPEN_HEADING}\", expected {want}")
    for name in opened:
        if name not in rows:
            errors.append(f"\"{OPEN_HEADING}\" has an entry for {name}, which has no row")

    line_counts(errors)
    if errors:
        for e in errors:
            print(f"error: {e}", file=sys.stderr)
        print(f"check-property-map: FAILED, {len(errors)} problems", file=sys.stderr)
        return 1
    print(f"check-property-map: OK, {len(rows)} properties: "
          + ", ".join(f"{counts[v]} {v}" for v in VERDICTS))
    return 0


if __name__ == "__main__":
    sys.exit(main())

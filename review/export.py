"""Reproduce the two inventory files at the review revision. See review/README.md.

Run from the repository root after a build. The successful check-specs.sh log supplies
the complete set of names and levels. Source excerpts assume the declaration layout
at this revision. This is a snapshot exporter, not a substitute for the Lean checker.
"""
import argparse
import csv
from html import escape
from pathlib import Path
import re
import runpy
import subprocess

REVISION = "e85bc0769f007d3acd5a86ea3a48620e85eecd41"
REVIEW = Path(__file__).resolve().parent
ROOT = REVIEW.parent
SCAN = runpy.run_path(str(ROOT / "scripts/make_specs_csv.py"))
CATEGORIES = ["Privacy", "Security", "Stability", "Correctness"]
SPEC = re.compile(
    r"/-- (PRIMARY|SECONDARY) SPEC\.?\s+((?:(?!-/).)*?)-/\s*"
    r"(def\s+([\w']+)\s*:\s*Prop\s*:=.*?)(?=\n\S|\Z)", re.S
)


def location(path, source, pos):
    line = 1 + source.count("\n", 0, pos)
    return f"{path.relative_to(ROOT).as_posix()}:{line}"


def inventory(log):
    if "check-specs: OK" not in log.splitlines():
        raise ValueError("Need output from a successful scripts/check-specs.sh")
    pairs = re.findall(r"^(PRIMARY|SECONDARY) LeanGtk\.Spec\.(\S+)$", log, re.M)
    rows = {}
    for path in sorted((ROOT / "LeanGtk/Spec").glob("*/*.lean")):
        proof_path = ROOT / "LeanGtk/Proofs" / path.parent.name / path.name
        source = path.read_text(encoding="utf-8")
        stripped = SCAN["strip_comments"](source)
        proof = proof_path.read_text(encoding="utf-8")
        for match in SPEC.finditer(source):
            level, description, declaration, short = match.groups()
            full = SCAN["full_name"](stripped, match.start(), short)
            name = full.removeprefix("LeanGtk.Spec.")
            theorem = re.search(r"^theorem\s+" + re.escape(short) + r"\s*:", proof, re.M)
            if not theorem or name in rows:
                raise ValueError(f"Check declaration of {name} in {proof_path}")
            rows[name] = (
                path.parent.name, level.title(), " ".join(description.split()),
                declaration.rstrip(), location(path, source, match.start(3)),
                location(proof_path, proof, theorem.start())
            )
    actual = {(row[1].upper(), name) for name, row in rows.items()}
    if not pairs or actual != set(pairs) or len(pairs) != len(rows):
        raise ValueError(f"Check source against elaborated pairs: {actual ^ set(pairs)}")
    return rows


def render(rows):
    primary = sum(row[1] == "Primary" for row in rows.values())
    yield """<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>LeanGtk · Proof inventory</title>
<style>
body{font:16px/1.5 system-ui;background:#f6f7f4;color:#132638;margin:auto;max-width:1200px;padding:2vw}
h1{letter-spacing:-.04em;margin:0}p{max-width:80ch}
header{position:sticky;top:0;background:#f6f7f4;padding:12px 0;display:flex;flex-wrap:wrap;gap:8px;align-items:center}
input,select,button{background:white;color:#143349;padding:9px;border:1px solid #98aaa9;border-radius:5px;font:inherit}
input{flex:1;min-width:130px}button,summary{cursor:pointer}
table{border-collapse:collapse;background:white;width:100%;table-layout:fixed}
th,td{text-align:left;vertical-align:top;border-bottom:1px solid #d2dede;padding:14px;overflow-wrap:anywhere}
th{background:#15374b;color:white}th:first-child{width:29%}
small,summary{color:#006759}summary{margin-top:6px}
pre{white-space:pre-wrap;font-size:14px;background:#eef4f4;padding:10px}code{font-weight:bold}
@media(max-width:600px){td{display:block;padding:8px}thead{display:none}body{font-size:14px}}
</style>
<small>LEAN GTK &nbsp; / &nbsp; REVIEW SNAPSHOT · """ + REVISION[:7] + """</small>
<h1>What the toolkit proves</h1>"""
    yield f"<p>{primary:,} primary and {len(rows)-primary:,} secondary specifications."
    yield """Each has a checked theorem in <code>LeanGtk.Proofs</code>.
Descriptions come from the project's spec comments. Expand a row for the Lean declaration
and source locations. Read referenced definitions in context. These statements cover modeled
components and give no general guarantee about an executable.</p>
<p>Try <button>secret</button> <button>pulse_closed_commands</button> <button>clipboard</button>
<button>footprint</button> <button>window_runtime</button></p>
<header>
<input id="q" type="search" placeholder="Search names, descriptions or paths" aria-label="Search">
<select id="cat" aria-label="Category"><option value="">All categories</option>"""
    for area in CATEGORIES:
        yield f"<option>{area}</option>"
    yield """</select>
<select id="lvl" aria-label="Level"><option value="">Both levels</option>
<option>Primary</option><option>Secondary</option></select>
<strong id="count" aria-live="polite"></strong>
</header>
<table><thead><tr><th>Theorem</th><th>Guarantee as documented</th></tr></thead><tbody>"""
    for name in sorted(rows, key=lambda n: (CATEGORIES.index(rows[n][0]), n)):
        area, level, desc, statement, spec, proof = map(escape, rows[name])
        yield (f'<tr data-c="{area}" data-l="{level}" id="{escape(name)}">'
               f'<td><small>{area} · {level}</small><br><code>{escape(name)}</code></td>'
               f'<td>{desc}<details><summary>Lean statement and source</summary>'
               f'<pre>{statement}</pre><small>{spec}<br>{proof}</small></details></td></tr>')
    yield """</tbody></table>
<script>
const el = id => document.getElementById(id)
const query = el('q'), area = el('cat'), level = el('lvl')
const entries = Array.from(document.querySelectorAll('tbody tr'), r => [r, r.textContent.toLowerCase()])
function filterRows() {
  const terms = query.value.trim().toLowerCase().replace('leangtk.proofs.', '').split(/ +/)
  let count = 0
  for (const [row, text] of entries) {
    const show = (!area.value || area.value === row.dataset.c) &&
      (!level.value || level.value === row.dataset.l) && terms.every(s => text.includes(s))
    row.hidden = !show
    if (show) count++
  }
  el('count').textContent = count + ' / ' + entries.length
}
document.oninput = filterRows
for (const button of document.querySelectorAll('button')) {
  button.onclick = () => {
    area.value = level.value = ''
    query.value = button.textContent
    filterRows()
  }
}
filterRows()
</script>
</html>
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path, help="captured scripts/check-specs.sh output")
    args = parser.parse_args()
    # Keep the historical label honest even when the names have stayed the same.
    subprocess.run(["git", "diff", "--exit-code", "--quiet", REVISION, "--",
                    "LeanGtk", "LeanGtk.lean", "lean-toolchain", "specs.csv"],
                   cwd=ROOT, check=True)
    rows = inventory(args.log.read_text(encoding="utf-8"))
    with (REVIEW / "theorems.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["Theorem", "Area", "Level", "Documented guarantee", "Lean declaration",
                         "Statement source", "Proof source"])
        for name in sorted(rows):
            writer.writerow(["LeanGtk.Proofs." + name, *rows[name]])
    (REVIEW / "theorems.html").write_bytes("\n".join(render(rows)).encode("utf-8"))
    print(f"Exported {len(rows)} specifications")


if __name__ == "__main__":
    main()

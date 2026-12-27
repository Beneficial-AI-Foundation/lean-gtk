"""Apply only explicitly reviewed name additions to the 0.9 inventory, and moves to another module."""
import re
import sys
from pathlib import Path

header, *sections = Path(sys.argv[1]).read_text().split("\n### `")
groups = {}
for section in sections:
    module, names = section.split("`\n\n```text\n")
    groups[module] = set(names.rstrip().removesuffix("\n```").splitlines())
for line in Path("docs/api-additions.tsv").read_text().splitlines():
    module, name = line.split("\t")
    group = groups.setdefault(module, set())
    if name in group or not module.startswith("LeanGtk.") or not name.startswith("LeanGtk."):
        raise SystemExit(f"Invalid API addition {module} {name}")
    group.add(name)
for line in Path("docs/api-moves.tsv").read_text().splitlines():
    old, new, name = line.split("\t")
    if name not in groups.get(old, ()) or name in groups.setdefault(new, set()):
        raise SystemExit(f"Invalid API move {old} {new} {name}")
    groups[old].remove(name)
    groups[new].add(name)
print(re.sub(r"\d+ declarations in \d+ modules",
             f"{sum(map(len, groups.values()))} declarations in {len(groups)} modules",
             header).rstrip())
for module, names in sorted(groups.items()):
    print(f"\n### `{module}`\n\n```text")
    print(*sorted(names), sep="\n")
    print("```")

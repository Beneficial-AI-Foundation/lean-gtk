"""Validate the review/PLAN.md §10a registry with python3 -I scripts/check-claims.py.

A required entry names inputs the build must verify. Unknown can list missing
evidence, including native controls needed to answer a currently open question.
Neither status asserts success. The registry cannot supply its own verification
results. Version 1 accepts only draft text until independent review is wired in.
"""

import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re

REGISTRY = Path(__file__).resolve().parents[1] / "docs" / "security-claims.json"
ID = r"[a-z][a-z0-9]*(?:[.-][a-z0-9]+)*"
REFERENCE = r"[A-Za-z][A-Za-z0-9_-]*(?:\.[A-Za-z][A-Za-z0-9_-]*)*"
SCOPE = {"application", "platform", "profile", "backend"}
PROSE = {"operation", "question", "answer"}
FIELDS = SCOPE | PROSE | {
    "revision", "permitted_differences", "exclusions", "dependencies",
    "properties", "text_review", "evidence",
}
EVIDENCE = {
    "lean": ("theorems", r"LeanGtk\.Proofs\.(?:[A-Za-z_]\w*\.)*[A-Za-z_]\w*'*"),
    "static": ("checks", REFERENCE),
    "tests": ("suites", REFERENCE),
    "manual": ("reviews", REFERENCE),
    "deployment": ("controls", REFERENCE),
}


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def fields(path, value, expected):
    if not isinstance(value, dict) or value.keys() != set(expected):
        raise ValueError(f"{path} must have exactly {sorted(expected)}")


def string(path, value, pattern=None):
    if (not isinstance(value, str) or not value or value != value.strip()
            or not value.isprintable() or (pattern and not re.fullmatch(pattern, value))):
        raise ValueError(f"invalid string at {path}")


def strings(path, values, pattern=None, *, required=False):
    if not isinstance(values, list) or (required and not values):
        raise ValueError(f"missing or invalid list at {path}")
    for i, value in enumerate(values):
        string(f"{path}[{i}]", value, pattern)
    if len(values) != len(set(values)):
        raise ValueError(f"duplicate entry at {path}")


def validate_claim(key, claim):
    fields(key, claim, FIELDS)
    for name in sorted(SCOPE | PROSE):
        string(f"{key}.{name}", claim[name], ID if name in SCOPE else None)
    string(f"{key}.revision", claim["revision"], r"[0-9a-f]{40}")
    string(f"{key}.text_review", claim["text_review"], "pending")
    strings(f"{key}.properties", claim["properties"], r"[A-Z]+-[0-9]+", required=True)
    strings(f"{key}.dependencies", claim["dependencies"], ID)
    strings(f"{key}.exclusions", claim["exclusions"], required=True)
    strings(f"{key}.permitted_differences", claim["permitted_differences"])
    fields(f"{key}.evidence", claim["evidence"], EVIDENCE)
    for category, (name, pattern) in EVIDENCE.items():
        path = f"{key}.evidence.{category}"
        group = claim["evidence"][category]
        fields(path, group, {"status", name})
        string(f"{path}.status", group["status"], "required|unknown")
        strings(f"{path}.{name}", group[name], pattern, required=group["status"] == "required")


def load_registry(path=REGISTRY):
    registry = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    fields("registry", registry, {"version", "claims"})
    if type(registry["version"]) is not int or registry["version"] != 1:
        raise ValueError("expected registry version 1")
    claims = registry["claims"]
    if not isinstance(claims, dict) or not claims:
        raise ValueError("expected a nonempty object of claims")
    graph = TopologicalSorter()
    for key, claim in claims.items():
        string("claim ID", key, ID)
        validate_claim(key, claim)
        deps = claim["dependencies"]
        if set(deps).difference(claims):
            raise ValueError(f"unknown dependency at {key}")
        graph.add(key, *deps)
    graph.prepare()  # Raises CycleError (a ValueError) for circular evidence.
    return registry


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("registry", type=Path, nargs="?", default=REGISTRY)
    args = parser.parse_args()
    try:
        data = load_registry(args.registry)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"check-claims: {exc}\n")
    print(f"check-claims: {len(data['claims'])} draft claims, schema valid")

"""Validate the review/PLAN.md §10a registry with python3 -I scripts/check-claims.py.

A required entry names inputs the build must verify. Unknown can list missing
evidence, including native controls needed to answer a currently open question.
Neither status asserts success. The registry cannot supply its own verification
results: scripts/security-report.py joins them. This file checks the form only.

text_review is "pending" or the record of one review, which a person pastes from
`security-report.py review CLAIM`. manual_reviews holds the records of the reviews
that a claim names under evidence.manual. A reviewer is a role, never a name.

files lists what a claim rests on beside its statements and tests: the scripts of its
static checks and, for a claim about a program, the file that starts it and its C code.
A review ends when one of them changes. `needed` gives the files that must be in the
list. A claim can name more.
"""

import argparse
from datetime import date
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "docs" / "security-claims.json"
ID = r"[a-z][a-z0-9]*(?:[.-][a-z0-9]+)*"
REFERENCE = r"[A-Za-z][A-Za-z0-9_-]*(?:\.[A-Za-z][A-Za-z0-9_-]*)*"
SCOPE = {"application", "platform", "profile", "backend"}
PROSE = {"operation", "question", "answer"}
FIELDS = SCOPE | PROSE | {
    "revision", "permitted_differences", "exclusions", "dependencies",
    "properties", "capabilities", "text_review", "evidence", "files",
}
REVIEWER = {"by", "kind", "date"}
SHA = r"[0-9a-f]{64}"
QUALIFIED = r"LeanGtk\.Proofs\.(?:[A-Za-z_]\w*\.)*[A-Za-z_]\w*'*"
EVIDENCE = {
    "lean": ("theorems", QUALIFIED),
    "static": ("checks", REFERENCE),
    "tests": ("suites", REFERENCE),
    "manual": ("reviews", REFERENCE),
    "deployment": ("controls", REFERENCE),
}
FILE = r"(?:apps|c|docs|scripts)/(?:[A-Za-z0-9_-]+/)*[A-Za-z0-9_-]+(?:\.[a-z]+)+"
# The files that decide what each static check says. test-claims.py compares this with the scripts themselves.
STATIC_FILES = {
    "check-hygiene": {"scripts/check-hygiene.sh", "scripts/hygiene.py", "scripts/envscan.lean"},
    "envscan": {"scripts/check-hygiene.sh", "scripts/hygiene.py", "scripts/envscan.lean"},
    "check-specs": {"scripts/check-specs.sh", "scripts/make_specs_csv.py", "scripts/specgraph.lean"},
    "capability-coverage": {"scripts/test-capability-coverage.py"},
    "profile-evidence-policy": {"scripts/profile-evidence.py"},
}
# The C code between a program and an X11 display, and what else starts the sealed program.
X11_FILES = {"c/lgtk_posix.c", "c/lgtk_posix_common.h", "c/lgtk_shm.c"}
SEALED_FILES = {"c/lgtk_launch.c", "c/lgtk_seal.c", "c/lgtk_seal.h", "scripts/restricted-hello.sh", "scripts/sandbox-pins.py"}


def launch_file(application):
    """The file with `main` of a program, as lakefile.lean names it. None for the library."""
    found = re.search(rf'^lean_exe «?{re.escape(application)}»? where\n  srcDir := "(\w+)"\n  root := `(\w+)$',
                      (ROOT / "lakefile.lean").read_text(encoding="utf-8"), re.M)
    return f"{found[1]}/{found[2]}.lean" if found else None


def needed(claim):
    """The files that the list of a claim cannot leave out."""
    wanted = set().union(*(STATIC_FILES.get(n, ()) for n in claim["evidence"]["static"]["checks"]))
    start = launch_file(claim["application"])
    if start:
        wanted.add(start)
        if claim["backend"] == "x11":
            wanted |= X11_FILES
        if claim["application"] == "sealed-hello":
            wanted |= SEALED_FILES
    return wanted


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


def validate_reviewer(path, record):
    string(f"{path}.by", record["by"], ID)
    string(f"{path}.kind", record["kind"], "person|model")
    string(f"{path}.date", record["date"], r"[0-9]{4}-[0-9]{2}-[0-9]{2}")
    try:
        date.fromisoformat(record["date"])
    except ValueError:
        raise ValueError(f"{path}.date is no day of the calendar") from None


def validate_review(path, review):
    if review == "pending":
        return
    fields(path, review, REVIEWER | {"revision", "fingerprint"})
    validate_reviewer(path, review)
    string(f"{path}.revision", review["revision"], r"[0-9a-f]{40}")
    f = review["fingerprint"]
    fields(f"{path}.fingerprint", f, {"total", "claim", "toolchain", "theorems", "definitions", "tests", "files", "policy"})
    for name in ("total", "claim"):
        string(f"{path}.fingerprint.{name}", f[name], SHA)
    string(f"{path}.fingerprint.toolchain", f["toolchain"])
    if f["policy"] is not None:
        string(f"{path}.fingerprint.policy", f["policy"], SHA)
    for name in ("theorems", "definitions", "tests", "files"):
        if not isinstance(f[name], dict):
            raise ValueError(f"{path}.fingerprint.{name} must be an object")
    for name, theorem in f["theorems"].items():
        string(f"{path}.fingerprint.theorems", name, QUALIFIED)
        fields(f"{path}.fingerprint.theorems.{name}", theorem, {"statement", "axioms", "label", "docstring"})
        string(f"{path}.fingerprint.theorems.{name}.label", theorem["label"], "PRIMARY|SECONDARY")
        string(f"{path}.fingerprint.theorems.{name}.docstring", theorem["docstring"], SHA)
        string(f"{path}.fingerprint.theorems.{name}.statement", theorem["statement"], SHA)
        strings(f"{path}.fingerprint.theorems.{name}.axioms", theorem["axioms"])
    for part in ("definitions", "tests", "files"):
        for name, digest in f[part].items():
            string(f"{path}.fingerprint.{part}.{name}", digest, r"[0-9a-f]{16}")


def validate_claim(key, claim):
    fields(key, claim, FIELDS)
    for name in sorted(SCOPE | PROSE):
        string(f"{key}.{name}", claim[name], ID if name in SCOPE else None)
    string(f"{key}.revision", claim["revision"], r"[0-9a-f]{40}")
    validate_review(f"{key}.text_review", claim["text_review"])
    strings(f"{key}.capabilities", claim["capabilities"], r"[a-z][A-Za-z]*")
    strings(f"{key}.properties", claim["properties"], r"[A-Z]+-[0-9]+", required=True)
    strings(f"{key}.dependencies", claim["dependencies"], ID)
    strings(f"{key}.exclusions", claim["exclusions"], required=True)
    strings(f"{key}.permitted_differences", claim["permitted_differences"])
    fields(f"{key}.evidence", claim["evidence"], EVIDENCE)
    for category, (name, pattern) in EVIDENCE.items():
        path = f"{key}.evidence.{category}"
        group = claim["evidence"][category]
        extra = {"tests": {"denials"}, "deployment": {"policy"}}.get(category, set())
        fields(path, group, {"status", name} | extra)
        string(f"{path}.status", group["status"], "required|unknown")
        strings(f"{path}.{name}", group[name], pattern, required=group["status"] == "required")
    tests = claim["evidence"]["tests"]
    if not isinstance(tests["denials"], list) or (tests["status"] == "required" and not tests["denials"]):
        raise ValueError(f"missing or invalid list at {key}.evidence.tests.denials")
    for i, denial in enumerate(tests["denials"]):
        fields(f"{key}.evidence.tests.denials[{i}]", denial, {"suite", "test"})
        string(f"{key}.evidence.tests.denials[{i}].test", denial["test"])
        if denial["suite"] not in tests["suites"]:
            raise ValueError(f"{key}.evidence.tests.denials[{i}] names a suite that the claim does not list")
    policy = claim["evidence"]["deployment"]["policy"]
    if policy is not None:
        string(f"{key}.evidence.deployment.policy", policy, r"docs/[a-z-]+\.json")
    elif claim["evidence"]["deployment"]["status"] == "required":
        raise ValueError(f"{key}.evidence.deployment needs a policy")
    if claim["capabilities"] and "capability-coverage" not in claim["evidence"]["static"]["checks"]:
        raise ValueError(f"{key} names capabilities without the check capability-coverage")
    strings(f"{key}.files", claim["files"], FILE)
    missing = needed(claim) - set(claim["files"])
    if missing:
        raise ValueError(f"{key}.files lacks {', '.join(sorted(missing))}")


def load_registry(path=REGISTRY):
    registry = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    fields("registry", registry, {"version", "claims", "manual_reviews"})
    if type(registry["version"]) is not int or registry["version"] != 2:
        raise ValueError("expected registry version 2")
    claims = registry["claims"]
    if not isinstance(claims, dict) or not claims:
        raise ValueError("expected a nonempty object of claims")
    if not isinstance(registry["manual_reviews"], dict):
        raise ValueError("manual_reviews must be an object")
    for name, record in registry["manual_reviews"].items():
        path = f"manual_reviews.{name}"
        string("manual review", name, REFERENCE)
        fields(path, record, REVIEWER | {"document", "sha256"})
        validate_reviewer(path, record)
        string(f"{path}.document", record["document"], r"(?:docs|review)/[A-Za-z0-9.-]+")
        string(f"{path}.sha256", record["sha256"], SHA)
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
    except OSError as exc:
        parser.exit(1, f"check-claims: {args.registry.name}: {exc.strerror}\n")  # CI shows it: no folder of the machine.
    except ValueError as exc:
        parser.exit(1, f"check-claims: {exc}\n")
    drafts = sum(c["text_review"] == "pending" for c in data["claims"].values())
    print(f"check-claims: {len(data['claims'])} claims, {drafts} of them drafts, schema valid")

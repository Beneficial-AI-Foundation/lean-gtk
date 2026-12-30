#!/usr/bin/env python3
"""Join the security claims with their evidence (review/PLAN.md §10b). Run with python3 -I after `lake build`.

  security-report.py [--check] [--results FILE]... [--installation SET EVIDENCE] [--platform P] [--json OUT]
  security-report.py --write                        write docs/security.md and docs/security.json; --check compares them
  security-report.py record FILE CHECK...           run checks of the table CHECKS and write their results
  security-report.py review CLAIM --by ROLE --kind person|model
                                                    show one claim and print the record of its review

The report joins docs/security-claims.json with the statements and proofs that Lean elaborated
(scripts/specgraph.lean), specs.csv, docs/property-map.md, the inventory of capabilities, the results of checks for
this commit and, for a claim about an installation, scripts/profile-evidence.py verify.

Each claim ends as one of
  supported          every kind of evidence that it names is there, and a person reviewed the sentence
  supported in part  the same, but a property that it names is not PROVED in the map, which is said beside the answer
  unknown            something is missing: a review, a result, an installation, a supported platform
  refused            the registry says something that is not so, or that changed since the review
Only the first two give the sentence of the registry. For the others the answer is "unknown". A claim that is refused
does not change another one, unless that names it as a dependency.
Exit codes: 0 nothing refused, 1 something refused or a page that is out of date, 2 no report.

The two pages hold only what is the same for every build of the same sources (`stable`). So they show an answer only if
a person reviewed the sentence, and a draft as a proposal beside the answer "unknown".

**Renewing a review.** `review` prints what a person has to read, what changed since the last time, and a record. It writes nothing, on purpose: the
person pastes the record over "text_review" of that claim, runs --write, and commits only that. It takes one
claim, and only on a clean tree, so a review cannot slip in with other work. No theorem certifies an English
sentence, so a record says who read it. The answer of a claim that only a model reviewed stays "unknown".

Results have no signature. They are worth as much as the way by which they came.
"""
import argparse
import csv
import datetime
import getpass
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import socket
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[1]
NOTE = ("A Lean proof certifies its statement in Lean. No theorem certifies the English sentence beside it: "
        "that a sentence says no more than its evidence is the judgment of the reviewer named with it.")
HOSTS = ("linux-aarch64", "linux-x86_64", "macos-aarch64", "windows-x86_64")
# What a claim can be about: (application, profile) and the (platform, backend) that it exists for.
TARGETS = {
    ("restricted-hello", "hello"): {("linux", "x11")},  # PlatformCapability.checkHelloTarget
    ("sealed-hello", "pinned-installation"): {("linux-aarch64", "x11")},
    ("demo-hello", "unrestricted"): {("linux", "x11"), ("linux", "wayland"), ("macos", "appkit"), ("windows", "win32")},
    ("lean-gtk", "built-in-secure-field"): {("lean", "field-router")},
    ("lean-gtk", "pulse-request-encoder"): {("lean", "pulse")},
}
PY = [sys.executable, "-I"]
# The checks that a claim can name, by kind. Exit code 0 is not enough: on a system where a script has nothing to do it
# says SKIPPED and exits with 0. So each has a line that only a real run prints.
CHECKS = {
    "static": {
        "check-hygiene": (["bash", "scripts/check-hygiene.sh"], r"^check-hygiene: OK$"),
        "envscan": (["bash", "scripts/check-hygiene.sh", "--no-source"], r"^check-hygiene: OK$"),
        "check-specs": (["bash", "scripts/check-specs.sh"], r"^check-specs: OK$"),
        "capability-coverage": ([*PY, "scripts/test-capability-coverage.py"], r"^Capability coverage: "),
        "profile-evidence-policy": ([*PY, "scripts/profile-evidence.py", "policy", "--check"],
                                    r"^profile-evidence: the policy agrees with the sources$"),
    },
    "tests": {
        "tests": (["lake", "exe", "tests"], r"^\d+ suite\(s\), 0 failure\(s\)$"),
        "test-sealed-hello": (["bash", "scripts/test-sealed-hello.sh"], r"^sealed-hello: \d+ checks passed, 0 failed$"),
        "test-restricted": (["bash", "scripts/test-restricted.sh"], r"^test-restricted: all attacks refused"),
        "sanitize": (["bash", "scripts/sanitize.sh"], r"^sanitize: OK$"),
        "test-profile-evidence": (["bash", "scripts/test-profile-evidence.sh"],
                                  r"^test-profile-evidence: \d+ checks passed, 0 failed$"),
    },
}
NAMES = {"lean": "theorems", "static": "checks", "tests": "suites", "manual": "reviews", "deployment": "controls"}
# What an accepted `profile-evidence.py verify` shows (docs/restricted-linux.md, "A pinned installation").
CONTROLS = {"artifact-identity", "root-owned-installation", "device-denial", "inherited-handles", "broker-denial"}
KINDS = {"system", "schema", "policy", "configuration", "filter", "set", "pins header", "launcher", "header", "program",
         "loader", "library", "toolchain", "source", "tests", "skip"}
SAID = {"PROVED": "proved", "PARTLY PROVED": "only partly proved", "TESTED ONLY": "tested or scanned, not proved",
        "DEFERRED": "not shown", "NOT APPLICABLE": "without a meaning now"}


# Folders that belong to one machine. The report and every message are for others too.
OWN = re.compile(r"(?<![\w.])/(?:home|Users|root|tmp|var|run)/[^\s'\":,;)]*|\b[A-Z]:\\[^\s'\":,;)]*")


class Refused(Exception):
    """No report can be made at all."""


def sha(value):
    if not isinstance(value, (bytes, str)):
        value = json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(value.encode() if isinstance(value, str) else value).hexdigest()


def folders():
    """This checkout and the home folder. A home that is `/`, as in a container, is no name of anything."""
    home = os.path.expanduser("~")
    return [f for f in (str(ROOT), home) if len(Path(f).parts) > 1 and Path(f).is_absolute()]


def public(e):
    """A message without the folders of this machine, since CI shows it to everybody."""
    text = f"{Path(e.filename).name}: {e.strerror}" if isinstance(e, OSError) and e.filename else str(e)
    for f in folders():
        text = text.replace(f + os.sep, "").replace(f, ".")
    return OWN.sub("(a path of this machine)", text)


def words(text):
    return " ".join(text.split())


# ---- the inputs ----

def run(*command):
    p = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=ROOT)
    return p.returncode, p.stdout, p.stderr


def git(*args):
    code, out, _ = run("git", *args)
    if code:
        raise Refused(f"git {args[0]} failed")
    return out.strip()


def tracked():
    return set(git("ls-files", "-z").split("\0")) - {""}


def source():
    # A setting of the user can hide new files from `git status`.
    return {"revision": git("rev-parse", "HEAD"), "clean": not git("status", "--porcelain", "--untracked-files=all")}


def host():
    system = {"Darwin": "macos"}.get(platform.system(), platform.system().lower())
    return system + "-" + {"arm64": "aarch64", "amd64": "x86_64"}.get(platform.machine().lower(), platform.machine().lower())


def read_graph(theorems):
    """What scripts/specgraph.lean found. It reads .olean files, so the build has to be that of the sources."""
    code, out, err = run("lake", "build", "--no-build")
    if code:
        raise Refused("the build is not up to date; run `lake build` first")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "graph"
        code, out, err = run("lake", "env", "lean", "--run", "scripts/specgraph.lean", "--report", str(path), *theorems)
        if not path.exists() or not re.search(r"^specgraph: \d+ specs checked", out, re.M):
            raise Refused("scripts/specgraph.lean gave no graph\n" + err)
        return parse_graph(path.read_text(encoding="utf-8"))


def parse_graph(text):
    graph = {"specs": [], "constants": {}, "capabilities": []}
    for row in map(json.loads, text.splitlines()):
        if "spec" in row:
            graph["specs"].append(row)
        elif "constant" in row:
            # The text can be long, and only its hash is needed.
            graph["constants"][row["constant"]] = {"module": row["module"], "sha": sha(row["text"]), "uses": row["uses"]}
        else:
            graph["capabilities"] = row["capabilities"]
    return graph


def read_map(text):
    """The rows of docs/property-map.md. scripts/check-property-map.py checks the page itself."""
    rows = {}
    for line in text.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if line.startswith("| ") and len(cells) == 5 and re.fullmatch(r"[A-Z]-\d+", cells[0]):
            if cells[0] in rows:
                raise Refused(f"docs/property-map.md has two rows for {cells[0]}")
            rows[cells[0]] = {"promise": cells[1], "verdict": cells[2],
                              "statements": re.findall(r"`([^`]+)`", cells[3]), "rest": cells[4]}
    return rows


def read_suites(wanted):
    """The wanted suites, with the literal names of the tests in the file of each. A comment is no test, and neither is
    `expect "name" true`. `runs` says whether the test program has the suite in its list. What a test does is not
    read: that it tests what its name says is a part of the review."""
    code = runpy.run_path(str(ROOT / "scripts/hygiene.py"))["strip_code"]  # Keeps every place in the text.
    listed = set(re.findall(r"(?:\bTests\.)?\b([\w.]+\.suite)\b", code((ROOT / "Tests/Registry.lean").read_text(encoding="utf-8"))
                            .partition("def registry")[2]))
    suites = {}
    for path in sorted((ROOT / "Tests").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        found = [m for m in re.finditer(r'def suite\b[^"]*"([^"]+)"', text) if m[1] in wanted]
        bare = code(text) if found else ""
        for m in found:
            if bare.startswith("def suite", m.start()):
                own = {".".join(path.relative_to(ROOT / "Tests").with_suffix("").parts),
                       *re.findall(r"^namespace Tests\.(\S+)", bare[:m.start()], re.M)[-1:]}
                tests = re.finditer(r'\b(?:expect|check)\s+"((?:[^"\\]|\\.)*)"(?!\s*\(?\s*true\s*\)?\s*$)', text, re.M)
                suites.setdefault(m[1], []).append({
                    "file": path.relative_to(ROOT).as_posix(), "runs": any(f"{n}.suite" in listed for n in own),
                    "tests": [t[1] for t in tests if not bare[t.start()].isspace()]})
    return suites


LEAN = re.compile(r"""(?P<string>(?<!\w)r(?P<h>\#*)".*?"(?P=h)|"(?:[^"\\]|\\.)*")|(?P<char>(?<![\w'])'(?:\\.[^'\n]*|[^\\'\n])')"""
                  r"|(?P<line>--[^\n]*)|(?P<block>/-)", re.S)


def without_comments(text):
    """Lean source without comments, empty lines and blanks at the end of a line. The rest of the white space stays, since
    indentation has a meaning in Lean. Inside the braces of an interpolated string nothing is dropped: a `--` there can
    be a part of a string, and what follows it is code."""
    out, code, i, depth = [], "", 0, 0

    def tidy(s):
        return re.sub(r"\n(?:[ \t]*\n)+", "\n", re.sub(r"[ \t]+(?=\n)", "", s))
    while m := LEAN.search(text, i):
        code, i = code + text[i:m.start()], m.end()
        if m["string"]:
            for c in m["string"]:
                depth = depth + 1 if c == "{" else max(0, depth - 1) if c == "}" else depth
            out, code = [*out, tidy(code), m["string"]], ""
        elif m["char"] or depth:
            code += m[0]
        else:
            if m["block"]:
                level = 1
                while level and (e := re.compile(r"/-|-/").search(text, i)):
                    level, i = level + (1 if e[0] == "/-" else -1), e.end()
            if not code.endswith((" ", "\n")) and not text[i:i + 1].isspace():
                code += " "
            elif not code.endswith("\n") and code.strip(" "):
                i += len(text[i:]) - len(text[i:].lstrip(" "))
                code = code.rstrip(" ") + " "
    return "".join([*out, tidy(code + text[i:])]).strip() + "\n"


def read_test_files(suites, names):
    """The files that make each suite what it is, with their hashes. For a suite of the test program: its file and every
    file under Tests/ that this one imports, directly or not, whether or not a denial test uses it. For a script: the
    script and the files and folders of scripts/ and Tests/ that it names, and the same for each scripts/test-* among them.
    Comments count in everything but Lean, because in a script a `#` can also be a line of C."""
    known, found = tracked(), {}
    for name in sorted(names):
        script = f"scripts/{name}.sh"
        todo, files = [f["file"] for f in suites.get(name, [])] + [script] * (script in known), {}
        while todo:
            file = todo.pop()
            if file in files or not (ROOT / file).is_file():
                continue
            data = (ROOT / file).read_bytes()
            if file.endswith(".lean"):
                text = without_comments(data.decode("utf-8").replace("\r\n", "\n"))
                files[file] = sha(text)
                todo += [m.replace(".", "/") + ".lean" for m in re.findall(r"\bimport\s+(?:all\s+)?(Tests\.[\w.]+)", text)]
            else:
                files[file] = sha(data)
                if file == script or file.startswith("scripts/test-"):
                    for path in re.findall(r"(?<![\w/])(?:scripts|Tests)/[\w./-]+", data.decode("utf-8", "replace")):
                        path = path.rstrip("./")
                        todo += [path] if path in known else [k for k in known if k.startswith(path + "/")]
        found[name] = files
    return found


def read_files(names):
    """The files that the claims name under `files`, with their hashes, or None for one that this checkout does not have.
    As for the tests, comments count in everything but Lean."""
    known, found = tracked(), {}
    for name in sorted(names):
        path = ROOT / name
        data = path.read_bytes() if name in known and path.is_file() else None
        if data is not None and name.endswith(".lean"):
            data = without_comments(data.decode("utf-8").replace("\r\n", "\n"))
        found[name] = None if data is None else sha(data)
    return found


def outcome(name):
    """Runs one check of the table: its status, and what it says about single tests."""
    kind = next(k for k in CHECKS if name in CHECKS[k])
    command, line = CHECKS[kind][name]
    try:
        code, out, err = run(*command)
    except OSError:
        code, out, err = 127, "", ""
    if code == 0:
        status = "passed" if re.search(line, out + "\n" + err, re.M) else "skipped"
    else:
        status = "failed"
    entry = {"check": name, "status": status}
    if name == "tests":
        entry["suites"] = sorted(re.findall(r"^(\S+): ok$", out, re.M))
    if name == "test-restricted":
        entry["denied"] = sorted(set(re.findall(r"^  refused after the seal, on both threads: (.*?) \[[^]]*\]$", out, re.M)))
    return entry, out + err


def verify_installation(folder, evidence, program=None):
    """What scripts/profile-evidence.py says about an installation, without its paths."""
    try:
        data = Path(evidence).read_bytes()
    except OSError:
        return {"status": "refused", "why": ["schema"]}
    with tempfile.TemporaryDirectory() as d:  # The file that is verified is the file that is quoted.
        copy = Path(d) / "evidence.json"
        copy.write_bytes(data)
        code, out, _ = run(*(program or [*PY, "scripts/profile-evidence.py"]), "verify", str(folder), str(copy))
    if code == 3 and "not pinned: " in out and "refused: " not in out:
        return {"status": "not pinned", "why": []}
    if code != 0 or not re.search(r"^profile-evidence: ACCEPTED ", out, re.M) or "refused: " in out:
        found = {m if m in KINDS else "other" for m in re.findall(r"^refused: ([a-z ]+):", out, re.M)}
        return {"status": "refused", "why": sorted(found or {"other"})}
    e = json.loads(data)
    return {"status": "accepted", "why": [], "revision": e["source"]["commit"], "policy": e["policy"],
            "launcher": e["files"]["launcher"]["sha256"], "program": e["files"]["program"]["sha256"]}


def read_results(paths):
    unique = runpy.run_path(str(ROOT / "scripts/check-claims.py"))["unique_object"]
    entries = []
    for path in paths:
        try:
            data = json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)
            if data["schema"] != 1:
                raise ValueError
            for e in data["results"]:
                if e.keys() - {"suites", "denied"} != {"check", "status", "revision", "platform", "toolchain"} \
                        or not all(isinstance(v, str) for k, v in e.items() if k not in ("suites", "denied")) \
                        or not all(isinstance(e.get(k, []), list) for k in ("suites", "denied")) \
                        or e["status"] not in ("passed", "skipped", "failed"):
                    raise ValueError
                entries.append(e)
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            raise Refused("a file of results cannot be read or has another form") from None
    return entries


def known_revision(revision):
    """Is it in the history of this checkout? None if a shallow clone cannot say."""
    code, _, _ = run("git", "merge-base", "--is-ancestor", revision, "HEAD")
    return True if code == 0 else None if code != 1 and git("rev-parse", "--is-shallow-repository") == "true" else False


def collect(args):
    """Everything that `build` joins, read once."""
    registry = runpy.run_path(str(ROOT / "scripts/check-claims.py"))["load_registry"](args.registry)
    claims = registry["claims"]
    theorems = sorted({t for c in claims.values() for t in c["evidence"]["lean"]["theorems"]})
    live = ["capability-coverage"]
    if args.platform == host() == "linux-aarch64":  # The filters are those of that system.
        live.append("profile-evidence-policy")
    before = source()
    with ThreadPoolExecutor() as pool:
        graph = pool.submit(read_graph, theorems)
        checks = [pool.submit(outcome, name) for name in live]
        installation = pool.submit(verify_installation, *args.installation) if args.installation else None
        graph, checks = graph.result(), [c.result()[0] for c in checks]
        installation = installation.result() if installation else None
    if source() != before:
        raise Refused("the checkout changed in the meantime")
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    # The inventory is read from the source, which is the same for every platform. The policy ran for this one only.
    here = {"revision": before["revision"], "platform": args.platform, "toolchain": toolchain}
    names = {s for c in claims.values() for s in c["evidence"]["tests"]["suites"]}
    suites = read_suites(names)
    policies = {}
    for name in sorted({c["evidence"]["deployment"]["policy"] for c in claims.values()} - {None}):
        if (ROOT / name).is_file():
            data = (ROOT / name).read_bytes()
            policies[name] = {**json.loads(data), "sha256": sha(data)}
    with open(ROOT / "specs.csv", encoding="utf-8", newline="") as f:
        primary = [(r[3], r[2]) for r in csv.reader(f) if len(r) == 4 and r[3].startswith("LeanGtk.")]
    return {
        "registry": registry, "graph": graph, "source": before, "platform": args.platform, "toolchain": toolchain,
        "primary": primary, "map": read_map((ROOT / "docs/property-map.md").read_text(encoding="utf-8")),
        "suites": suites, "test_files": read_test_files(suites, names),
        "files": read_files({f for c in claims.values() for f in c["files"]}),
        "results": read_results(args.results),
        "live": [{**c, **here} for c in checks], "installation": installation, "policies": policies,
        "revisions": {r: known_revision(r) for r in sorted({c["revision"] for c in claims.values()} | {
            c["text_review"]["revision"] for c in claims.values() if c["text_review"] != "pending"})},
        "documents": {r["document"]: sha((ROOT / r["document"]).read_bytes()) if (ROOT / r["document"]).is_file() else None
                      for r in registry["manual_reviews"].values()},
    }


# ---- the join ----

def resolve(name, names):
    """The one full name that a name means: itself, or the only one that ends with it."""
    hits = [n for n in names if n == name] or sorted(n for n in names if n.endswith("." + name))
    if len(hits) == 1:
        return hits[0], None
    return None, f"{name} is ambiguous: {', '.join(hits)}" if hits else f"there is no {name}"


def place(p):
    return {"name": p["name"], "file": p["module"].replace(".", "/") + ".lean", "line": p["line"]}


def by_proof(graph):
    """The spec of each proof name. A name with two specs, or a spec with two proofs, has several rows."""
    found = {}
    for s in graph["specs"]:
        for p in s["proofs"]:
            found.setdefault(p["name"], []).append(s)
    return found


def fingerprint(claim, x):
    """What a reviewer of the claim relied on. It changes with the words, the evidence that the claim names, the statements,
    their docstrings and labels, any definition of this project that a statement reaches, the axioms, the files of the
    tests, the files that the claim lists (scripts of static checks, C code, the start of a program), the toolchain (which stands for Lean's own definitions) and the policy. It does not change with a proof, another
    comment in Lean, a bound name or a place in a file."""
    proofs, constants = by_proof(x["graph"]), x["graph"]["constants"]
    theorems, todo, roots = {}, [], set()
    for name in sorted(claim["evidence"]["lean"]["theorems"]):
        rows = proofs.get(name, [])
        if len(rows) != 1 or rows[0]["spec"]["name"] not in constants:
            return None
        spec = rows[0]["spec"]["name"]
        roots.add(spec)
        todo.append(spec)
        theorems[name] = {"statement": constants[spec]["sha"], "axioms": sorted(rows[0]["axioms"]),
                          "label": rows[0]["kind"], "docstring": sha(words(rows[0]["doc"]))}
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo += constants[name]["uses"]
    modules = {}
    for name in sorted(seen - roots):
        modules.setdefault(constants[name]["module"], []).append([name, constants[name]["sha"]])
    full = {m: sha(rows) for m, rows in sorted(modules.items())}
    policy = claim["evidence"]["deployment"]["policy"]
    parts = {"claim": sha({k: v for k, v in claim.items() if k != "text_review"}), "toolchain": x["toolchain"],
             "theorems": theorems, "definitions": full,
             "tests": {f: h for s in claim["evidence"]["tests"]["suites"] for f, h in x["test_files"].get(s, {}).items()},
             "files": {f: x["files"].get(f) or "" for f in claim["files"]},
             "policy": x["policies"].get(policy, {}).get("sha256") if policy else None}
    # The short hashes only tell a reader where to look. `total` decides.
    return {"total": sha(parts), **parts, **{k: {n: h[:16] for n, h in parts[k].items()} for k in ("definitions", "tests", "files")}}


def changes(old, new):
    """Where two fingerprints differ: (refused?, words). What a statement or the claim says is refused until somebody reads
    it again. A test, a listed file or a description that somebody edited only leaves the claim without its review, so it is unknown."""
    for what in hard_changes(old, new):
        yield True, what
    for t in sorted(old["theorems"].keys() & new["theorems"].keys()):
        for part in ("docstring", "label"):
            if old["theorems"][t][part] != new["theorems"][t][part]:
                yield False, f"the {part} of the statement of {t}"
    for f in sorted(old["tests"].keys() | new["tests"].keys()):
        if old["tests"].get(f) != new["tests"].get(f):
            yield False, f"the test file {f}"
    for f in sorted(old["files"].keys() | new["files"].keys()):
        if old["files"].get(f) != new["files"].get(f):
            yield False, f"the file {f}"


def hard_changes(old, new):
    if old["claim"] != new["claim"]:
        yield "the words, the scope or the list of evidence of the claim"
    if old["toolchain"] != new["toolchain"]:
        yield "the toolchain, and with it Lean's own definitions"
    for t in sorted(old["theorems"].keys() | new["theorems"].keys()):
        a, b = old["theorems"].get(t), new["theorems"].get(t)
        if not a or not b:
            yield f"the list of theorems: {t}"
            continue
        if a["statement"] != b["statement"]:
            yield f"the statement of {t}"
        if sorted(a["axioms"]) != b["axioms"]:
            yield f"the axioms of {t}"
    for m in sorted(old["definitions"].keys() | new["definitions"].keys()):
        if old["definitions"].get(m) != new["definitions"].get(m):
            yield f"a definition in {m.replace('.', '/')}.lean that a statement uses"
    if old["policy"] != new["policy"]:
        yield "the policy"


def reviewer(record):
    return f"{'a person' if record['kind'] == 'person' else 'a model'} ({record['by']}) on {record['date']}"


def covers(claimed, target):
    return target in HOSTS and (claimed in ("lean", target) or target.startswith(claimed + "-"))


class Judge:
    """One claim against the inputs. `source` are the findings that hold for every build of this commit, and `build`
    those about one build, platform or installation. Each is (refused?, reason)."""

    def __init__(self, key, claim, x):
        self.key, self.claim, self.x, self.evidence = key, claim, x, claim["evidence"]
        self.source, self.build = [], []

    def refuse(self, reason, where=None):
        (self.source if where is None else where).append((True, reason))

    def unknown(self, reason, where=None):
        (self.source if where is None else where).append((False, reason))

    def required(self, category, names):
        """The names to check. A kind of evidence that is unknown but names something is still open."""
        group = self.evidence[category]
        if group["status"] == "required":
            return group[names]
        for name in group[names]:
            self.unknown(f"{category}: {name} is not there yet")
        return []

    def scope(self):
        c, x = self.claim, self.x
        for f in c["files"]:
            if not x["files"].get(f):
                self.refuse(f"files: there is no file {f}")
        if (c["platform"], c["backend"]) not in TARGETS.get((c["application"], c["profile"]), ()):
            self.refuse(f"scope: {c['application']} with the profile {c['profile']} does not exist for "
                        f"{c['platform']} and {c['backend']}")
        if not covers(c["platform"], x["platform"]):
            self.unknown(f"scope: nothing is known here about {x['platform']}", self.build)
        if not x["source"]["clean"]:
            self.unknown("source: this checkout is not a clean commit", self.build)
        revisions = [c["revision"]] + ([c["text_review"]["revision"]] if c["text_review"] != "pending" else [])
        for r in revisions:
            if x["revisions"].get(r) is False:
                self.refuse(f"revision: {r} is not in the history of this source")
            elif x["revisions"].get(r) is None:  # Not in `source`: the pages are the same in a shallow clone.
                self.unknown(f"revision: this shallow clone cannot say whether {r} is in its history", self.build)

    def properties(self):
        c, x, out = self.claim, self.x, []
        specs = {s["spec"]["name"]: s for s in x["graph"]["specs"]}
        cited = " ".join(s["doc"] for t in self.evidence["lean"]["theorems"] for s in by_proof(x["graph"]).get(t, []))
        for name in c["properties"]:
            row = x["map"].get(name)
            if not row or row["verdict"] not in SAID:
                self.refuse(f"property: {name} has no usable row in docs/property-map.md")
                continue
            found = []
            for statement in row["statements"]:
                full, problem = resolve(statement, specs)
                if problem:
                    self.refuse(f"property: {name} in docs/property-map.md: {problem}")
                else:
                    found.append({"kind": specs[full]["kind"], **place(specs[full]["spec"])})
            if self.evidence["lean"]["status"] == "required" and not re.search(rf"(?<!\w){name}(?!\d)", cited):
                self.refuse(f"property: no theorem of the claim cites {name}")
            out.append({"id": name, "promise": row["promise"], "verdict": row["verdict"], "rest": row["rest"],
                        "statements": found})
        for name in c["capabilities"]:
            if name not in x["graph"]["capabilities"]:
                self.refuse(f"capability: the inventory has no class {name}")
        return out

    def lean(self):
        x, out = self.x, []
        proofs, primary = by_proof(x["graph"]), {}
        for name, text in x["primary"]:
            primary.setdefault(name, []).append(text)
        for name in self.required("lean", "theorems"):
            rows = proofs.get(name, [])
            if len(rows) != 1:
                _, problem = resolve(name.removeprefix("LeanGtk.Proofs."), [n for n in proofs if n != name])
                self.refuse(f"lean: {name} proves {len(rows)} statements" if rows else
                            f"lean: no proof {name}" + (f" ({problem})" if problem and "ambiguous" in problem else ""))
                continue
            s = rows[0]
            for e in s["errors"]:
                self.refuse(f"lean: {e}")
            text = words(re.sub(r"^(PRIMARY|SECONDARY) SPEC\b", "", s["doc"]))
            if primary.get(name, []) != ([text] if s["kind"] == "PRIMARY" else []):
                self.refuse(f"lean: specs.csv does not say what the statement of {name} says")
            out.append({"kind": s["kind"], "description": text, "statement": place(s["spec"]),
                        "proof": place(next(p for p in s["proofs"] if p["name"] == name)), "axioms": s["axioms"]})
        return out

    def result(self, name, category):
        """The result of a check for this source and this platform. None if there is none."""
        x = self.x
        if name not in CHECKS[category]:
            self.refuse(f"{category}: there is no check {name}")
            return None
        entries = [e for e in x["live"] if e["check"] == name] or [e for e in x["results"] if e["check"] == name]
        wanted = {"revision": x["source"]["revision"], "platform": x["platform"], "toolchain": x["toolchain"]}
        fresh = [e for e in entries if all(e[k] == v for k, v in wanted.items())]
        if len(fresh) > 1:
            self.refuse(f"{category}: {name} has {len(fresh)} results", self.build)
        elif not fresh and entries:
            other = [k for k, v in wanted.items() if all(e[k] != v for e in entries)]
            self.refuse(f"{category}: the result of {name} is from another {' and another '.join(other or ['build'])}", self.build)
        elif not fresh:
            self.unknown(f"{category}: no result of {name}", self.build)
        elif fresh[0]["status"] == "passed" or name == "tests":
            return fresh[0]  # The test program says for each suite whether it passed. Another suite is another matter.
        elif fresh[0]["status"] == "skipped":
            self.unknown(f"{category}: {name} was skipped", self.build)
        else:
            self.refuse(f"{category}: {name} failed", self.build)
        return None

    def static(self):
        return [{"check": n, "passed": self.result(n, "static") is not None} for n in self.required("static", "checks")]

    def tests(self):
        x, out, results = self.x, [], {}
        denials = {}
        for d in self.evidence["tests"]["denials"]:
            denials.setdefault(d["suite"], []).append(d["test"])
        for name in self.required("tests", "suites"):
            files, script = x["suites"].get(name, []), name in CHECKS["tests"] and name != "tests"
            wanted, passed = denials.get(name, []), False
            if len(files) + script != 1:
                self.refuse(f"tests: {name} is ambiguous" if files else f"tests: there is no suite {name}")
                continue
            check = name if script else "tests"
            if check not in results:
                results[check] = self.result(check, "tests")
            result = results[check]
            if script:
                for test in wanted:
                    if test not in self.policy().get("tests", {}).get("attacks", []):
                        self.refuse(f"tests: the policy asks for no denial test \"{test}\" of {name}")
                    elif result and test not in result.get("denied", []):
                        self.refuse(f"tests: {name} did not say that \"{test}\" was denied", self.build)
                passed = result is not None
            else:
                if not files[0]["runs"]:
                    self.refuse(f"tests: {name} is not in the list of Tests/Registry.lean")
                for test in wanted:
                    if files[0]["tests"].count(test) != 1:
                        self.refuse(f"tests: {files[0]['file']} has {files[0]['tests'].count(test)} tests \"{test}\"")
                passed = result is not None and name in result.get("suites", [])
                if result and not passed:
                    self.refuse(f"tests: {name} failed or did not run", self.build)
            out.append({"suite": name, "file": f"scripts/{name}.sh" if script else files[0]["file"],
                        "denials": wanted, "passed": passed})
        return out

    def manual(self):
        out, records = [], self.x["registry"]["manual_reviews"]
        for name in self.required("manual", "reviews"):
            r = records.get(name)
            if not r:
                self.refuse(f"manual: there is no record of the review {name}")
            elif self.x["documents"].get(r["document"]) != r["sha256"]:
                self.refuse(f"manual: {r['document']} changed since the review {name}")
            else:
                if r["kind"] != "person":
                    self.unknown(f"manual: only a model made the review {name}")
                out.append({"review": name, "document": r["document"], "by": reviewer(r)})
        return out

    def policy(self):
        return self.x["policies"].get(self.evidence["deployment"]["policy"], {})

    def deployment(self):
        controls = self.required("deployment", "controls")
        if not controls:
            return []
        c, p, i = self.claim, self.policy(), self.x["installation"]
        if (p.get("program"), p.get("platform"), p.get("backend")) != (c["application"], c["platform"], c["backend"]):
            self.refuse("deployment: the policy is about another program, platform or backend")
        for name in controls:
            if name not in CONTROLS:
                self.refuse(f"deployment: nothing checks the control {name}")
        accepted = False
        if i is None:
            self.unknown("deployment: no evidence for an installation was given", self.build)
        elif i["status"] == "refused":
            self.refuse(f"deployment: profile-evidence.py refuses the installation ({', '.join(i['why'])})", self.build)
        elif i["status"] != "accepted":
            self.unknown("deployment: the files of the installation can be changed by others than root", self.build)
        elif (i["revision"], i["policy"]) != (self.x["source"]["revision"], p.get("sha256")):
            self.refuse("deployment: the evidence is about another commit or another policy", self.build)
        else:
            accepted = True
        return [{"control": name, "enforced": accepted and name in CONTROLS} for name in controls]

    def review(self, now):
        r = self.claim["text_review"]
        if r == "pending":
            self.unknown("review: nobody has reviewed the sentence")
            return "Nobody has reviewed this sentence."
        if now is None:
            self.refuse("review: what was reviewed cannot be found any more")
        elif r["fingerprint"]["total"] != now["total"]:
            for bad, what in list(changes(r["fingerprint"], now)) or [(True, "something that the parts do not show")]:
                (self.refuse if bad else self.unknown)(f"review: changed since the review: {what}")
        if r["kind"] != "person":
            self.unknown("review: only a model has reviewed the sentence, and no person")
        return f"The sentence was reviewed by {reviewer(r)}, at commit {r['revision']}."

    def report(self):
        c = self.claim
        self.scope()
        now = fingerprint(c, self.x)
        parts = {"lean": self.lean(), "static": self.static(), "tests": self.tests(), "manual": self.manual(),
                 "deployment": self.deployment()}
        reviewed = self.review(now)
        if all(group["status"] == "unknown" for group in self.evidence.values()):
            self.unknown("evidence: the claim names nothing that a check could confirm")
        return {
            "question": c["question"], "sentence": c["answer"], "sentence_review": reviewed,
            "scope": {k: c[k] for k in ("application", "profile", "platform", "backend", "operation")},
            "stated_at": c["revision"], "permitted_differences": c["permitted_differences"], "exclusions": c["exclusions"],
            "dependencies": sorted(c["dependencies"]), "files": sorted(c["files"]), "capabilities": c["capabilities"], "properties": self.properties(),
            "evidence": {k: {"status": c["evidence"][k]["status"], "found": v, "open": sorted(
                c["evidence"][k][NAMES[k]] if c["evidence"][k]["status"] == "unknown" else [])} for k, v in parts.items()},
            # Never to be read as the fingerprint of a review: that one is in the registry.
            "fingerprint_now": now and {"total": now["total"], "same_as_reviewed": c["text_review"] != "pending"
                                        and c["text_review"]["fingerprint"]["total"] == now["total"]},
        }


def status_of(findings):
    return "refused" if any(bad for bad, _ in findings) else "unknown" if findings else "supported"


def build(x):
    """The report from the inputs alone: no clock, no files, no environment."""
    claims = x["registry"]["claims"]
    out, findings = {}, {}
    for key in sorted(claims):
        judge = Judge(key, claims[key], x)
        out[key] = judge.report()
        findings[key] = (judge.source, judge.build)
    # A gap in what a claim depends on is a gap of the claim, so `gaps` follows the dependencies too.
    gaps = {key: [f"{p['id']} is {SAID[p['verdict']]}" for p in r["properties"] if p["verdict"] != "PROVED"]
            for key, r in out.items()}
    done = set()
    while len(done) < len(claims):  # The registry has no cycle, so each round finishes one.
        for key in sorted(set(claims) - done):
            if set(claims[key]["dependencies"]) <= done:
                for d in sorted(claims[key]["dependencies"]):
                    for part in (0, 1):
                        state = status_of(findings[d][part])
                        if state != "supported":
                            findings[key][part].append((False, f"dependency: {d} is {state}"))
                    if gaps[d]:
                        gaps[key].append(f"{d} is a part of promises that are not all proved")
                done.add(key)
    for key, r in out.items():
        both = findings[key][0] + findings[key][1]
        status = status_of(both)
        if status == "supported" and gaps[key]:
            status = "supported in part"
        r["status"], r["limits"] = status, gaps[key]
        r["answer"] = r["sentence"] if status.startswith("supported") else "unknown"
        for name, found in zip(("source", "build"), findings[key]):
            r[name] = {"status": status_of(found), "refused": sorted({t for bad, t in found if bad}),
                       "missing": sorted({t for bad, t in found if not bad})}
    specs = x["graph"]["specs"]
    problems = sorted(f"lean: {e}" for s in specs for e in s["errors"])
    wanted = sorted((p["name"], words(re.sub(r"^PRIMARY SPEC\b", "", s["doc"]))) for s in specs if s["kind"] == "PRIMARY"
                    for p in s["proofs"])
    if wanted != sorted(x["primary"]):
        problems.append("lean: specs.csv is not what the primary statements say")
    installation = x["installation"]
    return {"schema": 1, "note": NOTE, "claims": out, "problems": problems,
            "build": {**x["source"], "platform": x["platform"], "supported_platform": x["platform"] in HOSTS,
                      "toolchain": x["toolchain"], "installation": installation or "no evidence given",
                      "statements": {k: sum(s["kind"] == k for s in specs) for k in ("PRIMARY", "SECONDARY")}}}


def refused(report):
    return bool(report["problems"]) or any(c["status"] == "refused" for c in report["claims"].values())


def stable(report):
    """The part that is the same for every build of the same registry, statements and pages, for the committed pages: no
    platform, result, installation, line number or fingerprint. Its answer supposes a build that passed its checks."""
    def strip(v):
        if isinstance(v, dict):
            return {k: strip(w) for k, w in v.items() if k not in ("line", "passed", "enforced", "statements", "rest")}
        return [strip(w) for w in v] if isinstance(v, list) else v
    claims = {}
    for key, c in report["claims"].items():
        state = c["source"]["status"]
        if state == "supported" and c["limits"]:
            state = "supported in part"
        new = {k: v for k, v in c.items() if k not in ("build", "source", "fingerprint_now", "status", "answer", "sentence")}
        shown = state.startswith("supported")
        claims[key] = {**new, "status": state, "answer": c["sentence"] if shown else "unknown",
                       "proposed_sentence": None if shown else c["sentence"],
                       "refused": c["source"]["refused"], "missing": c["source"]["missing"]}
    return strip({"schema": report["schema"], "note": report["note"], "claims": claims,
                  "applies_to": "a build of these sources that passed the named checks, on a platform of the scope. "
                                "For every other build each answer is unknown."})


def private(report):
    """Why the report cannot leave this machine, or None."""
    text = json.dumps(report, ensure_ascii=False)
    if any(f in text for f in folders()) or OWN.search(text):
        return "a path of this machine"
    try:
        user = getpass.getuser()
    except (OSError, KeyError):  # A container can run as a number without a name.
        user = ""
    names = {user, socket.gethostname()} - {"root", "localhost", ""}
    # Only this part comes from the machine. The rest is public source, where a word such as "lean" is no name.
    installation = report["build"]["installation"]
    local = json.dumps([report["build"]["platform"], installation if isinstance(installation, dict) else None])
    if any(re.search(rf"(?<![\w-]){re.escape(n)}(?![\w-])", local) for n in names):
        return "a name of this machine or its user"
    return None


# ---- the pages ----

# For a reader who is no programmer: what each name is, and where it leads.
PLACES = {"lean": "Any system that lean-gtk supports, since this is about one part of the program code", "linux": "Linux",
          "linux-aarch64": "Linux on a 64-bit ARM processor", "macos": "macOS", "windows": "Windows"}
SCREENS = {"x11": "with an X11 display", "wayland": "with a Wayland display"}
WHAT = {
    "check-hygiene": ("A scan of the source and of the compiled code for forbidden constructs", "scripts/check-hygiene.sh"),
    "envscan": ("A scan of the compiled code for forbidden constructs and calls", "scripts/envscan.lean"),
    "check-specs": ("A check that each statement has exactly one proof", "scripts/check-specs.sh"),
    "capability-coverage": ("A check that every kind of request is on the reviewed list", "scripts/test-capability-coverage.py"),
    "profile-evidence-policy": ("A check that the rules of the sandbox are those of the source", "docs/restricted-policy.json"),
    "test-sealed-hello": ("Starts of the sealed program, also with each step made to fail", "scripts/test-sealed-hello.sh"),
    "test-restricted": ("Attacks on the sandbox, each with a control", "scripts/test-restricted.sh"),
    "sanitize": ("The C code under memory checks", "scripts/sanitize.sh"),
    "test-profile-evidence": ("Exchanged files, which must be noticed", "scripts/test-profile-evidence.sh"),
    "native-call-paths": ("reading every way into native code", None),
    "display-and-broker-access": ("reading what the display and other services could do for the program", None),
    "artifact-identity": ("the installed files are exactly the tested ones", None),
    "root-owned-installation": ("only the administrator can change them", None),
    "device-denial": ("the system refuses to open a device", None),
    "inherited-handles": ("the program gets no open device from the one that starts it", None),
    "broker-denial": ("the program cannot reach another service that could open one", None),
}
KIND = {"lean": "Proof", "static": "Automatic check of the code", "tests": "Test", "manual": "Review by a person",
        "deployment": "Enforced by the installation"}
HEAD = """\
# What can this program do to me?

<!-- Written by scripts/security-report.py --write from docs/security-claims.json. Do not edit. -->

This page answers a few questions about programs made with lean-gtk. Each answer is one sentence, with its exceptions
beside it and links to what it rests on. [security.json](security.json) says the same for programs, and
[safety.md](safety.md) says more.

## Read this first

* **An answer is about one program, one system and one kind of display.** For every other system, for a changed program
  and for a build that did not pass its checks, the answer is "unknown".
* **"Unknown" does not mean "no", and it does not mean "yes".** It means that nobody has shown it.
* **No proof certifies an English sentence.** A proof is about a statement in the language Lean. That a sentence here says
  no more than its evidence is the judgment of a person. Each answer says who made it and when. Without that person the
  answer is "unknown", and the sentence is only a proposal.
* **A review is about what the person saw.** That is the sentence with its exceptions, the statements with their
  descriptions, the definitions that they use, the files of the tests that are named, and the files that the answer lists:
  the scripts that check the code and, for a program, the file that starts it and its C code. When one of these changes,
  the answer is gone until a person looks again. A changed proof or a comment in Lean code is no such change.
* **Some things cannot be detected here.** A computer program that calls itself a person in a review looks like a person.
  Results of checks and reviews carry no signature, so somebody who invents them with care is not found out. They are worth
  as much as the people and the way by which they came.

| Word | Meaning |
|---|---|
| supported | Everything that the answer names is there, and a person reviewed the sentence. |
| supported in part | The same. But the sentence is a part of a larger promise, and the whole promise is not proved. |
| unknown | Something is missing: the review, a test, or what only your own installation can show. Or a test, a listed file or a description changed after the review. |
| refused | The evidence does not fit the sentence, or the sentence, a statement or a definition changed after the review. Do not rely on it. |

"""
TAIL = """\
## What you cannot conclude

* Nothing here is about a program that is not named, also if it uses lean-gtk. Ask its makers.
* Nothing here is about another program on your computer, or about one that somebody changed.
* A question that is not on this page has the answer "unknown".
* Lean, the operating system, the display server and the C code between them are trusted. [safety.md](safety.md) lists them.

## Ask about your own build

This page cannot know your build. In a copy of the source, after `lake build`:

```sh
python3 -I scripts/security-report.py record RESULTS tests check-specs check-hygiene
python3 -I scripts/security-report.py --results RESULTS
```

The first command runs checks and writes down what they said. The second gives the answers for that build. For the sealed
program see [a pinned installation](restricted-linux.md#a-pinned-installation), and add `--installation SET EVIDENCE`.
"""


def plain(v):
    """Words of the registry and of the sources, so that they stay words on the page. Otherwise a sentence that ends in
    `<!--` hides its own exceptions."""
    if isinstance(v, dict):
        return {k: plain(w) for k, w in v.items()}
    return [plain(w) for w in v] if isinstance(v, list) else re.sub(r"([\\`*\[\]|<>&~$])", r"\\\1", v) if isinstance(v, str) else v


def link(path, text):
    return f"[{text}]({path[5:] if path.startswith('docs/') else '../' + path})"


def named(name):
    text, path = WHAT.get(name, (name, None))
    return link(path, text) if path else text


def answer(c):
    if c["status"].startswith("supported"):
        return c["answer"]
    if "review: nobody has reviewed the sentence" in c["missing"] and c["status"] == "unknown":
        return f"**Not reviewed yet: unknown.** Proposed sentence: “{c['proposed_sentence']}”"
    return f"**{c['status'].capitalize()}.** Sentence without enough evidence: “{c['proposed_sentence']}”"


def evidence_rows(c):
    e = c["evidence"]
    yield "lean", [link(t["proof"]["file"], f"`{t['proof']['name'].rsplit('.', 1)[-1]}`") + ", which says "
                   + link(t["statement"]["file"], "this")
                   + (" (a secondary statement, which only supports others)" if t["kind"] != "PRIMARY" else "") for t in e["lean"]["found"]]
    yield "static", [named(s["check"]) for s in e["static"]["found"]]
    yield "tests", [(named(s["suite"]) if s["suite"] in WHAT else link(s["file"], f"`{s['suite']}`"))
                    + ("; refusals tested: " + ", ".join(f"“{d}”" for d in s["denials"]) if s["denials"] else "") for s in e["tests"]["found"]]
    yield "manual", [link(m["document"], named(m["review"])) + f", by {m['by']}" for m in e["manual"]["found"]]
    yield "deployment", [named(d["control"]) for d in e["deployment"]["found"]]


def page(data, order):
    """docs/security.md from the stable part."""
    data = plain(data)
    out = [HEAD, "## The questions\n\n| Question | Short answer | Exceptions |\n|---|---|---|\n"]
    for key in order:
        c = data["claims"][key]
        out.append(f"| [{c['question']}](#{key.replace('.', '')}) | {answer(c)} | {' '.join(c['exclusions'])} |\n")
    out.append("\n")
    for key in order:
        c, s = data["claims"][key], data["claims"][key]["scope"]
        out.append(f"## {key}\n\n**{c['question']}**\n\n{answer(c)}\n\n**Exceptions.** {' '.join(c['exclusions'])}\n\n")
        out.append(f"* **Status:** {c['status']}. {c['sentence_review']}\n")
        out.append(f"* **About:** `{s['application']}`, `{s['profile']}`. {s['operation']}.\n")
        where = PLACES[s["platform"]] + (f", {SCREENS[s['backend']]}" if s["backend"] in SCREENS else "")
        out.append(f"* **System:** {where}. Everywhere else: unknown.\n")
        if c["permitted_differences"]:
            out.append(f"* **May still differ:** {' '.join(c['permitted_differences'])}\n")
        parts = [f"{p['id']}, “{p['promise']}”, {SAID[p['verdict']]}" for p in c["properties"]]
        out.append(f"* **Part of these promises** of the {link('docs/property-map.md', 'property map')}: {'; '.join(parts)}.\n")
        if c["dependencies"]:
            others = ", ".join(f"[{d}](#{d.replace('.', '')})" for d in c["dependencies"])
            out.append(f"* **Holds only together with:** {others}.\n")
        if c["files"]:
            out.append(f"* **A review also ends when one of these changes:** {', '.join(link(f, f'`{f}`') for f in c['files'])}.\n")
        for reason in c["refused"]:
            out.append(f"* **Refused:** {reason}.\n")
        for reason in c["missing"]:
            if reason.startswith("review: changed since the review: "):
                out.append(f"* **Changed since the review:** {reason[34:]}. A person has to look again.\n")
        out.append("\n| Evidence | What there is |\n|---|---|\n")
        for kind, found in evidence_rows(c):
            text = "<br>".join(found) or "None."
            if c["evidence"][kind]["open"]:
                text = "**Still missing:** " + "; ".join(map(named, c["evidence"][kind]["open"])) + "."
            if kind == "deployment" and found:
                text = (f"Only for an installation that {link('scripts/profile-evidence.py', 'this check')} accepts, "
                        f"{link('docs/restricted-linux.md#a-pinned-installation', 'as described here')}: " + "; ".join(found) + ".")
            out.append(f"| {KIND[kind]} | {text} |\n")
        out.append("\n")
    return "".join(out) + TAIL


def broken_links(text, folder):
    """Links of a page that lead nowhere in this repository, also those to a file that only this checkout has."""
    known = tracked()
    def headings(t):
        return {re.sub(r"[^\w\- ]", "", h.lower()).replace(" ", "-") for h in re.findall(r"^#+ (.*)$", t, re.M)}
    for target in re.findall(r"(?<!\\)\]\(([^)]*)\)", text):
        path, _, anchor = target.partition("#")
        file = folder / path
        if path and (not file.resolve().is_relative_to(ROOT) or not file.is_file()
                     or Path(os.path.normpath(file)).relative_to(ROOT).as_posix() not in known):
            yield target
        elif anchor and anchor not in headings(file.read_text(encoding="utf-8") if path else text):
            yield target


def pages(report, order):
    data = stable(report)
    text = page(data, order)
    # The page that --write makes next is no reason to stop.
    broken = [x for x in broken_links(text, ROOT / "docs") if x != "security.json"]
    if broken:
        raise Refused(f"docs/security.md would have links that lead nowhere: {', '.join(broken)}")
    return {"docs/security.md": text, "docs/security.json":
            json.dumps(data, indent=1, sort_keys=True, ensure_ascii=False) + "\n"}


def stale(wanted):
    return [n for n, text in wanted.items() if not (ROOT / n).is_file() or (ROOT / n).read_bytes() != text.encode()]


def show(report):
    b = report["build"]
    print(f"commit {b['revision']}{'' if b['clean'] else ', with changes'}, {b['platform']}")
    for problem in report["problems"]:
        print(f"REFUSED {problem}")
    for key, c in report["claims"].items():
        print(f"\n{key}: {c['question']}\n  {c['status']}. Answer: {c['answer']}")
        for limit in c["limits"]:
            print(f"  limit: {limit}")
        for exclusion in c["exclusions"]:
            print(f"  not included: {exclusion}")
        print(f"  {c['sentence_review']}")
        for part in ("source", "build"):
            for word in ("refused", "missing"):
                for reason in c[part][word]:
                    print(f"  {word}: {reason}")
    print("\n" + report["note"])


# ---- the commands ----

def record(path, names):
    known = {n for table in CHECKS.values() for n in table}
    if set(names) - known or len(set(names)) != len(names):
        raise Refused(f"choose each check once from: {', '.join(sorted(known))}")
    before = source()
    if not before["clean"]:
        raise Refused("results are for a commit, and this checkout has changes")
    here = {"revision": before["revision"], "platform": host(),
            "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()}
    path = Path(path)
    old = read_results([path]) if path.exists() else []
    failed = False
    for name in names:
        print(f"security-report: running {name}", file=sys.stderr, flush=True)
        entry, text = outcome(name)
        if source() != before:
            raise Refused("the checkout changed during the check")
        if entry["status"] == "failed":
            failed = True
            sys.stderr.write(public(text))
        old = [e for e in old if (e["check"], e["platform"]) != (name, here["platform"])] + [{**entry, **here}]
        old.sort(key=lambda e: (e["check"], e["platform"], e["revision"]))
        path.write_text(json.dumps({"schema": 1, "results": old}, indent=1, sort_keys=True) + "\n", encoding="utf-8")
        print(f"security-report: {name} {entry['status']}")
    return int(failed)


def review(x, key, by, kind):
    claim = x["registry"]["claims"].get(key)
    if claim is None:
        raise Refused("there is no such claim")
    if not x["source"]["clean"]:
        raise Refused("commit the other changes first: a review stands alone")
    now = fingerprint(claim, x)
    if now is None:
        raise Refused("a theorem of the claim is missing or ambiguous")
    r = build(x)["claims"][key]
    old = claim["text_review"]
    print(f"{key}\n  Question: {r['question']}\n  Sentence: {r['sentence']}\n  Scope: {json.dumps(r['scope'])}")
    for name in ("permitted_differences", "exclusions", "limits"):
        for line in r[name]:
            print(f"  {name.replace('_', ' ')}: {line}")
    for t in r["evidence"]["lean"]["found"]:
        print(f"  {t['statement']['file']}:{t['statement']['line']} {t['statement']['name']}\n    {t['description']}")
    for reason in r["source"]["refused"]:
        print(f"  refused now: {reason}")
    print("  Files of its tests:" + "".join(f"\n    {f}" for f in sorted(now["tests"])))
    print("  Other files that it rests on:" + "".join(f"\n    {f}" for f in sorted(now["files"])))
    files = {t["proof"]["name"]: t["statement"]["file"] for t in r["evidence"]["lean"]["found"]}
    if old == "pending":
        print("  Changed since the last review: there was none")
    else:
        print(f"  Changed since the last review (git diff {old['revision']} -- FILE shows it):")
        for _, what in list(changes(old["fingerprint"], now)) or [(False, "nothing")]:
            print(f"    {what}" + "".join(f" ({file})" for t, file in files.items() if what.endswith(" " + t)))
    rec = {"by": by, "kind": kind, "date": datetime.date.today().isoformat(), "revision": x["source"]["revision"], "fingerprint": now}
    print("\nNothing was written. If the sentence says no more than the statements above, the definitions that they use and the\n"
          f'other evidence, paste this as "text_review" of {key} and commit it alone:\n')
    print(json.dumps(rec, indent=1, sort_keys=True))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--registry", type=Path, default=ROOT / "docs/security-claims.json", help=argparse.SUPPRESS)
    parser.add_argument("--check", action="store_true", help="print only what is refused")
    parser.add_argument("--write", action="store_true", help="write the pages")
    parser.add_argument("--results", action="append", default=[], metavar="FILE")
    parser.add_argument("--installation", nargs=2, metavar=("SET", "EVIDENCE"))
    parser.add_argument("--platform", default=host())
    parser.add_argument("--json", type=Path, metavar="OUT")
    sub = parser.add_subparsers(dest="command")
    a = sub.add_parser("record")
    a.add_argument("file")
    a.add_argument("checks", nargs="+")
    a = sub.add_parser("review")
    a.add_argument("claim")
    a.add_argument("--by", required=True, help="a role such as maintainer, not a name")
    a.add_argument("--kind", required=True, choices=("person", "model"))
    args = parser.parse_args()
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8", newline="\n")
    try:
        if not re.fullmatch(r"[a-z0-9]+-[a-z0-9_]+", args.platform):
            raise Refused("a platform is named like linux-aarch64")
        if args.command == "record":
            return record(args.file, args.checks)
        x = collect(args)
        if args.command == "review":
            if not re.fullmatch(r"[a-z][a-z0-9-]*", args.by):
                raise Refused("--by is a role such as maintainer, not a name")
            return review(x, args.claim, args.by, args.kind)
        report = build(x)
        problem = private(report)
        if problem:
            raise Refused(f"the report would contain {problem}")
        wanted = pages(report, list(x["registry"]["claims"]))
    except (Refused, ValueError, OSError) as e:
        print(f"security-report: {public(e)}", file=sys.stderr)
        return 2
    try:
        if args.json:
            args.json.write_text(json.dumps(report, indent=1, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8",
                                 newline="\n")
        if args.write:
            for name in stale(wanted):
                (ROOT / name).write_bytes(wanted[name].encode())
                print(f"security-report: wrote {name}")
    except OSError as e:
        print(f"security-report: {public(e)}", file=sys.stderr)
        return 2
    old = stale(wanted) if args.check else []
    for name in old:
        print(f"error: {name} is out of date; run python3 -I scripts/security-report.py --write", file=sys.stderr)
    if not args.check:
        show(report)
    else:
        for problem in report["problems"]:
            print(f"refused: {problem}", file=sys.stderr)
        for key, c in report["claims"].items():
            for reason in c["source"]["refused"] + c["build"]["refused"]:
                print(f"refused: {key}: {reason}", file=sys.stderr)
            for reason in c["source"]["missing"]:
                if reason.startswith("review: changed"):  # Nothing fails for it, but it can be why a page is out of date.
                    print(f"unknown: {key}: {reason}", file=sys.stderr)
        count = {s: sum(c["status"] == s for c in report["claims"].values())
                 for s in ("supported", "supported in part", "unknown", "refused")}
        print("security-report: " + ", ".join(f"{n} {s}" for s, n in count.items()))
    return int(refused(report) or bool(old))


if __name__ == "__main__":
    sys.exit(main())

"""Negative controls of scripts/security-report.py (review/PLAN.md §10b). Run with python3 -I; needs `lean`, and no build.

The claims, statements and results here are made up. Beside each inflated claim stands a narrower one, `narrow`, that
has to keep its answer. Row 10c.test adds the rest: start from `inputs()`, change one thing, call `self.lost`.
"""

from copy import deepcopy
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
S = runpy.run_path(str(ROOT / "scripts/security-report.py"))
SCHEMA = runpy.run_path(str(ROOT / "scripts/check-claims.py"))
load_registry = SCHEMA["load_registry"]
HEAD, OTHER, POLICY = "a" * 40, "b" * 40, "docs/restricted-policy.json"
HOST, LEAN = "linux-aarch64", "lean:v1"


def claim(app, profile, target, backend, prop, theorems, static, suites, denials, controls=()):
    def group(name, values, **more):
        return {"status": "required" if values else "unknown", name: list(values), **more}
    c = {
        "application": app, "profile": profile, "platform": target, "backend": backend, "revision": HEAD,
        "operation": "An operation", "permitted_differences": [], "exclusions": ["Everything else."], "dependencies": [],
        "properties": [prop], "capabilities": [], "question": f"Does {app} do it?", "answer": f"{app} does not do it.",
        "text_review": "pending", "evidence": {
            "lean": group("theorems", theorems), "static": group("checks", static),
            "tests": group("suites", suites, denials=[{"suite": s, "test": t} for s, t in denials]),
            "manual": group("reviews", []),
            "deployment": group("controls", controls, policy=POLICY if controls else None)}}
    return {**c, "files": sorted(SCHEMA["needed"](c))}


def spec(name, prop):
    at = {"module": "LeanGtk.Spec.Privacy.T", "line": 3}
    return {"spec": {"name": f"LeanGtk.Spec.{name}", **at}, "kind": "PRIMARY", "doc": f"PRIMARY SPEC\n{prop}. About {name}.",
            "proofs": [{"name": f"LeanGtk.Proofs.{name}", **at}], "errors": [], "axioms": ["propext"]}


def result(check, **more):
    return {"check": check, "status": "passed", "revision": HEAD, "platform": HOST, "toolchain": LEAN, **more}


def reviewed(x, key, kind="person"):
    c = x["registry"]["claims"][key]
    c["text_review"] = {"by": "maintainer", "kind": kind, "date": "2026-01-02", "revision": HEAD,
                        "fingerprint": S["fingerprint"](c, x)}


def inputs():
    """Three claims that hold: narrow, wide (another program, X-1 only partly proved) and release (an installation)."""
    constant = {"module": "LeanGtk.App.T", "uses": []}
    x = {
        "registry": {"version": 2, "manual_reviews": {}, "claims": {
            "narrow": claim("lean-gtk", "pulse-request-encoder", "lean", "pulse", "M-9", ["LeanGtk.Proofs.small"],
                            ["check-specs"], ["t.small"], [("t.small", "refuses")]),
            "wide": claim("restricted-hello", "hello", "linux", "x11", "X-1", ["LeanGtk.Proofs.big", "LeanGtk.Proofs.more"],
                          ["check-hygiene"], ["t.big"], [("t.big", "denies")]),
            "release": claim("sealed-hello", "pinned-installation", "linux-aarch64", "x11", "X-1", [], ["envscan"],
                             ["test-restricted"], [("test-restricted", "open a device")], sorted(S["CONTROLS"]))}},
        "graph": {"specs": [spec("big", "X-1"), spec("more", "X-1"), spec("small", "M-9")], "capabilities": ["display"],
                  "constants": {
                      "LeanGtk.Spec.small": {"module": "LeanGtk.Spec.Privacy.T", "sha": "1", "uses": ["LeanGtk.a"]},
                      "LeanGtk.Spec.big": {"module": "LeanGtk.Spec.Privacy.T", "sha": "2", "uses": ["LeanGtk.b"]},
                      "LeanGtk.Spec.more": {"module": "LeanGtk.Spec.Privacy.T", "sha": "3", "uses": []},
                      "LeanGtk.a": {**constant, "sha": "4"}, "LeanGtk.b": {**constant, "sha": "5", "uses": ["LeanGtk.c"]},
                      "LeanGtk.c": {"module": "LeanGtk.App.Deep", "sha": "6", "uses": ["LeanGtk.b"]}}},
        "source": {"revision": HEAD, "clean": True}, "platform": HOST, "toolchain": LEAN,
        "map": {"X-1": {"promise": "All", "verdict": "PARTLY PROVED", "statements": ["big"], "rest": "Not all."},
                "M-9": {"promise": "Little", "verdict": "PROVED", "statements": ["small"], "rest": "Nothing."}},
        "suites": {"t.small": [{"file": "Tests/S.lean", "runs": True, "tests": ["refuses"]}],
                   "t.big": [{"file": "Tests/B.lean", "runs": True, "tests": ["denies", "permits"]}]},
        "results": [result("check-specs"), result("check-hygiene"), result("envscan"),
                    result("tests", suites=["t.big", "t.small"]), result("test-restricted", denied=["open a device"])],
        "live": [], "policies": {POLICY: {"program": "sealed-hello", "platform": HOST, "backend": "x11", "sha256": "7" * 64,
                                          "tests": {"attacks": ["open a device"]}}},
        "installation": {"status": "accepted", "why": [], "revision": HEAD, "policy": "7" * 64, "launcher": "8", "program": "9"},
        "revisions": {HEAD: True}, "documents": {}, "test_files": {
            "t.small": {"Tests/S.lean": "1" * 64}, "t.big": {"Tests/B.lean": "2" * 64}, "test-restricted": {}}}
    x["files"] = {f: "3" * 64 for c in x["registry"]["claims"].values() for f in c["files"]}
    x["primary"] = [(s["proofs"][0]["name"], S["words"](s["doc"][12:])) for s in x["graph"]["specs"]]
    return x


class ReportTest(unittest.TestCase):
    def setUp(self):
        self.x = inputs()
        for i, s in enumerate(["LeanGtk.Spec.small", "LeanGtk.Spec.big", "LeanGtk.Spec.more"]):
            self.x["graph"]["constants"][s]["sha"] = str(i + 1) * 64
        for key in self.x["registry"]["claims"]:
            reviewed(self.x, key)
        self.claims = self.x["registry"]["claims"]
        self.wide = self.claims["wide"]

    def entry(self, check):
        return next(e for e in self.x["results"] if e["check"] == check)

    def lost(self, status, reason, key="wide", kept=("narrow",)):
        r = S["build"](self.x)["claims"]
        self.assertEqual((r[key]["status"], r[key]["answer"]), (status, "unknown"))
        word = "refused" if status == "refused" else "missing"
        self.assertRegex("\n".join(r[key]["source"][word] + r[key]["build"][word]), reason)
        for k in kept:
            self.assertEqual(r[k]["answer"], self.claims[k]["answer"], r[k])

    def test_all_hold(self):
        with TemporaryDirectory() as d:
            path = Path(d) / "claims.json"
            path.write_text(json.dumps(self.x["registry"]))
            load_registry(path)
        one, two = S["build"](self.x), S["build"](deepcopy(self.x))
        self.assertEqual(json.dumps(one), json.dumps(two))
        self.assertFalse(S["refused"](one))
        self.assertEqual({k: c["status"] for k, c in one["claims"].items()},
                         {"narrow": "supported", "wide": "supported in part", "release": "supported in part"})
        self.assertEqual(one["claims"]["wide"]["limits"], ["X-1 is only partly proved"])

    def test_deleted_proof(self):
        self.x["graph"]["specs"] = [s for s in self.x["graph"]["specs"] if "big" not in s["spec"]["name"]]
        self.lost("refused", "no proof LeanGtk.Proofs.big")

    def test_deleted_reference(self):
        self.wide["evidence"]["lean"]["theorems"].remove("LeanGtk.Proofs.more")
        self.lost("refused", "the list of theorems: LeanGtk.Proofs.more")

    def test_name_not_qualified(self):
        for n in ("A", "B"):
            self.x["graph"]["specs"].append(spec(f"{n}.big", "X-1"))
        self.x["graph"]["specs"] = [s for s in self.x["graph"]["specs"] if s["spec"]["name"] != "LeanGtk.Spec.big"]
        self.lost("refused", r"big is ambiguous: LeanGtk\.\w+\.A\.big, LeanGtk\.\w+\.B\.big")

    def test_wrong_property(self):
        self.wide["properties"] = ["M-9"]
        self.lost("refused", "no theorem of the claim cites M-9")

    def test_platform(self):
        self.wide["platform"] = "macos"
        self.lost("refused", "does not exist for macos and x11")

    def test_unsupported_build(self):
        self.x["platform"] = "freebsd-x86_64"
        self.x["results"] = [{**e, "platform": "freebsd-x86_64"} for e in self.x["results"]]
        for key in self.claims:
            self.lost("unknown", "nothing is known here about freebsd-x86_64", key, kept=())

    def test_platform_of_the_claim_only(self):
        self.x["platform"] = "macos-aarch64"
        self.x["results"] = [{**e, "platform": "macos-aarch64"} for e in self.x["results"]]
        self.lost("unknown", "nothing is known here about macos-aarch64")

    def test_stale_result(self):
        for field, value in (("revision", OTHER), ("platform", "linux-x86_64"), ("toolchain", "lean:v2")):
            with self.subTest(field):
                self.entry("check-hygiene")[field] = value
                self.lost("refused", f"the result of check-hygiene is from another {field}")
                self.entry("check-hygiene").update(result("check-hygiene"))

    def test_other_results(self):
        self.entry("check-hygiene")["status"] = "skipped"
        self.lost("unknown", "check-hygiene was skipped")
        self.entry("check-hygiene")["status"] = "failed"
        self.lost("refused", "check-hygiene failed")
        self.x["results"].append(result("check-hygiene"))
        self.lost("refused", "check-hygiene has 2 results")
        self.x["results"] = [e for e in self.x["results"] if e["check"] != "check-hygiene"]
        self.lost("unknown", "no result of check-hygiene")
        self.wide["evidence"]["static"]["checks"] = ["check-nothing"]
        self.lost("refused", "there is no check check-nothing")

    def test_capabilities(self):
        self.wide["capabilities"] = ["display"]
        self.wide["evidence"]["static"]["checks"].append("capability-coverage")
        self.x["live"] = [result("capability-coverage")]
        reviewed(self.x, "wide")
        self.assertEqual(S["build"](self.x)["claims"]["wide"]["status"], "supported in part")
        self.x["live"][0]["status"] = "failed"  # An inventory that was not reviewed after a change.
        self.lost("refused", "capability-coverage failed")
        self.wide["capabilities"] = ["camera"]
        self.lost("refused", "the inventory has no class camera")

    def test_dirty_checkout(self):
        self.x["source"]["clean"] = False
        self.lost("unknown", "not a clean commit", kept=())

    def test_denial_test(self):
        self.x["suites"]["t.big"][0]["tests"].remove("denies")
        self.lost("refused", 'has 0 tests "denies"')
        self.x["suites"]["t.big"][0]["tests"].append("denies")
        self.entry("tests").update(status="failed", suites=["t.small"])
        self.lost("refused", "t.big failed or did not run")
        self.entry("tests").update(result("tests", suites=["t.big", "t.small"]))
        self.x["suites"]["t.big"] *= 2
        self.lost("refused", "t.big is ambiguous")
        self.wide["evidence"]["tests"]["denials"] = []
        with TemporaryDirectory() as d:
            path = Path(d) / "claims.json"
            path.write_text(json.dumps(self.x["registry"]))
            with self.assertRaisesRegex(ValueError, "tests.denials"):
                load_registry(path)

    def test_denial_test_of_a_script(self):
        self.entry("test-restricted")["denied"] = []
        self.lost("refused", 'did not say that "open a device" was denied', "release", ("narrow", "wide"))

    def test_changed_dependency(self):
        self.x["graph"]["constants"]["LeanGtk.c"]["sha"] = "changed"
        self.lost("refused", "a definition in LeanGtk/App/Deep.lean that a statement uses", kept=("narrow", "release"))

    def test_changed_file(self):
        """A script of a static check, C code and the start of a program: no result shows that one of them changed."""
        for file, lost in (("scripts/hygiene.py", {"wide", "release"}), ("scripts/specgraph.lean", {"narrow"}),
                           ("apps/RestrictedHello.lean", {"wide"}), ("c/lgtk_posix.c", {"wide", "release"}), ("c/lgtk_seal.c", {"release"})):
            with self.subTest(file):
                self.x["files"][file] = "4" * 64
                for key in lost:
                    self.lost("unknown", f"review: changed since the review: the file {file}", key, set(self.claims) - lost)
                self.x["files"][file] = "3" * 64
        self.x["files"]["c/lgtk_wl.c"] = "4" * 64  # No claim lists it.
        self.x["files"]["c/lgtk_seal.c"] = None
        self.lost("refused", "there is no file c/lgtk_seal.c", "release", ("narrow", "wide"))

    def test_changed_axioms(self):
        self.x["graph"]["specs"][0]["axioms"] = ["Classical.choice"]
        self.lost("refused", "the axioms of LeanGtk.Proofs.big")

    def test_changed_words(self):
        self.wide["exclusions"] = ["Nothing."]
        self.lost("refused", "the words, the scope")

    def test_dependency_between_claims(self):
        self.claims["release"]["dependencies"] = ["wide"]
        reviewed(self.x, "release")
        self.x["suites"]["t.big"] = []
        self.lost("unknown", "wide is refused", "release")

    def test_reviewer(self):
        reviewed(self.x, "wide", "model")
        self.lost("unknown", "only a model")
        self.wide["text_review"] = "pending"
        self.lost("unknown", "nobody has reviewed")
        self.assertFalse(S["build"](self.x)["claims"]["wide"]["fingerprint_now"]["same_as_reviewed"])

    def test_manual_review(self):
        self.wide["evidence"]["manual"] = {"status": "required", "reviews": ["calls"]}
        reviewed(self.x, "wide")
        self.lost("refused", "no record of the review calls")
        self.x["registry"]["manual_reviews"]["calls"] = {
            "by": "maintainer", "kind": "person", "date": "2026-01-02", "document": "docs/a.md", "sha256": "1" * 64}
        self.x["documents"]["docs/a.md"] = "1" * 64
        self.assertEqual(S["build"](self.x)["claims"]["wide"]["status"], "supported in part")
        self.x["documents"]["docs/a.md"] = "2" * 64
        self.lost("refused", "docs/a.md changed since the review calls")

    def test_installation(self):
        kept, good = ("narrow", "wide"), self.x["installation"]
        for status, reason, installation in (
                ("unknown", "no evidence for an installation", None),
                ("unknown", "can be changed", {"status": "not pinned", "why": []}),
                ("refused", r"refuses the installation \(program\)", {"status": "refused", "why": ["program"]}),
                ("refused", "another commit or another policy", {**good, "revision": OTHER}),
                ("refused", "another commit or another policy", {**good, "policy": "0" * 64})):
            with self.subTest(reason):
                self.x["installation"] = installation
                self.lost(status, reason, "release", kept)
        self.x["installation"] = good
        self.x["policies"][POLICY]["sha256"] = "0" * 64
        self.lost("refused", "changed since the review: the policy", "release", kept)

    def test_specs_csv(self):
        self.x["primary"][0] = (self.x["primary"][0][0], "Everything is safe.")
        self.lost("refused", "specs.csv does not say")
        self.assertTrue(S["build"](self.x)["problems"])

    def test_private(self):
        r = S["build"](self.x)
        self.assertIsNone(S["private"](r))
        r["claims"]["wide"]["answer"] = "see /home/somebody/x"
        self.assertIsNotNone(S["private"](r))

    def test_stable_part(self):
        one = S["stable"](S["build"](self.x))
        self.x.update(platform="linux-x86_64", results=[], installation=None)
        self.x["graph"]["specs"][0]["spec"]["line"] = 99
        self.assertEqual(one, S["stable"](S["build"](self.x)))

    def test_page(self):
        def row(key):
            data = S["stable"](S["build"](self.x))
            text = S["page"](data, sorted(self.claims))
            return data["claims"][key], next(line for line in text.splitlines() if line.startswith("| [") and f"(#{key})" in line)
        c, line = row("wide")
        self.assertEqual((c["status"], c["proposed_sentence"]), ("supported in part", None))
        self.assertIn(f"| {self.wide['answer']} | Everything else. |", line)
        for change, word in ((lambda: self.wide.update(text_review="pending"), "Not reviewed yet: unknown."),
                             (lambda: reviewed(self.x, "wide", "model"), "Unknown."),
                             (lambda: self.wide.update(answer="It is safe."), "Refused.")):
            change()
            c, line = row("wide")
            self.assertEqual((c["answer"], c["proposed_sentence"]), ("unknown", self.wide["answer"]))
            self.assertIn(f"| **{word}** ", line)
            self.assertIn(self.claims["narrow"]["answer"], row("narrow")[1])

    def test_links(self):
        text = "[a](safety.md) [b](safety.md#no-such-place) [c](gone.md) [d](../../out.md) [e](#here)\n## Here\n"
        self.assertEqual(list(S["broken_links"](text, ROOT / "docs")), ["safety.md#no-such-place", "gone.md", "../../out.md"])


# What the fixed text of the page has to tell a reader, by heading. A better wording changes this list too, and whoever
# does that decides again whether the sentence still says the same.
MEANING = {
    "Read this first": (
        'An answer is about one program, one system and one kind of display.',
        'For every other system, for a changed program and for a build that did not pass its checks, the answer is "unknown".',
        '"Unknown" does not mean "no", and it does not mean "yes".', 'It means that nobody has shown it.',
        'No proof certifies an English sentence.', 'A proof is about a statement in the language Lean.',
        'That a sentence here says no more than its evidence is the judgment of a person.', 'Each answer says who made it and when.',
        'Without that person the answer is "unknown", and the sentence is only a proposal.',
        'A review is about what the person saw.',
        'That is the sentence with its exceptions, the statements with their descriptions, the definitions that they use, the files '
        'of the tests that are named, and the files that the answer lists: the scripts that check the code and, for a program, the '
        'file that starts it and its C code.',
        'When one of these changes, the answer is gone until a person looks again.',
        'A changed proof or a comment in Lean code is no such change.',
        'Some things cannot be detected here.', 'A computer program that calls itself a person in a review looks like a person.',
        'Results of checks and reviews carry no signature, so somebody who invents them with care is not found out.',
        'They are worth as much as the people and the way by which they came.',
        '| supported | Everything that the answer names is there, and a person reviewed the sentence. |',
        '| supported in part | The same. But the sentence is a part of a larger promise, and the whole promise is not proved. |',
        '| unknown | Something is missing: the review, a test, or what only your own installation can show. '
        'Or a test, a listed file or a description changed after the review. |',
        '| refused | The evidence does not fit the sentence, or the sentence, a statement or a definition changed after the review. '
        'Do not rely on it. |'),
    "What you cannot conclude": (
        'Nothing here is about a program that is not named, also if it uses lean-gtk.',
        'Nothing here is about another program on your computer, or about one that somebody changed.',
        'A question that is not on this page has the answer "unknown".',
        'Lean, the operating system, the display server and the C code between them are trusted.'),
    "Ask about your own build": ('This page cannot know your build.',),
}
# A sentence with one of these words says something about the answers, so it has to be in the list.
WEIGHTY = r"(?i)unknown|\bsafe\b|secure\b|support|refuse|proof|prove|guarantee|certif|trust|person|nothing|nobody|always|never|cannot"


def lost_meaning(text):
    """The sentences that the page lacks under their heading, and those about the answers that nobody listed."""
    sections = {}
    for part in re.split(r"^## ", text, flags=re.M)[1:]:
        title, _, body = part.partition("\n")
        body = re.sub(r"```.*?```", "", body, flags=re.S)
        body = re.sub(r"\[([^]]*)\]\([^)]*\)", r"\1", body).replace("**", "")
        sections[title] = S["words"](re.sub(r"^\* ", "", body, flags=re.M))
    for title, sentences in MEANING.items():
        rest = sections.get(title, "")
        for sentence in sentences:
            if rest.count(sentence) != 1:
                yield f"{title}: lacks: {sentence}"
            rest = rest.replace(sentence, "\n")
        for sentence in re.split(r"\n|(?<=[.!?]) ", rest):
            if re.search(WEIGHTY, sentence):
                yield f"{title}: not in the list: {sentence.strip()}"


class MeaningTest(unittest.TestCase):
    """The table and the answers follow from the registry, and other tests cover them. Here is the text around them."""

    def text(self):
        x = inputs()
        return S["page"](S["stable"](S["build"](x)), sorted(x["registry"]["claims"]))

    def test_meaning(self):
        self.assertEqual(list(lost_meaning(self.text())), [])
        systems = re.findall(r"^\* \*\*System:\*\* .*$", self.text(), re.M)
        self.assertEqual([s.endswith(". Everywhere else: unknown.") for s in systems], [True] * 3)

    def test_changed_meaning(self):
        for part, old, new in (
                ("HEAD", '**"Unknown" does not mean "no", and it does not mean "yes".** It means that nobody has shown it.',
                 '**"Unknown" means that you are safe.**'),
                ("HEAD", "It means that nobody has shown it.", "It means that nobody has shown it. So the program is safe."),
                ("HEAD", 'answer is "unknown", and the sentence is only a proposal', "answer holds as well"),
                ("HEAD", "| refused | The evidence does not fit", "| refused | The evidence may not fit"),
                ("HEAD", "a person reviewed the sentence. |", "a model reviewed the sentence. |"),
                ("TAIL", "display server and the C code between them are trusted", "display server and the C code between them are proved"),
                ("TAIL", "* Nothing here is about another program on your computer, or about one that somebody changed.\n", ""),
                ("TAIL", "* A question that is not", "* Every program that uses lean-gtk is supported.\n* A question that is not")):
            with self.subTest(new or old):
                names, good = S["page"].__globals__, S[part]
                self.assertEqual(good.count(old), 1)
                names[part] = good.replace(old, new)
                try:
                    self.assertTrue(list(lost_meaning(self.text())))
                finally:
                    names[part] = good


class VerifierTest(unittest.TestCase):
    """The answers of profile-evidence.py. Its own test plants the substitutions."""

    def verify(self, body):
        with TemporaryDirectory() as d:
            (Path(d) / "tool.py").write_text(body)
            evidence = Path(d) / "e.json"
            evidence.write_text(json.dumps({"source": {"commit": HEAD}, "policy": "p", "files": {
                "launcher": {"sha256": "l"}, "program": {"sha256": "q"}}}))
            return S["verify_installation"](d, evidence, [sys.executable, "-I", str(Path(d) / "tool.py")])

    def test_answers(self):
        ok = "print('profile-evidence: ACCEPTED for /somewhere/launch')\n"
        self.assertEqual(self.verify(ok)["status"], "accepted")
        self.assertNotIn("/somewhere", json.dumps(self.verify(ok)))
        self.assertEqual(self.verify("print('not pinned: /x')\nraise SystemExit(3)")["status"], "not pinned")
        self.assertEqual(self.verify("print('refused: program: /x')\nraise SystemExit(1)"),
                         {"status": "refused", "why": ["program"]})
        self.assertEqual(self.verify("")["status"], "refused")
        self.assertEqual(self.verify(ok + "raise SystemExit(1)")["status"], "refused")

    def test_the_real_one(self):
        with TemporaryDirectory() as d:
            self.assertEqual(S["verify_installation"](d, Path(d) / "none")["status"], "refused")
            (Path(d) / "e.json").write_text("{}")
            self.assertEqual(S["verify_installation"](d, Path(d) / "e.json")["status"], "refused")


class ElaboratedTest(unittest.TestCase):
    """The fingerprint of a small project that Lean really elaborates."""
    DEEP = "def deep (n : Nat) : Nat := n + 1\ntheorem deep_pos (n : Nat) : 0 < deep n := Nat.succ_pos _\n"
    CODE = "import LeanGtk.Deep\ndef code (n : Nat) : Nat := deep n\ndef other : Nat := 3\n"
    SPEC = ("import LeanGtk.Code\nnamespace LeanGtk.Spec\n/-- PRIMARY SPEC\nS-1. Positive. -/\n"
            "def good : Prop := ∀ n : Nat, 0 < code n\nend LeanGtk.Spec\n")
    PROOF = ("import LeanGtk.Spec.Security.T\nnamespace LeanGtk.Proofs\n"
             "theorem good : Spec.good := fun n => deep_pos n\nend LeanGtk.Proofs\n")

    def graph(self, changed={}, code=0):
        files = {"LeanGtk/Deep": self.DEEP, "LeanGtk/Code": self.CODE, "LeanGtk/Spec/Security/T": self.SPEC,
                 "LeanGtk/Proofs/Security/T": self.PROOF, **changed}
        with TemporaryDirectory() as d:
            shutil.copy(ROOT / "lean-toolchain", d)
            env = {**os.environ, "LEAN_PATH": d}
            for name, text in files.items():
                path = Path(d) / (name + ".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
                subprocess.run(["lean", "-R", d, "-o", str(path.with_suffix(".olean")), str(path)], cwd=d, env=env, check=True,
                               stdout=subprocess.DEVNULL)
            p = subprocess.run(["lean", "--run", str(ROOT / "scripts/specgraph.lean"), "--report", "out", "LeanGtk.Proofs.good"],
                               cwd=d, env=env, capture_output=True, text=True)
            self.assertEqual(p.returncode, code, p.stderr)
            return S["parse_graph"]((Path(d) / "out").read_text(encoding="utf-8"))

    def print_of(self, changed={}, code=0):
        c = claim("lean-gtk", "pulse-request-encoder", "lean", "pulse", "S-1", ["LeanGtk.Proofs.good"], [], [], [])
        return S["fingerprint"](c, {"graph": self.graph(changed, code), "toolchain": LEAN, "policies": {}, "files": {}})

    def test_fingerprint(self):
        base = self.print_of()
        self.assertEqual(sorted(base["definitions"]), ["LeanGtk.Code", "LeanGtk.Deep"])
        same = {
            "bound name": {"LeanGtk/Spec/Security/T": self.SPEC.replace("∀ n : Nat, 0 < code n", "∀ m : Nat, 0 < code m")},
            "place and comment": {"LeanGtk/Deep": "/-! Moved -/\n\n\n" + self.DEEP.replace("(n : Nat) : Nat", "(k : Nat) : Nat").replace("n + 1", "k + 1")},
            "proof": {"LeanGtk/Deep": self.DEEP.replace("Nat.succ_pos _", "Nat.zero_lt_succ _")},
            "unused definition": {"LeanGtk/Code": self.CODE.replace("3", "4")}}
        for name, change in same.items():
            with self.subTest(name):
                self.assertEqual(self.print_of(change), base)
        deep = self.print_of({"LeanGtk/Deep": self.DEEP.replace("n + 1", "n + 2")})
        self.assertEqual(list(S["changes"](base, deep)), [(True, "a definition in LeanGtk/Deep.lean that a statement uses")])
        weak = self.print_of({"LeanGtk/Spec/Security/T": self.SPEC.replace("0 < code n", "0 ≤ code n"),
                              "LeanGtk/Proofs/Security/T": self.PROOF.replace("deep_pos n", "Nat.zero_le _")})
        self.assertEqual(list(S["changes"](base, weak)), [(True, "the statement of LeanGtk.Proofs.good")])

    def test_axiom(self):
        """The one walk over all proofs still finds an axiom two modules away, and names the proof."""
        bad = self.graph({"LeanGtk/Deep": self.DEEP.replace("theorem deep_pos", "axiom deep_pos").replace(" := Nat.succ_pos _", "")}, 1)
        [s] = bad["specs"]
        self.assertIn("deep_pos", s["axioms"])
        self.assertRegex(s["errors"][0], "depends on axioms .*deep_pos")


if __name__ == "__main__":
    unittest.main()

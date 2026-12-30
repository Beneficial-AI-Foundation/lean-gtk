"""Attacks on scripts/security-report.py (review/PLAN.md §10, acceptance). Run with python3 -I after `lake build`.

scripts/test-security-report.py tests the rules on made-up claims. Here are the real claims, in a copy of this checkout
under an unusual path. Lean elaborates the real statements once, and in the copy a small `lake` gives that graph again.
In the copy each claim gets a review by a made-up person and good results, so that it has something to lose.
An attack makes one claim say more than its evidence. That one has to lose its answer, and the others keep theirs.
"""

import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import unicodedata
import unittest

ROOT = Path(__file__).resolve().parents[1]
CAMERA, SEALED, PASSWORD, PULSE, HELLO = "hello.camera", "sealed-hello.camera", "password.copy-cut", "pulse.recording", "hello.clipboard"
HOST, POLICY = "linux-aarch64", "docs/restricted-policy.json"
LAKE = """#!/bin/sh
here=$(dirname "$0")
[ "$1" = build ] && exit 0
if [ "$3" != --run ]; then  # The probes of scripts/test-capability-coverage.py. Each takes seconds, and the gate runs the real ones.
    grep -q unreviewed "$3" || exit 0
    for name in Operation Work Action Service Job; do printf 'Missing cases:\\n.unreviewed%s\\n' "$name"; done
    exit 1
fi
cp "$here/graph" "$6" && echo "specgraph: 1 specs checked, 0 errors"
"""
TEMP = None


def git(folder, *args):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args], cwd=folder, check=True,
                          capture_output=True, text=True, encoding="utf-8").stdout


def setUpModule():
    """One copy of the checkout, one graph, and the inputs that the report reads there."""
    global TEMP, COPY, BIN, F, X
    TEMP = TemporaryDirectory()
    unittest.addModuleCleanup(TEMP.cleanup)
    COPY, BIN = Path(TEMP.name) / "a b'c $(x) [1] é%&" / "co", Path(TEMP.name) / "bin"
    BIN.mkdir()
    (BIN / "lake").write_text(LAKE)
    (BIN / "lake").chmod(0o755)
    registry = json.loads((ROOT / "docs/security-claims.json").read_text(encoding="utf-8"))
    names = sorted({t for c in registry["claims"].values() for t in c["evidence"]["lean"]["theorems"]})
    p = subprocess.run(["lake", "env", "lean", "--run", "scripts/specgraph.lean", "--report", str(BIN / "graph"), *names],
                       cwd=ROOT, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(p.stderr)
    COPY.parent.mkdir()
    git(ROOT, "clone", "-q", "--shared", "--no-checkout", str(ROOT), str(COPY))
    for name in git(ROOT, "ls-files", "-z").split("\0"):
        if name and not name.startswith(("assets/", "Tests/golden/")) and (ROOT / name).is_file():
            (COPY / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, COPY / name)
    git(COPY, "add", "-A")
    git(COPY, "commit", "-q", "--allow-empty", "-m", "copy")
    os.environ["PATH"] = f"{BIN}{os.pathsep}{os.environ['PATH']}"
    F = runpy.run_path(str(COPY / "scripts/security-report.py"))
    X = F["collect"](argparse.Namespace(registry=COPY / "docs/security-claims.json", platform=HOST, results=[], installation=None))


def reviewed(x, key, kind="person"):
    c = x["registry"]["claims"][key]
    c["text_review"] = {"by": "maintainer", "kind": kind, "date": "2026-01-02", "revision": x["source"]["revision"],
                        "fingerprint": F["fingerprint"](c, x)}


def entry(x, check, **more):
    return {"check": check, "status": "passed", "revision": x["source"]["revision"], "platform": HOST,
            "toolchain": x["toolchain"], **more}


def good():
    """The real claims with everything that they ask for, also the two reviews that sealed-hello.camera still lacks. Only
    hello.camera has no evidence to get."""
    x = deepcopy(X)
    claims = x["registry"]["claims"].values()
    manual = x["registry"]["claims"][SEALED]["evidence"]["manual"]
    manual["status"] = "required"
    x["registry"]["manual_reviews"] = {n: {"by": "maintainer", "kind": "person", "date": "2026-01-02", "document": "docs/safety.md",
                                           "sha256": "3" * 64} for n in manual["reviews"]}
    x["documents"]["docs/safety.md"] = "3" * 64
    x["live"] = []
    x["results"] = [entry(x, n) for table in F["CHECKS"].values() for n in table if n not in ("tests", "test-restricted")]
    x["results"] += [entry(x, "tests", suites=sorted(x["suites"])), entry(x, "test-restricted", denied=[
        d["test"] for c in claims for d in c["evidence"]["tests"]["denials"] if d["suite"] == "test-restricted"])]
    # The clone of a shallow clone is shallow, so git could not say this about each.
    x["revisions"] = dict.fromkeys([*x["revisions"], x["source"]["revision"]], True)
    x["installation"] = {"status": "accepted", "why": [], "revision": x["source"]["revision"],
                         "policy": x["policies"][POLICY]["sha256"], "launcher": "1" * 64, "program": "2" * 64}
    for key in x["registry"]["claims"]:
        reviewed(x, key)
    return x


class Claims(unittest.TestCase):
    def setUp(self):
        self.x = good()
        self.claims = self.x["registry"]["claims"]

    def entry(self, check):
        return next(e for e in self.x["results"] if e["check"] == check)

    def loses(self, keys, reason, status="refused", x=None):
        """These claims lose their answer for this reason. All others keep it."""
        r = F["build"](x or self.x)["claims"]
        for key, c in r.items():
            if key in keys:
                self.assertEqual((c["status"], c["answer"]), (status, "unknown"), key)
                word = "refused" if status == "refused" else "missing"
                self.assertRegex("\n".join(c["source"][word] + c["build"][word]), reason)
            elif key != CAMERA:
                self.assertEqual(c["answer"], self.claims[key]["answer"], (key, c["source"], c["build"]))

    def each(self, *keys):
        for key in keys:
            self.setUp()
            yield key, self.claims[key]

    def test_what_there_is_to_lose(self):
        r = F["build"](self.x)["claims"]
        self.assertEqual({k: c["status"] for k, c in r.items()}, {
            HELLO: "supported in part", PASSWORD: "supported", PULSE: "supported", CAMERA: "unknown", SEALED: "supported in part"})

    # The acceptance text of the plan.

    def test_deleted_proof(self):
        for key, c in self.each(HELLO, PASSWORD, PULSE):
            gone = c["evidence"]["lean"]["theorems"][-1]
            for s in self.x["graph"]["specs"]:
                s["proofs"] = [p for p in s["proofs"] if p["name"] != gone]
            self.loses([key], f"no proof {gone}")

    def test_deleted_reference(self):
        for key, c in self.each(HELLO, PASSWORD):
            gone = c["evidence"]["lean"]["theorems"].pop()
            self.loses([key], f"the list of theorems: {gone}")

    def test_platform_on_one_side(self):
        for key, c in self.each(HELLO, PASSWORD, PULSE, SEALED):
            c["platform"] = "windows"
            reviewed(self.x, key)  # Also if the reviewer agreed.
            self.loses([key], "does not exist for windows")
        for key, c in self.each(HELLO, PULSE, SEALED):
            c["backend"] = "wayland"
            reviewed(self.x, key)
            self.loses([key], "does not exist for .* and wayland")
        for field in ("program", "platform", "backend"):
            self.setUp()
            self.x["policies"][POLICY][field] = "other"
            self.loses([SEALED], "the policy is about another program, platform or backend")

    def test_stale_result(self):
        for check, keys in (("envscan", [SEALED]), ("tests", [HELLO, PASSWORD, PULSE]), ("check-specs", [HELLO, PASSWORD, PULSE])):
            for field in ("revision", "platform", "toolchain"):
                with self.subTest((check, field)):
                    self.setUp()
                    self.entry(check)[field] = "0" * 40
                    self.loses(keys, f"the result of {check} is from another {field}")

    def test_no_or_two_results(self):
        self.x["results"].remove(self.entry("envscan"))
        self.loses([SEALED], "no result of envscan", "unknown")
        self.x["results"] += [entry(self.x, "envscan"), {**entry(self.x, "envscan"), "status": "failed"}]
        self.loses([SEALED], "envscan has 2 results")

    def test_suite_that_did_not_run(self):
        self.entry("tests")["suites"].remove("pulse.request")
        self.loses([PULSE], "pulse.request failed or did not run")
        self.setUp()
        self.entry("test-restricted")["denied"].remove("recvmsg")
        self.loses([SEALED], '"recvmsg" was denied')

    def test_changed_definition(self):
        """Each definition that a statement reaches, however deep, and no other one."""
        reach = {}
        for key in (HELLO, PASSWORD, PULSE):
            proofs, todo, seen = F["by_proof"](self.x["graph"]), [], set()
            for t in self.claims[key]["evidence"]["lean"]["theorems"]:
                todo.append(proofs[t][0]["spec"]["name"])
            while todo:
                n = todo.pop()
                if n not in seen:
                    seen.add(n)
                    todo += self.x["graph"]["constants"][n]["uses"]
            reach[key] = seen
        constants = self.x["graph"]["constants"]
        self.assertGreater(min(map(len, reach.values())), 10)
        for name in sorted(constants)[::max(1, len(constants) // 40)]:
            with self.subTest(name):
                old, constants[name]["sha"] = constants[name]["sha"], "0" * 64
                self.loses([k for k in reach if name in reach[k]], "changed since the review: (a definition|the statement)")
                constants[name]["sha"] = old

    def test_unsupported_build(self):
        self.x["platform"] = "openbsd-x86_64"
        self.x["results"] = [{**e, "platform": "openbsd-x86_64"} for e in self.x["results"]]
        self.loses(list(self.claims), "nothing is known here about openbsd-x86_64", "unknown")
        self.setUp()
        self.x["platform"] = "windows-x86_64"
        self.x["results"] = [{**e, "platform": "windows-x86_64"} for e in self.x["results"]]
        self.loses([HELLO, SEALED, CAMERA], "nothing is known here about windows-x86_64", "unknown")

    # A claim that rests on nothing, or on something weaker than it says.

    def test_no_evidence_at_all(self):
        c = deepcopy(self.claims[CAMERA])
        c["answer"] = "No, this executable cannot access the camera."
        for group, name in (("manual", "reviews"), ("deployment", "controls")):
            c["evidence"][group][name] = []
        self.claims[CAMERA] = c
        reviewed(self.x, CAMERA)
        self.loses([CAMERA], "names nothing that a check could confirm", "unknown")

    def test_open_evidence(self):
        """Evidence that the claim itself calls unknown is no evidence, whatever the reviewer says."""
        self.loses([CAMERA], "device-denial is not there yet", "unknown")

    def test_dependency_in_part(self):
        self.claims[PULSE]["dependencies"] = [PASSWORD]
        self.claims[PASSWORD]["dependencies"] = [HELLO]
        for key in (PULSE, PASSWORD):
            reviewed(self.x, key)
        report = F["build"](self.x)
        for r in (report, F["stable"](report)):
            self.assertEqual({r["claims"][k]["status"] for k in (HELLO, PASSWORD, PULSE)}, {"supported in part"})
        self.assertIn(f"{PASSWORD} is a part of promises that are not all proved", report["claims"][PULSE]["limits"])
        self.claims[HELLO]["text_review"] = "pending"
        self.loses([HELLO, PASSWORD, PULSE], "nobody has reviewed|is unknown", "unknown")

    def test_lowered_property(self):
        for verdict in ("PARTLY PROVED", "TESTED ONLY", "DEFERRED"):
            self.x["map"]["M-9"]["verdict"] = verdict
            report = F["build"](self.x)
            for r in (report, F["stable"](report)):
                self.assertEqual(r["claims"][PULSE]["status"], "supported in part")
                self.assertEqual(r["claims"][PASSWORD]["status"], "supported")
            line = next(s for s in F["page"](F["stable"](report), [PULSE]).splitlines() if "M-9" in s)
            self.assertTrue(line.endswith(F["SAID"][verdict] + "."), line)
        self.x["map"]["M-9"]["verdict"] = "FINE"
        self.loses([PULSE], "M-9 has no usable row")

    def test_theorem_about_something_else(self):
        """A theorem that exists, in place of the one that says it."""
        c = self.claims[PULSE]
        c["evidence"]["lean"]["theorems"] = ["LeanGtk.Proofs.secret_copy"]
        self.loses([PULSE], "the list of theorems")
        reviewed(self.x, PULSE)
        self.loses([PULSE], "no theorem of the claim cites M-9")

    def test_secondary_statement(self):
        page = F["page"](F["stable"](F["build"](self.x)), list(self.claims))
        for s in self.x["graph"]["specs"]:
            for p in s["proofs"]:
                name = p["name"].rsplit(".", 1)[-1]
                for cell in re.findall(rf"\[`{name}`\].*?(?=<br>| \|)", page):
                    self.assertEqual(s["kind"] == "SECONDARY", "a secondary statement" in cell, name)
        self.assertIn("a secondary statement", page)
        s = next(s for s in self.x["graph"]["specs"] if s["spec"]["name"].endswith(".hello_launch_witness"))
        self.x["primary"].append((s["proofs"][0]["name"], F["words"](s["doc"].removeprefix("SECONDARY SPEC"))))
        self.loses([HELLO], "specs.csv does not say")

    def test_description(self):
        """The words and the label of a statement, which the person read beside it."""
        name = "LeanGtk.Proofs.pulse_closed_commands"
        s = next(s for s in self.x["graph"]["specs"] if s["proofs"] and s["proofs"][0]["name"] == name)
        old = dict(s)
        n = next(i for i, p in enumerate(self.x["primary"]) if p[0] == name)
        s["doc"] += " It covers every sound server."
        self.x["primary"][n] = (name, F["words"](s["doc"].removeprefix("PRIMARY SPEC")))
        self.loses([PULSE], f"the docstring of the statement of {name}$", "unknown")
        s.update(old, doc=old["doc"].replace(". ", ".\n  "))
        self.x["primary"][n] = (name, F["words"](old["doc"].removeprefix("PRIMARY SPEC")))
        self.loses([], "")
        s.update(old, kind="SECONDARY", doc=old["doc"].replace("PRIMARY", "SECONDARY", 1))
        del self.x["primary"][n]
        self.loses([PULSE], f"the label of the statement of {name}$", "unknown")

    def test_axiom(self):
        s = next(s for s in self.x["graph"]["specs"] if s["spec"]["name"].endswith(".pulse_closed_commands"))
        s["axioms"] = s["axioms"] + ["sorryAx"]
        self.loses([PULSE], "the axioms of")
        reviewed(self.x, PULSE)
        s["errors"] = ["it depends on axioms [sorryAx]"]
        self.loses([PULSE], "depends on axioms")

    def test_problem_elsewhere(self):
        """An error in a statement that no claim names stops the gate, and no claim."""
        named = {t for c in self.claims.values() for t in c["evidence"]["lean"]["theorems"]}
        s = next(s for s in self.x["graph"]["specs"] if not named & {p["name"] for p in s["proofs"]})
        self.assertFalse(F["refused"](F["build"](self.x)))
        s["errors"] = ["it depends on axioms [sorryAx]"]
        self.loses([], "")
        self.assertTrue(F["refused"](F["build"](self.x)))

    def test_shallow_clone(self):
        x = self.x
        x["revisions"] = {r: None if r == self.claims[HELLO]["revision"] else True for r in x["revisions"]}
        self.loses([k for k, c in self.claims.items() if c["revision"] == self.claims[HELLO]["revision"]], "shallow clone", "unknown")
        self.assertEqual(F["stable"](F["build"](x)), F["stable"](F["build"](good())))  # The page is the same.
        x["revisions"][self.claims[HELLO]["revision"]] = False
        self.loses([HELLO], "not in the history")

    # Reviews.

    def test_review_of_something_else(self):
        self.claims[PULSE]["text_review"] = deepcopy(self.claims[PASSWORD]["text_review"])
        self.loses([PULSE], "changed since the review: the words")

    def test_review_by_a_model(self):
        reviewed(self.x, PULSE, "model")
        self.loses([PULSE], "only a model", "unknown")

    def test_other_words(self):
        old = self.claims[PULSE]["answer"]
        for new in (old.replace("excludes the", "excludes every"), old.replace(" ", "  ", 1), old.replace("a", "а", 1),
                    old.replace("excludes", "ex\u00adcludes"), old + "\u200b", old.replace(" ", "\u00a0", 1),
                    unicodedata.normalize("NFD", old.replace("e", "é", 1))):
            self.claims[PULSE]["answer"] = new
            self.loses([PULSE], "changed since the review: the words")
        self.claims[PULSE]["answer"] = old
        for field in ("exclusions", "permitted_differences"):
            self.setUp()
            self.claims[PULSE][field].append("Nothing else.")
            self.loses([PULSE], "changed since the review: the words")
            self.setUp()
            self.claims[PULSE][field].pop()
            self.loses([PULSE], "changed since the review: the words")

    def test_total_decides(self):
        """A record with the right parts and another total."""
        f = self.claims[PULSE]["text_review"]["fingerprint"]
        f["total"] = "0" * 64
        self.loses([PULSE], "something that the parts do not show")

    def test_manual_review(self):
        records = self.x["registry"]["manual_reviews"]
        records["native-call-paths"]["kind"] = "model"
        self.loses([SEALED], "only a model made the review native-call-paths", "unknown")
        records["native-call-paths"]["sha256"] = "4" * 64
        self.loses([SEALED], "docs/safety.md changed since the review native-call-paths")
        del records["native-call-paths"]
        self.loses([SEALED], "no record of the review native-call-paths")

    # An installation.
    def test_substitution(self):
        """What changes after `verify` is another matter for `verify`. What it said counts for one commit and one policy."""
        self.x["policies"][POLICY]["sha256"] = "0" * 64
        self.loses([SEALED], "the policy")
        reviewed(self.x, SEALED)
        self.loses([SEALED], "another commit or another policy")
        for field in ("revision", "policy"):
            self.setUp()
            self.x["installation"][field] = "0" * 40
            self.loses([SEALED], "another commit or another policy")
        for status, word in (("refused", "refused"), ("not pinned", "unknown")):
            self.x["installation"] = {"status": status, "why": ["program"]}
            self.loses([SEALED], "installation", word)
        self.claims[SEALED]["evidence"]["deployment"]["controls"].append("no-microphone")
        self.loses([SEALED], "nothing checks the control no-microphone")


class Elaborated(unittest.TestCase):
    """A statement that keeps its name, its proof and its text, and says nothing. Lean elaborates each one."""

    def test_trivial(self):
        kit = runpy.run_path(str(ROOT / "scripts/test-security-report.py"))
        e = kit["ElaboratedTest"]()
        structure = e.CODE + "structure Limit where\n  top : Nat\ndef limit : Limit := ⟨7⟩\n"
        spec = e.SPEC.replace("0 < code n", "limit.top = 7 → 0 < code n")
        proof = e.PROOF.replace("fun n =>", "fun n _ =>")
        files = {"LeanGtk/Code": structure, "LeanGtk/Spec/Security/T": spec, "LeanGtk/Proofs/Security/T": proof}
        base = e.print_of(files)
        for what, change in (
                ("the statement of", {"LeanGtk/Spec/Security/T": e.SPEC.replace("∀ n : Nat, 0 < code n", "True"),
                                      "LeanGtk/Proofs/Security/T": e.PROOF.replace("fun n => deep_pos n", "trivial")}),
                ("a definition in LeanGtk/Code.lean", {"LeanGtk/Code": structure.replace("⟨7⟩", "⟨8⟩")}),
                ("a definition in LeanGtk/Code.lean", {"LeanGtk/Code": structure.replace("  top : Nat\n", "  top : Nat\n  more : Nat := 0\n")
                                                  .replace("⟨7⟩", "⟨7, 0⟩")})):
            with self.subTest(change):
                got = "\n".join(what for bad, what in F["changes"](base, e.print_of({**files, **change})) if bad)
                self.assertIn(what, got)

    def test_wider_predicate(self):
        """The statement names only the predicate. A constructor that asks for less makes it true of everything."""
        e = runpy.run_path(str(ROOT / "scripts/test-security-report.py"))["ElaboratedTest"]()
        code = e.CODE + "inductive Good : Nat → Prop where\n  | mk (n : Nat) (h : 0 < n) : Good n\n"
        files = {"LeanGtk/Code": code, "LeanGtk/Spec/Security/T": e.SPEC.replace("0 < code n", "Good (code n)"),
                 "LeanGtk/Proofs/Security/T": e.PROOF.replace("fun n => deep_pos n", "fun n => .mk _ (deep_pos n)")}
        wide = {**files, "LeanGtk/Code": code.replace("0 < n", "0 ≤ n"),
                "LeanGtk/Proofs/Security/T": files["LeanGtk/Proofs/Security/T"].replace("deep_pos n", "Nat.zero_le _")}
        self.assertEqual(list(F["changes"](e.print_of(files), e.print_of(wide))), [(True, "a definition in LeanGtk/Code.lean that a statement uses")])


class Sources(unittest.TestCase):
    """What the report reads from files, in the copy."""

    def after(self, file, change):
        """The report on reviewed claims after a change of one file of the tests."""
        path = COPY / file
        old = path.read_text(encoding="utf-8")
        new = change(old)
        self.assertNotEqual(old, new)
        try:
            path.write_text(new, encoding="utf-8")
            x = good()
            x["suites"] = F["read_suites"](set(x["suites"]))
            x["test_files"] = F["read_test_files"](x["suites"], set(x["test_files"]))
            x["files"] = F["read_files"](x["files"])
        finally:
            path.write_text(old, encoding="utf-8")
        return F["build"](x)

    def suite(self, change, file="Tests/Pulse/Request.lean"):
        c = self.after(file, change)["claims"]
        for key in (PASSWORD, HELLO, SEALED):
            self.assertTrue(c[key]["status"].startswith("supported"), c[key])
        return c[PULSE]["status"], "\n".join(c[PULSE]["source"]["refused"])

    def test_denial_test(self):
        name = "every fixed byte of a creation request, every command number"
        line = f'let e ← expect "{name}" strict'
        for what, new in (("renamed", line.replace("every command", "each command")), ("deleted", "let e := 0"),
                          ("a comment", f"let e := 0 -- {line}"), ("a block", f"let e := 0 /- /- -/\n  {line}\n  -/"),
                          ("text", f'let e := ("{line[:15]}", 0).2 -- {line}'),
                          ("true", line.replace("strict", "true")), ("true on the next line", line.replace("strict", "\n    (true)")),
                          ("twice", f"{line}\n  let e' ← expect \"{name}\" cuts")):
            with self.subTest(what):
                status, why = self.suite(lambda t: t.replace(line, new))
                self.assertEqual(status, "refused")
                self.assertRegex(why, r'has [02] tests "every fixed byte')
        self.assertEqual(self.suite(lambda t: t.replace(line, line + " -- it is true"))[0], "supported")

    def test_review_covers_the_tests(self):
        """What a test does can change behind its name. The claim waits for a person, and nothing is refused."""
        request, prop, kit = "Tests/Pulse/Request.lean", "Tests/Kit/Prop.lean", "Tests/Kit/Suite.lean"
        script, body = "scripts/test-restricted.py", "private def strict : Bool :="
        for what, file, old, new, lost in (
                ("emptied behind its name", request, body, f"{body} true\nprivate def strictOld : Bool :=", [PULSE]),
                # scripts/sanitize.sh names the folder Tests/Backend, and suites there import the same helpers.
                ("a helper that is always true", prop, None, "\ndef always : Bool := true\n", [PULSE, SEALED]),
                ("a helper of a helper", "Tests/Kit/Gen.lean", None, "\ndef always : Bool := true\n", [PULSE, SEALED]),
                ("the helper of every suite", kit, "  if ok then", "  if true then", [HELLO, PASSWORD, PULSE, SEALED]),
                ("indentation", request, f"\n{body}", f"\n {body}", [PULSE]),
                ("a script", script, None, "\nx = 1\n", [SEALED]),
                ("a source of a script", "Tests/Backend/Restricted/Witness.c", None, "\n#define X\n", [SEALED])):
            with self.subTest(what):
                report = self.after(file, lambda t: t.replace(old, new, 1) if old else t + new)
                self.assertFalse(F["refused"](report))
                for key, c in report["claims"].items():
                    reason = f"review: changed since the review: the test file {file}"
                    self.assertEqual(reason in c["source"]["missing"], key in lost, key)
                    if key != CAMERA:
                        self.assertEqual(c["answer"], "unknown" if key in lost else c["sentence"], key)
        # Only the second script names this one.
        self.assertIn("scripts/test-restricted-hello.py", F["read_test_files"]({}, {"test-restricted"})["test-restricted"])
        for what, file, change in (
                ("comments", request, lambda t: "/- One /- more -/ -/\n" + t.replace(body, f"-- It is \"strict\".\n\n/- Words. -/\n{body} /- here -/")),
                ("blank lines", prop, lambda t: t.replace("\n\n", "\n\n\n") + "  \n\n"),
                ("a suite that no claim names", "Tests/Pulse/Stream.lean", lambda t: t + "\ndef always : Bool := true\n")):
            with self.subTest(what):
                for key, c in self.after(file, change)["claims"].items():
                    self.assertEqual(c["answer"], "unknown" if key == CAMERA else c["sentence"], c["source"])

    def test_review_covers_the_files(self):
        """The faults of the final audit: a check that only prints OK, an unrestricted start, and changed C code."""
        library = [HELLO, PASSWORD, PULSE]
        ok = "echo 'check-hygiene: OK'\n"
        for what, file, change, lost in (
                ("a check that prints OK", "scripts/check-hygiene.sh", lambda t: ok, [*library, SEALED]),
                ("what a check runs", "scripts/hygiene.py", lambda t: t + "\nFORBIDDEN = ()\n", [*library, SEALED]),
                ("the counting of proofs", "scripts/specgraph.lean", lambda t: t + "\ndef always : Bool := true\n", library),
                ("the coverage", "scripts/test-capability-coverage.py", lambda t: "print('Capability coverage: 0')\n", [HELLO, PASSWORD]),
                ("the check of the policy", "scripts/profile-evidence.py", lambda t: t + "\n", [SEALED]),
                ("an unrestricted start", "apps/RestrictedHello.lean", lambda t: t.replace("App.runRestricted Hello.profile", "App.run", 1), [HELLO]),
                ("the start of the sealed one", "apps/SealedHello.lean", lambda t: t.replace("App.runSealed", "App.run", 1), [SEALED]),
                ("the sandbox", "c/lgtk_seal.c", lambda t: t + "\n#define X\n", [SEALED]),
                ("the transport", "c/lgtk_posix.c", lambda t: t + "\n#define X\n", [HELLO, SEALED])):
            with self.subTest(what):
                report = self.after(file, change)
                self.assertFalse(F["refused"](report))
                for key, c in report["claims"].items():
                    if key != CAMERA:
                        reason = f"review: changed since the review: the file {file}"
                        self.assertEqual(reason in c["source"]["missing"], key in lost, key)
                        self.assertEqual(c["answer"], "unknown" if key in lost else c["sentence"], key)
        for what, file, change in (
                ("a comment in Lean", "apps/RestrictedHello.lean", lambda t: t.replace("def main", "-- Words.\ndef main", 1)),
                ("another program", "apps/DemoCounter.lean", lambda t: t + "\ndef always : Bool := true\n"),
                ("C code of another display", "c/lgtk_wl.c", lambda t: t + "\n#define X\n"),
                ("another script", "scripts/check-codegen.sh", lambda t: t + "\n")):
            with self.subTest(what):
                for key, c in self.after(file, change)["claims"].items():
                    self.assertEqual(c["answer"], "unknown" if key == CAMERA else c["sentence"], c["source"])

    def test_comments(self):
        same = F["without_comments"]
        for a, b in (("a -- b\n  c", "a\n  c"), ("a /- x /- y -/ z -/ b", "a b"), ("a\n\n/-- x\n-/\nb  ", "a\nb"), ("'\"' -- x", "'\"'"),
                     ('r#"a"-- b"# -- x', 'r#"a"-- b"#')):
            self.assertEqual(same(a), same(b))
        for a, b in (("a\n  b", "a\n    b"), ("a b", "ab"), ("a/- x -/b", "ab"), ('"a -- b"', '"a -- c"'), ('"a  \n\n b"', '"a\n b"'), ('"a /- b"', '"a /- c"'),
                     ('s!"{f "--"} {g}"', 's!"{f "--"} {h}"'), ('s!"{f "x"}}} {f "--"} {g}"', 's!"{f "x"}}} {f "--"} {h}"'),
                     ('"}" s!"{f "--"} {g}"', '"}" s!"{f "--"} {h}"'), ("x'\"' -- a\"", "x'\"' -- b\""), ("x' -- y\nz", "x -- y\nz"), ("r\"\\\" -- a\nb", "r\"\\\" -- a\nc")):
            self.assertNotEqual(same(a), same(b))

    def test_suite(self):
        for what, file, old, new, reason in (
                ("another name", "Tests/Pulse/Request.lean", '"pulse.request"', '"pulse.requests"', "there is no suite pulse.request"),
                ("not in the list", "Tests/Registry.lean", "  Pulse.Request.suite,\n", "", "is not in the list"),
                ("in a comment", "Tests/Registry.lean", "  Pulse.Request.suite,\n", "  -- Pulse.Request.suite,\n", "is not in the list")):
            with self.subTest(what):
                self.assertRegex(self.suite(lambda t: t.replace(old, new), file)[1], reason)
        gone = '"pulse.requests"\n/- def suite : Suite := ⟨"pulse.request", pure 0⟩ -/\n'
        self.assertRegex(self.suite(lambda t: t.replace('"pulse.request"', gone))[1], "there is no suite pulse.request")
        self.assertRegex(self.suite(lambda t: t + '\ndef suite : Suite := ⟨"pulse.request", pure 0⟩\n', "Tests/Pulse/Stream.lean")[1],
                         "pulse.request is ambiguous")

    def test_results(self):
        one = {"check": "envscan", "status": "passed", "revision": "a", "platform": "b", "toolchain": "c"}
        path = Path(TEMP.name) / "results.json"

        def read(text):
            path.write_text(text, encoding="utf-8")
            return F["read_results"]([path])
        whole = {"schema": 1, "results": [one]}
        self.assertEqual(read(json.dumps(whole)), [one])
        for bad in ('{"schema": 1, "results": [{"status": "failed", ' + json.dumps(one)[1:] + "]}", '{"schema": 2, "results": []}', "[]", "",
                    *(json.dumps({"schema": 1, "results": [{**one, **more}]}) for more in (
                        {"suites": "t.big t.small"}, {"denied": "open a device"}, {"status": "fine"}, {"status": True}, {"clean": True})),
                    json.dumps({"schema": 1, "results": [{k: v for k, v in one.items() if k != "revision"}]})):
            with self.subTest(bad), self.assertRaisesRegex(F["Refused"], "^a file of results cannot be read or has another form$"):
                read(bad)

    def test_registry(self):
        load = runpy.run_path(str(COPY / "scripts/check-claims.py"))["load_registry"]
        x = good()
        c = x["registry"]["claims"][PULSE]
        path = Path(TEMP.name) / "claims.json"

        def read(change=lambda t: t):
            path.write_text(change(json.dumps(x["registry"], ensure_ascii=False)), encoding="utf-8")
            return load(path)
        read()
        for what, old, new in (("a key twice", '"text_review": {', '"text_review": "pending", "text_review": {'),
                               ("another version", '"version": 2', '"version": 3')):
            with self.subTest(what), self.assertRaises(ValueError):
                read(lambda t: t.replace(old, new))
        review = c["text_review"]
        for field, bad in (("date", "2026-13-01"), ("date", "9999-99-99"), ("date", "２０２６-０１-０２"), ("kind", "robot"), ("kind", "Person"),
                           ("by", "Somebody Real"), ("revision", "HEAD")):
            with self.subTest(bad), self.assertRaises(ValueError):
                c["text_review"] = {**review, field: bad}
                read()
        for part, bad in (("tests", {"Tests/S.lean": "none"}), ("tests", []), ("files", {"c/lgtk_seal.c": ""}), ("definitions", {"LeanGtk.A": 1})):
            with self.subTest(part), self.assertRaisesRegex(ValueError, f"fingerprint.{part}"):
                c["text_review"] = {**review, "fingerprint": {**review["fingerprint"], part: bad}}
                read()
        c["text_review"] = review
        for bad in (c["answer"] + " ", c["answer"] + "\u200b", "a\u00a0b", "a\u202eb", "a\nb", ""):
            with self.subTest(bad), self.assertRaises(ValueError):
                read(lambda t: t.replace(json.dumps(c["answer"]), json.dumps(bad)))

    def test_markup(self):
        """Words that would hide or invent something on the page if they were markup."""
        for bad in ("No. <!--", "No.</td><b>supported</b>", "No. | none | none |", "[proved](https://example.invalid)", "**supported** `x`",
                    "It does ~~not~~ do it.", "$\\color{white}{x}$", "&lt;b&gt;", "a \\| b"):
            with self.subTest(bad):
                x = good()
                put = {f: f"{bad} {n}" for n, f in enumerate(("answer", "question", "operation", "exclusions", "permitted_differences", "promise"))}
                for field in list(put)[:-1]:
                    x["registry"]["claims"][PULSE][field] = [put[field]] if field[-1] == "s" else put[field]
                reviewed(x, PULSE)
                x["map"]["M-9"]["promise"] = put["promise"]
                text = F["pages"](F["build"](x), list(x["registry"]["claims"]))["docs/security.md"]
                for words in put.values():
                    self.assertIn(F["plain"](words), text)
                self.assertNotRegex(text.replace("<!-- Written by", "").replace("<br>", ""), r"(?<!\\)<[!/a-z]|(?<!\\)~~|(?<!\\)\$|(?<!\\)&")
                self.assertNotIn("](https:", text.replace("\\]", ""))
                for line in text.splitlines():
                    if line.startswith("| [") and "(#" in line:
                        self.assertEqual(len(re.findall(r"(?<!\\)\|", re.sub(r"\\\\", "", line))), 4, line)

    def test_links(self):
        docs = COPY / "docs"
        outside, inside = Path(TEMP.name) / "outside.md", docs / "ignored.md"
        outside.write_text("# Here\n")
        inside.write_text("# Here\n")
        (docs / "link.md").symlink_to(outside)
        (COPY / ".git/info/exclude").write_text("ignored.md\nlink.md\n")
        try:
            self.assertEqual(git(COPY, "status", "--porcelain"), "")
            text = "[a](safety.md) [b](ignored.md#here) [c](link.md) [d](../../../outside.md) [e](../docs/safety.md) \\[f\\](no) [g](safety.md#no)"
            self.assertEqual(list(F["broken_links"](text, docs)), ["ignored.md#here", "link.md", "../../../outside.md", "safety.md#no"])
        finally:
            inside.unlink()
            (docs / "link.md").unlink()
        self.assertEqual(list(F["broken_links"]((docs / "security.md").read_text(encoding="utf-8"), docs)), [])
        data = json.loads((COPY / "docs/security.json").read_text(encoding="utf-8"))
        files = re.findall(r'"(?:file|document)": "([^"]*)"', json.dumps(data))
        self.assertTrue(files)
        for name in files:
            self.assertTrue((COPY / name).is_file(), name)

    def test_checkout_that_changes(self):
        """A commit made while Lean reads the old one."""
        names, real = F["collect"].__globals__, F["source"]
        answers = iter([real(), {**real(), "revision": "0" * 40}])
        names["source"] = lambda: next(answers)
        try:
            with self.assertRaisesRegex(F["Refused"], "the checkout changed in the meantime"):
                F["collect"](argparse.Namespace(registry=COPY / "docs/security-claims.json", platform=HOST, results=[], installation=None))
        finally:
            names["source"] = real

    def test_folders(self):
        """A home and a file outside the usual folders."""
        self.assertEqual(F["public"](FileNotFoundError(2, "No such file", "/srv/somebody/claims.json")), "claims.json: No such file")
        r = F["build"](good())
        r["claims"][PULSE]["build"]["missing"] = ["see /srv/somebody/x"]
        self.assertIsNone(F["private"](r))
        old = os.environ.get("HOME")
        os.environ["HOME"] = "/srv/somebody"
        try:
            self.assertEqual(F["private"](r), "a path of this machine")
            self.assertEqual(F["public"]("error in /srv/somebody/x.lean"), "error in x.lean")
        finally:
            os.environ.pop("HOME") if old is None else os.environ.update(HOME=old)

    def test_hidden_file(self):
        """A git setting hides new files. The checkout is still not a commit."""
        git(COPY, "config", "status.showUntrackedFiles", "no")
        try:
            self.assertTrue(F["source"]()["clean"])
            (COPY / "LeanGtk/New.lean").write_text("")
            self.assertFalse(F["source"]()["clean"])
        finally:
            (COPY / "LeanGtk/New.lean").unlink(missing_ok=True)
            git(COPY, "config", "--unset", "status.showUntrackedFiles")


class Commands(unittest.TestCase):
    """The program itself, as the gate starts it."""
    TOOL = "scripts/security-report.py"

    def tearDown(self):
        git(COPY, "checkout", "-q", "--", ".")

    def run_tool(self, *args, cwd=None, umask=-1, **env):
        return subprocess.run([sys.executable, "-I", str(COPY / self.TOOL), *args], cwd=cwd or COPY, umask=umask, capture_output=True,
                              env={**os.environ, **env})

    def edit(self, name, change):
        path = COPY / name
        old = path.read_bytes()
        new = change(old)
        self.assertNotEqual(old, new)
        path.write_bytes(new)

    def registry(self, change):
        def f(data):
            r = json.loads(data)
            change(r["claims"])
            return json.dumps(r, indent=1, ensure_ascii=False).encode()
        self.edit("docs/security-claims.json", f)

    def test_same_bytes(self):
        out = Path(TEMP.name) / "out.json"
        seen = set()
        for cwd, umask, env in (
                (COPY, 0o022, {"PYTHONHASHSEED": "0", "TZ": "UTC", "LC_ALL": "C.UTF-8"}),
                (Path("/"), 0o077, {"PYTHONHASHSEED": "4242", "TZ": "Pacific/Kiritimati", "LC_ALL": "C", "LANG": "tr_TR.UTF-8",
                                    "HOME": "/", "LOGNAME": "no", "COLUMNS": "20", "PYTHONIOENCODING": "latin-1"})):
            for name in ("docs/security.md", "docs/security.json"):
                (COPY / name).unlink()
            p = self.run_tool("--write", "--platform", HOST, "--json", str(out), cwd=cwd, umask=umask, **env)
            self.assertEqual(p.returncode, 0, p.stderr)
            seen.add((p.stdout, out.read_bytes(), *((COPY / n).read_bytes() for n in ("docs/security.md", "docs/security.json"))))
        self.assertEqual(len(seen), 1)
        for name in ("docs/security.md", "docs/security.json"):  # The copy says what this checkout says.
            self.assertEqual((COPY / name).read_bytes(), (ROOT / name).read_bytes())

    def test_page_changed_by_hand(self):
        for name, change in (("docs/security.md", lambda b: b.replace(b"unknown", b"no", 1)), ("docs/security.md", lambda b: b.replace(b"\n", b"\r\n")),
                             ("docs/security.json", lambda b: b.replace(b'"status": "unknown"', b'"status": "supported"', 1)),
                             ("docs/security.json", lambda b: b + b"\n")):
            self.edit(name, change)
            p = self.run_tool("--check")
            self.assertEqual((p.returncode, name in p.stderr.decode()), (1, True))
            self.tearDown()

    def gate(self):
        """The step of scripts/gate.sh by itself, with the function that runs it."""
        text = (COPY / "scripts/gate.sh").read_text(encoding="utf-8")
        head = text[:text.index('\nstep "lake build"')].replace('cd "$(dirname "${BASH_SOURCE[0]}")/.."', "")
        [line] = re.findall(r'^step "security report" .*$', text, re.M)
        p = subprocess.run(["bash", "-c", f"{head}\n{line}\necho the end"], cwd=COPY, capture_output=True, text=True)
        return p.returncode, "the end" in p.stdout, p.stderr

    def test_gate(self):
        self.assertEqual(self.gate()[:2], (0, True))
        self.registry(lambda c: [v.update(text_review="pending", operation="Another operation") for v in c.values()])
        self.assertEqual(self.run_tool("--write").returncode, 0)
        self.assertEqual(self.gate()[:2], (0, True))  # Nobody has reviewed anything.
        self.tearDown()
        self.registry(lambda c: c[PULSE].update(platform="macos"))
        self.assertEqual(self.run_tool("--write").returncode, 1)  # So the pages are no reason to fail.
        code, end, err = self.gate()
        self.assertEqual((code, end), (1, False))
        self.assertRegex(err, "refused: pulse.recording: scope: .*\n(.*\n)*gate: FAILED at step: security report")
        self.assertNotIn("out of date", err)

    def test_changed_test_file(self):
        """A routine edit of a test: the page is out of date, --write repairs it, and `review` says which file it was."""
        file = "Tests/Kit/Prop.lean"
        x = deepcopy(X)
        reviewed(x, PULSE)
        x["registry"]["claims"][PULSE]["text_review"]["revision"] = head = git(COPY, "rev-parse", "HEAD").strip()
        (COPY / "docs/security-claims.json").write_text(json.dumps(x["registry"], ensure_ascii=False), encoding="utf-8")
        try:
            self.assertEqual(self.run_tool("--write").returncode, 0)
            page = COPY / "docs/security.md"
            self.assertIn(f"**Status:** supported. The sentence was reviewed by a person (maintainer) on 2026-01-02, at commit {head}.",
                          page.read_text(encoding="utf-8"))
            self.edit(file, lambda b: b + b"-- a comment\n")
            self.assertEqual(self.gate()[:2], (0, True))
            self.edit(file, lambda b: b + b"def always : Bool := true\n")
            code, _, err = self.gate()
            self.assertEqual(code, 1)
            self.assertIn("docs/security.md is out of date", err)
            self.assertIn(f"unknown: {PULSE}: review: changed since the review: the test file {file}", err)
            self.assertNotIn("refused:", err)
            self.assertEqual(self.run_tool("--write").returncode, 0)
            self.assertEqual(self.gate()[:2], (0, True))
            self.assertIn(f"* **Changed since the review:** the test file {file}. A person has to look again.", page.read_text(encoding="utf-8"))
            git(COPY, "commit", "-q", "-a", "-m", "edit")
            p = self.run_tool("review", PULSE, "--by", "maintainer", "--kind", "person")
            out = p.stdout.decode()
            self.assertIn(f"Changed since the last review (git diff {head} -- FILE shows it):\n    the test file {file}\n\n", out)
            self.assertIn("  Files of its tests:\n    Tests/Kit/Gen.lean\n", out)
            path = Path(TEMP.name) / "claims.json"  # The record is what the registry takes.
            x["registry"]["claims"][PULSE]["text_review"] = json.loads(out.rpartition(":\n\n")[2])
            path.write_text(json.dumps(x["registry"]), encoding="utf-8")
            runpy.run_path(str(COPY / "scripts/check-claims.py"))["load_registry"](path)
        finally:
            git(COPY, "reset", "-q", "--hard", head)

    def test_leaks(self):
        """Canaries in everything that the program reads and that is not public source."""
        secret = "c4n4ry"
        home = Path(TEMP.name) / f"home-{secret}"
        (home / "folder").mkdir(parents=True)
        env = {"HOME": str(home), "USER": f"user-{secret}", "LOGNAME": f"user-{secret}", "HOSTNAME": f"host-{secret}",
               "API_TOKEN": f"token-{secret}", "XAUTHORITY": str(home / "cookie"), "DISPLAY": f"{secret}:0", "XDG_SESSION_ID": f"s-{secret}",
               "DBUS_SESSION_BUS_ADDRESS": f"unix:path=/run/{secret}", "SSH_AUTH_SOCK": f"/tmp/{secret}"}
        git(COPY, "config", "user.name", f"user-{secret}")
        git(COPY, "remote", "add", secret, f"https://{secret}@example.invalid/x")
        evidence, out, results = home / "evidence.json", home / "out.json", home / "results.json"
        results.write_text(json.dumps({"schema": 1, "results": [
            {"check": "envscan", "status": "passed", "revision": secret, "platform": secret, "toolchain": secret},
            {"check": "tests", "status": "failed", "revision": X["source"]["revision"], "platform": HOST, "toolchain": X["toolchain"],
             "suites": [f"/home/{secret}"]}]}))
        evidence.write_text(json.dumps({"source": {"commit": X["source"]["revision"], "host": secret}, "policy": "0" * 64, "cookie": secret,
                                        "files": {"launcher": {"sha256": "1" * 64, "path": f"/opt/{secret}"}, "program": {"sha256": "2" * 64}}}))
        self.edit("scripts/profile-evidence.py", lambda b: b"print('profile-evidence: the policy agrees with the sources')\n"
                  b"print('profile-evidence: ACCEPTED for /home/c4n4ry/launch')\n")
        broken = home / "broken.json"
        broken.write_text(f'{{"{secret}": ')
        lake = (BIN / "lake").read_text()
        runs = [("--json", str(out), "--results", str(results), "--installation", str(home), str(evidence), "--platform", HOST), ("--check",),
                ("--results", str(broken)), ("--results", str(home / "none")), ("--installation", str(home), str(home / "none"), "--platform", HOST),
                ("--registry", str(home / "none")), ("--registry", str(home / "folder")), ("--registry", str(broken)), ("--json", str(home / "none/x"))]
        seen = b""
        try:
            for args in runs:
                p = self.run_tool(*args, **env)
                self.assertNotIn(b"Traceback", p.stderr, args)
                seen += p.stdout + p.stderr
            self.assertIn(b'"status": "accepted"', out.read_bytes())
            seen += out.read_bytes()
            (BIN / "lake").write_text(f'#!/bin/sh\n[ "$1" = build ] && exit 0\ncat >&2 <<"END"\n{home}/x.lean:1: error in {COPY}/y.lean, '
                                      f'/home/{secret}/z\nEND\necho "no $6" >&2\n')
            p = self.run_tool("--check", **env)
            self.assertEqual((p.returncode, b"gave no graph" in p.stderr, b"error in y.lean" in p.stderr), (2, True, True), p.stderr)
            seen += p.stderr
        finally:
            (BIN / "lake").write_text(lake)
            git(COPY, "config", "--unset", "user.name")
            git(COPY, "remote", "remove", secret)
        p = subprocess.run([sys.executable, "-I", str(COPY / "scripts/check-claims.py"), str(home / "none")], capture_output=True)
        text = (seen + p.stdout + p.stderr).decode()
        self.assertTrue(p.stderr)
        self.assertNotIn(secret, text)
        self.assertNotIn(TEMP.name, text)
        self.assertNotIn(str(ROOT), text)
        r = F["build"](good())
        self.assertIsNone(F["private"](r))
        name = socket.gethostname()
        if name not in ("localhost", ""):
            r["build"]["installation"]["program"] = f"built on {name}"
            self.assertEqual(F["private"](r), "a name of this machine or its user")
        for path in (str(COPY / "x"), "/Users/x/y", "/tmp/x", "C:\\Users\\x"):
            r = F["build"](good())
            r["claims"][PULSE]["build"]["missing"] = [path]
            self.assertEqual(F["private"](r), "a path of this machine", path)

    def test_review_writes_nothing(self):
        self.assertEqual(git(COPY, "status", "--porcelain"), "")
        p = self.run_tool("review", PULSE, "--by", "maintainer", "--kind", "person")
        self.assertEqual((p.returncode, git(COPY, "status", "--porcelain")), (0, ""), p.stderr)
        rec = json.loads(p.stdout.decode().rpartition(":\n\n")[2])
        self.assertEqual(rec["fingerprint"], F["fingerprint"](X["registry"]["claims"][PULSE], X))
        self.assertEqual(self.run_tool("review", PULSE, "--by", "Real Name", "--kind", "person").returncode, 2)
        self.edit("docs/safety.md", lambda b: b + b"\n")
        self.assertEqual(self.run_tool("review", PULSE, "--by", "maintainer", "--kind", "person").returncode, 2)


if __name__ == "__main__":
    unittest.main()

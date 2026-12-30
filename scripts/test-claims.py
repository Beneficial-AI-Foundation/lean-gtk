"""Exercise draft evidence validation (review/PLAN.md §10a) with local fixtures."""

from copy import deepcopy
import json
from pathlib import Path
import re
import runpy
from tempfile import TemporaryDirectory
import unittest

schema = runpy.run_path(str(Path(__file__).with_name("check-claims.py")))
load_registry = schema["load_registry"]


class RegistryTest(unittest.TestCase):
    def setUp(self):
        self.data = deepcopy(load_registry())
        self.claim = self.data["claims"]["password.copy-cut"]

    def reject(self, reason, raw=None):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "claims.json"
            path.write_text(raw if raw is not None else json.dumps(self.data), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, reason):
                load_registry(path)

    def test_duplicate(self):
        self.reject("duplicate JSON key", '{"version":1,"version":1}')

    def test_missing_proof(self):
        self.claim["evidence"]["lean"]["theorems"] = []
        self.reject("lean.theorems")

    def test_unknown_dependency(self):
        self.claim["dependencies"] = ["absent"]
        self.reject("unknown dependency")

    def test_cycle(self):
        self.claim["dependencies"] = ["pulse.recording"]
        self.data["claims"]["pulse.recording"]["dependencies"] = ["password.copy-cut"]
        self.reject("cycle")

    def test_self_certification(self):
        self.claim["evidence"]["tests"]["status"] = "passed"
        self.reject("tests.status")

    def test_missing_category(self):
        del self.claim["evidence"]["deployment"]
        self.reject("evidence must have exactly")

    def test_files(self):
        """Every script of a static check, the start of a program and its C code are in the list, and it names files only."""
        for key, file in (("password.copy-cut", "scripts/hygiene.py"), ("pulse.recording", "scripts/specgraph.lean"),
                          ("hello.clipboard", "apps/RestrictedHello.lean"), ("hello.clipboard", "c/lgtk_posix.c"),
                          ("hello.camera", "apps/DemoHello.lean"), ("sealed-hello.camera", "c/lgtk_seal.c")):
            with self.subTest(file):
                files = self.data["claims"][key]["files"]
                files.remove(file)
                self.reject(rf"{key}.files lacks {file}")
                files.append(file)
        files = self.claim["files"]
        for bad in ("scripts/../x.py", "/etc/passwd", "scripts", "LeanGtk/App/Hello.lean", files[0]):
            with self.subTest(bad):
                self.claim["files"] = [*files, bad]
                self.reject("password.copy-cut.files")
        del self.claim["files"]
        self.reject("must have exactly")

    def test_files_of_the_checks(self):
        """The table names each check of the report, its script, and every script that this one runs."""
        root = Path(__file__).resolve().parents[1]
        checks = runpy.run_path(str(root / "scripts/security-report.py"))["CHECKS"]["static"]
        table = schema["STATIC_FILES"]
        self.assertEqual(checks.keys(), table.keys())
        for name, (command, _) in checks.items():
            [script] = [w for w in command if w.startswith("scripts/")]
            self.assertIn(script, table[name])
            if script.endswith(".sh"):
                code = [line for line in (root / script).read_text(encoding="utf-8").splitlines() if not line.lstrip().startswith("#")]
                runs = {f"scripts/{n}" for line in code if re.search(r"python3|lean --run", line)
                        for n in re.findall(r'(?:scripts|\$here)/([\w-]+\.(?:py|lean))', line)}
                self.assertTrue(runs)
                self.assertEqual(table[name], runs | {script})


if __name__ == "__main__":
    unittest.main()

"""Exercise draft evidence validation (review/PLAN.md §10a) with local fixtures."""

from copy import deepcopy
import json
from pathlib import Path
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


if __name__ == "__main__":
    unittest.main()

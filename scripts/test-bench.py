"""S9 collector checks for Plan §8. Run python3 -I scripts/test-bench.py."""

from decimal import Decimal
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

bench = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("bench.py"))))
ROWS = "S9,1,7000000,433844864,192000\nS9,2,8000000,433844864,192000\n"


class SoundControl(unittest.TestCase):
    def test_equivalent_core_share(self):
        rows = bench.parse("S9", 2, ROWS)
        self.assertEqual(bench.summarize("S9", rows), {"S9.cpu.pct": Decimal("0.75")})

    def test_reject_incomplete_or_different_audio(self):
        for bad in (ROWS.splitlines()[0], ROWS.replace(",2,", ",1,"),
                    ROWS.replace("7000000", "0"), ROWS.replace("433844864", "0"),
                    ROWS.replace("192000", "191999")):
            with self.assertRaises(ValueError):
                bench.parse("S9", 2, bad)

    def test_paired_replay(self):
        with TemporaryDirectory() as tmp, patch("subprocess.check_output", return_value=ROWS) as run:
            args = SimpleNamespace(out=Path(tmp), rounds=10, frames={"S9": 2})
            arms = {"reference": "a", "candidate": "b"}
            rows = bench.collect(args, arms, 2, "S9")
            self.assertEqual(list(rows), ["candidate", "reference"])
            self.assertEqual([c.args[0] for c in run.call_args_list],
                             [["b", "S9-control", "2"], ["a", "S9-control", "2"]])
            self.assertEqual(bench.collect(args, arms, 2, "S9"), rows)
            checkpoint = args.out / "round-002-S9.json"
            checkpoint.write_text(checkpoint.read_text().replace("433844864", "1", 1))
            with self.assertRaises(ValueError):
                bench.collect(args, arms, 2, "S9")
            self.assertEqual(run.call_count, 2)


if __name__ == "__main__":
    unittest.main()

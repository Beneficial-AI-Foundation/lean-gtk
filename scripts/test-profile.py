"""Deterministic GDB/MI fixtures for Plan §8.2. Run python3 -I scripts/test-profile.py."""

import io
from pathlib import Path
import runpy
from types import SimpleNamespace
import unittest

sampler = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("profile_agg.py"))))


class Sampling(unittest.TestCase):
    def test_every_thread(self):
        record = '^done,thread-ids={thread-id="3",thread-id="1"},current-thread-id="3",number-of-threads="2"'
        self.assertEqual(sampler.threads(record), ["3", "1"])
        with self.assertRaises(ValueError):
            sampler.threads(record.replace('thread-id="1"', 'thread-id="3"'))
        with self.assertRaises(ValueError):
            sampler.threads(record.replace('threads="2"', 'threads="3"'))

    def test_frames_not_addresses(self):
        record = ('^done,stack=[frame={level="0",addr="0xff",func="lean_nat_gcd"},'
                  'frame={level="1",addr="0x0",func="??"}]')
        self.assertEqual(sampler.symbols(record), ("lean_nat_gcd", "??"))
        with self.assertRaises(ValueError):
            sampler.symbols(record.replace(',func="??"', ''))

    def test_occupancy_and_recursion(self):
        result = sampler.Profile()
        with self.assertRaises(ValueError):
            result.markdown(5)
        result.observe({"1": ("__syscall_cancel", "__futex_abstimed_wait_common"),
                        "2": ("paint", "draw", "draw"), "3": ("__GI_epoll_pwait",)})
        result.observe({"2": ("paint", "draw", "other")})
        self.assertEqual(result.inclusive, {"paint": 2, "draw": 2, "other": 1})
        report = result.markdown(5)
        self.assertIn("2 stops, 4 thread observations, 2 with wait symbols.", report)
        self.assertIn("| 2 | 2 | 0 | 2 | `paint` (2)", report)
        self.assertIn("paint ← draw ← draw", report)

    def test_interrupt_order_and_exit(self):
        def pause(records):
            child = SimpleNamespace(stdin=io.StringIO(), stdout=io.StringIO(records))
            return sampler.command(child, "-exec-interrupt --all")

        stop = '*stopped,reason="signal-received",signal-name="SIGINT",stopped-threads="all"\n'
        self.assertEqual(pause(stop + "^done\n"), "^done")
        self.assertEqual(pause("^done\n" + stop), "^done")
        self.assertIsNone(pause('*stopped,reason="exited-normally"\n'))
        for invalid in (stop.replace("SIGINT", "SIGSEGV"), stop.replace('"all"', '"1"'),
                        '*stopped,reason="exited",exit-code="01"', "^error", "^done\n"):
            with self.assertRaises(RuntimeError):
                pause(invalid)


if __name__ == "__main__":
    unittest.main()

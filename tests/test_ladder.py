"""The ladder's results as Lean writes them, a line a goal, when it ends, dies or is stopped (no Lean needed)."""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from bridge_gen.module import GRACE_SECONDS, ladder

GOALS = [{"goal": f"NS.goal.{n}", "old": f"NS.OLD.{n}", "of": n, "bridge": f"NS.bridge.{n}"} for n in "abcd"]


def line(g: dict, **more) -> str:
    return json.dumps({"goal": g["goal"], "of": g["of"], "bridge": g["bridge"], **more})


def proved(g: dict) -> str:
    return line(g, theorem=f"@[bridge] theorem {g['bridge']} : …", attempts=[{"rung": "rfl", "error": None}])


class FakeLean:
    """Lean on the ladder: writes ``text`` to `BRIDGE_OUT` and ends with ``code`` (None: it had to be stopped)."""

    def __init__(self, text: str | None, code: int | None):
        self.text, self.code = text, code

    def __call__(self, workspace, src, env, log, timeout):
        self.env, self.timeout = env, timeout
        if self.text is not None:
            Path(env["BRIDGE_OUT"]).write_text(self.text)
        return self.code, "the end of Lean's output"


def run(lean: FakeLean, **limits) -> list[dict]:
    with tempfile.TemporaryDirectory() as d:
        return ladder(Path(d), "NS", GOALS, Path(d) / "work", run=lean, **limits)


class LadderTests(unittest.TestCase):
    def test_a_ladder_that_ends(self):
        a, b, c, d = GOALS
        lean = FakeLean("\n".join([proved(a), line(b, absent=True), line(c, theorem=None, attempts=[]),
                                   line(d, theorem=None, attempts=[], untried=True)]) + "\n", 0)
        results = run(lean, minutes=90, goal_seconds=120)
        self.assertEqual([r["of"] for r in results], ["a", "c", "d"])        # b is not in the new version
        self.assertEqual([bool(r["theorem"]) for r in results], [True, False, False])
        self.assertEqual([bool(r.get("untried")) for r in results], [False, False, True])
        self.assertEqual((lean.env["BRIDGE_SECONDS"], lean.env["BRIDGE_GOAL_SECONDS"]), ("5400", "120"))
        self.assertEqual(lean.timeout, 5400 + GRACE_SECONDS)

    def test_without_limits(self):
        lean = FakeLean("\n".join(proved(g) for g in GOALS) + "\n", 0)
        self.assertEqual(len(run(lean)), 4)
        self.assertIsNone(lean.timeout)
        self.assertNotIn("BRIDGE_SECONDS", lean.env)
        self.assertNotIn("BRIDGE_GOAL_SECONDS", lean.env)

    def test_a_ladder_that_dies_keeps_what_it_proved(self):
        a, b, c, d = GOALS
        # Lean died on c, while writing nothing, or half a line
        for text in (proved(a) + "\n" + line(b, absent=True) + "\n", proved(a) + "\n" + line(b, absent=True) + '\n{"goal": "NS.go'):
            results = run(FakeLean(text, 139))
            self.assertEqual([r["of"] for r in results], ["a", "c", "d"])
            self.assertTrue(results[0]["theorem"])
            self.assertTrue(results[1]["crashed"])
            self.assertIn("exit 139", results[1]["attempts"][0]["error"])
            self.assertTrue(results[2]["untried"])
            self.assertTrue(all(r["theorem"] is None for r in results[1:]))

    def test_a_ladder_stopped_on_a_rung_that_does_not_end(self):
        results = run(FakeLean(proved(GOALS[0]) + "\n", None), minutes=1)
        self.assertEqual([r["of"] for r in results], ["a", "b", "c", "d"])
        self.assertTrue(results[1]["stopped"])
        self.assertEqual([bool(r.get("untried")) for r in results], [False, False, True, True])

    def test_a_ladder_that_did_not_run(self):
        with self.assertRaisesRegex(RuntimeError, "the ladder did not run:\nthe end of Lean's output"):
            run(FakeLean(None, 1))
        with self.assertRaisesRegex(RuntimeError, "1 results for 4 goals"):
            run(FakeLean(proved(GOALS[0]) + "\n", 0))


if __name__ == "__main__":
    unittest.main()

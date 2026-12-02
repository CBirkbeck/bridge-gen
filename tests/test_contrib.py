"""The check of a contribution to a bridges repository (no Lean needed).

Run with ``python3 -m unittest discover -s tests``."""
from __future__ import annotations

import subprocess
import tempfile
import unittest
from pathlib import Path

from bridge_gen.contrib import check_addition, check_change

MODULE = """import Mathlib
import TrustAnnotations

bridge_import "MathlibBridges/From0123abcd.json"

@[bridge] theorem MathlibBridges.From0123abcd.bridge.A.b : _root_.MathlibBridges.From0123abcd.goal.A.b := by
  delta _root_.MathlibBridges.From0123abcd.goal.A.b
  intros
  rfl
"""

BRIDGE = """
/-- By the lower bridges. -/
@[bridge] theorem MathlibBridges.From0123abcd.bridge.C.d : _root_.MathlibBridges.From0123abcd.goal.C.d := by
  intro x
  -- the instances agree field by field
  simp [_root_.MathlibBridges.From0123abcd.OLD.C.d, C.d]
"""


class AdditionTests(unittest.TestCase):
    def test_a_bridge(self):
        self.assertEqual(check_addition(BRIDGE), [])

    def test_forbidden(self):
        for bad in ("set_option maxHeartbeats 0 in\n", "axiom cheat : False\n"):
            self.assertTrue(check_addition("\n" + bad + BRIDGE.lstrip()))
        self.assertTrue(check_addition(BRIDGE.replace("simp [", "sorry -- simp [")))
        commented = BRIDGE.replace("field by field", "field by field, no sorry")
        self.assertEqual(check_addition(commented), [])        # in a comment: free text
        self.assertTrue(check_addition(BRIDGE.replace("simp [", "native_decide -- [")))
        self.assertTrue(check_addition("\ntheorem helper : True := trivial\n"))


class ChangeTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        (self.repo / "MathlibBridges").mkdir()
        self.path = self.repo / "MathlibBridges" / "From0123abcd.lean"
        self.path.write_text(MODULE)
        (self.repo / "lakefile.toml").write_text('name = "MathlibBridges"\n')
        self.git("init", "-q", "-b", "main")
        self.commit("base")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *a):
        subprocess.run(["git", "-C", str(self.repo), *a], check=True, capture_output=True)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-q", "-m", msg)

    def test_an_appended_bridge(self):
        self.path.write_text(MODULE + BRIDGE)
        self.commit("bridge")
        self.assertEqual(check_change(self.repo, "HEAD~1"), [])

    def test_what_is_refused(self):
        self.path.write_text(MODULE.replace("rfl", "simp") + BRIDGE)
        (self.repo / "lakefile.toml").write_text('name = "MathlibBridges"\n[[require]]\nname = "x"\n')
        self.commit("too much")
        errs = check_change(self.repo, "HEAD~1")
        self.assertTrue(any("lakefile.toml" in e for e in errs), errs)
        self.assertTrue(any("only additions at the end" in e for e in errs), errs)


if __name__ == "__main__":
    unittest.main()

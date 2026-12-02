"""Restricting a cone to the roots that can be rebuilt (no Lean needed)."""
from __future__ import annotations

import unittest

from bridge_gen.cone import Cone, restrict


class RestrictTests(unittest.TestCase):
    def test_a_changed_structure_blocks_what_rests_on_it(self):
        x = {"inst": {"kind": "defn", "refs": ["sup", "Nat"]},
             "sup": {"kind": "defn", "refs": ["sup_le"]},
             "sup_le": {"kind": "thm", "refs": []},
             "run": {"kind": "defn", "refs": ["Context"]},
             "Context": {"kind": "induct", "refs": []},
             "Nat": {"kind": "induct", "refs": []}}
        cone = Cone(names=["Context", "inst", "run", "sup", "sup_le"], theorems=["sup_le"], rounds=2, old=x)
        c, kept, blocked = restrict(cone, ["inst", "run"])
        self.assertEqual((kept, blocked), (["inst"], {"run": ["Context"]}))
        self.assertEqual((c.names, c.theorems), (["inst", "sup", "sup_le"], ["sup_le"]))


if __name__ == "__main__":
    unittest.main()

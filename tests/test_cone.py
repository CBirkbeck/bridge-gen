"""Computing a cone and restricting it to the roots that can be rebuilt (no Lean needed)."""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from bridge_gen.cone import Cone, compute, restrict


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


class FakeSide:
    """trust-extract's bridge-closure (old) or bridge-hashes (new) on a fixed table. In the old version,
    `Semiring.foo` rests on the rewritten class `Semiring` and on a theorem `t0` whose proof, once asked
    for, mentions `t1`, whose proof mentions `t2`, and so on: each round of proofs brings another one."""

    def __init__(self, version: str):
        self.version = version

    @staticmethod
    def entry(n: str, proofs: set[str]) -> dict:
        if n.startswith("t"):
            return {"kind": "thm", "refs": [f"t{int(n[1:]) + 1}"] if n in proofs else []}
        return {"Semiring.foo": {"kind": "defn", "refs": ["Semiring", "t0"]},
                "Semiring": {"kind": "induct", "refs": []},
                "WithTop.lattice": {"kind": "defn", "refs": ["WithTop.sup", "Nat"]},
                "WithTop.sup": {"kind": "defn", "refs": []},
                "Nat": {"kind": "induct", "refs": []}}[n]

    def call(self, sub: str, args: list[str]) -> None:
        arg = lambda k: args[args.index(k) + 1]
        names = json.loads(Path(arg("--names")).read_text())
        if sub == "bridge-hashes":
            out = {n: {"kind": "x", "hash": n if n == "Nat" else n + "'"} for n in names}  # all changed but Nat
        else:
            proofs = set(json.loads(Path(arg("--proofs")).read_text()))
            out, todo = {}, list(names)
            while todo:
                n = todo.pop()
                if n not in out:
                    out[n] = {**self.entry(n, proofs), "hash": n}
                    todo += out[n]["refs"]
        Path(arg("--out")).write_text(json.dumps(out))


class ComputeTests(unittest.TestCase):
    def test_a_root_blocked_in_round_one_does_not_keep_the_cone_growing(self):
        # Before: Semiring.foo's theorems brought a new proof every round, and the cone of both roots did not
        # settle (on Tau Ceti, 97 roots under the rewritten Distrib did not in 12 rounds). Now Semiring.foo
        # is left out after round 1, and the cone of WithTop.lattice settles at once.
        with tempfile.TemporaryDirectory() as d:
            c = compute(FakeSide("old"), FakeSide("new"), ["Semiring.foo", "WithTop.lattice"], Path(d), max_rounds=4)
        self.assertEqual(c.blocked, {"Semiring.foo": ["Semiring"]})
        self.assertEqual((c.names, c.theorems, c.rounds), (["WithTop.lattice", "WithTop.sup"], [], 1))
        r, kept, blocked = restrict(c, ["Semiring.foo", "WithTop.lattice"])
        self.assertEqual((kept, blocked), (["WithTop.lattice"], {"Semiring.foo": ["Semiring"]}))
        self.assertEqual(r.names, ["WithTop.lattice", "WithTop.sup"])

    def test_without_a_rebuildable_root_the_cone_is_empty(self):
        with tempfile.TemporaryDirectory() as d:
            c = compute(FakeSide("old"), FakeSide("new"), ["Semiring.foo"], Path(d), max_rounds=4)
        self.assertEqual((c.names, c.blocked), ([], {"Semiring.foo": ["Semiring"]}))


if __name__ == "__main__":
    unittest.main()

"""Computing a cone and restricting it to the roots that can be rebuilt (no Lean needed)."""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from bridge_gen.cone import Cone, compute, goals_of, restrict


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

    def test_a_structure_root_is_rebuilt_with_its_constructor(self):
        # `Distrib` is a root: it is rebuilt with `Distrib.mk`, and its goal says the two versions
        # correspond. `Distrib.foo` rests on it: an equation cannot state its old and new versions
        # equal, so it is blocked. `Fin2`, a changed inductive type that is no structure, is blocked too.
        x = {"Distrib": {"kind": "induct", "structure": True, "refs": ["Distrib.mk", "Mul"]},
             "Distrib.mk": {"kind": "ctor", "induct": "Distrib", "structure": True, "refs": ["Distrib"]},
             "Distrib.foo": {"kind": "defn", "refs": ["Distrib"]},
             "Fin2": {"kind": "induct", "structure": False, "refs": ["Fin2.zero"]},
             "Fin2.zero": {"kind": "ctor", "induct": "Fin2", "structure": False, "refs": ["Fin2"]},
             "Mul": {"kind": "induct", "structure": True, "refs": []}}
        cone = Cone(names=["Distrib", "Distrib.foo", "Distrib.mk", "Fin2", "Fin2.zero"], theorems=[], rounds=1, old=x)
        c, kept, blocked = restrict(cone, ["Distrib", "Distrib.foo", "Fin2"])
        self.assertEqual((kept, blocked), (["Distrib"], {"Distrib.foo": ["Distrib", "Distrib.mk"],
                                                         "Fin2": ["Fin2", "Fin2.zero"]}))
        self.assertEqual(c.names, ["Distrib", "Distrib.mk"])
        self.assertEqual(goals_of(c, kept), ["Distrib"])


class FakeSide:
    """trust-extract's bridge-closure (old) or bridge-hashes (new) on a fixed table. In the old version,
    `Semiring.foo` rests on the rewritten class `Semiring` and on a theorem `t0` whose proof, once asked
    for, mentions `t1`, whose proof mentions `t2`, and so on: each round of proofs brings another one.
    `Ring.bar` rests on a theorem `s0`: its statement mentions nothing rewritten, its proof mentions
    `Semiring` and `t0`. `Ring.baz` rests on `r0`, whose proof mentions `r1`, whose proof mentions `r2`,
    whose proof mentions nothing."""

    def __init__(self, version: str):
        self.version = version

    @staticmethod
    def entry(n: str, proofs: set[str]) -> dict:
        if n[0] == "t" and n[1:].isdigit():
            return {"kind": "thm", "refs": [f"t{int(n[1:]) + 1}"] if n in proofs else []}
        if n == "s0":
            return {"kind": "thm", "refs": ["Semiring", "t0"] if n in proofs else []}
        if n in ("r0", "r1", "r2"):
            return {"kind": "thm", "refs": [f"r{int(n[1:]) + 1}"] if n in proofs and n != "r2" else []}
        return {"Semiring.foo": {"kind": "defn", "refs": ["Semiring", "t0"]},
                "Ring.bar": {"kind": "defn", "refs": ["s0"]},
                "Ring.baz": {"kind": "defn", "refs": ["r0"]},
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

    def test_a_root_blocked_by_a_proof_does_not_keep_the_cone_growing(self):
        # Round 1 does not show that Ring.bar is blocked: s0's statement mentions nothing rewritten. Round 2
        # brings s0's proof, which mentions the rewritten class Semiring, and t0, whose proof brings t1,
        # and so on. Before: Ring.bar was kept, and the cone did not settle (on Tau Ceti's Mathlib bump of
        # 2026-12-12, 5,615 roots, 4,438 of them blocked in round 1 and 192 in later rounds, it was still
        # growing after 16 rounds). Now Ring.bar is left out after round 2.
        with tempfile.TemporaryDirectory() as d:
            c = compute(FakeSide("old"), FakeSide("new"), ["Ring.bar", "WithTop.lattice"], Path(d), max_rounds=6)
        self.assertEqual(c.blocked, {"Ring.bar": ["Semiring"]})
        self.assertEqual((c.names, c.theorems, c.rounds), (["WithTop.lattice", "WithTop.sup"], [], 2))
        r, kept, blocked = restrict(c, ["Ring.bar", "WithTop.lattice"])
        self.assertEqual((kept, blocked), (["WithTop.lattice"], {"Ring.bar": ["Semiring"]}))
        self.assertEqual(r.names, ["WithTop.lattice", "WithTop.sup"])

    def test_proofs_are_followed_until_they_bring_nothing(self):
        # r0's proof brings r1, whose proof brings r2, whose proof brings nothing: rounds 1 to 4.
        with tempfile.TemporaryDirectory() as d:
            c = compute(FakeSide("old"), FakeSide("new"), ["Ring.baz", "Ring.bar"], Path(d), max_rounds=6)
        self.assertEqual(c.blocked, {"Ring.bar": ["Semiring"]})
        self.assertEqual((c.names, c.theorems, c.rounds), (["Ring.baz", "r0", "r1", "r2"], ["r0", "r1", "r2"], 4))
        with tempfile.TemporaryDirectory() as d, self.assertRaises(RuntimeError):
            compute(FakeSide("old"), FakeSide("new"), ["Ring.baz"], Path(d), max_rounds=3)

    def test_without_a_rebuildable_root_the_cone_is_empty(self):
        with tempfile.TemporaryDirectory() as d:
            c = compute(FakeSide("old"), FakeSide("new"), ["Semiring.foo"], Path(d), max_rounds=4)
        self.assertEqual((c.names, c.blocked), ([], {"Semiring.foo": ["Semiring"]}))


if __name__ == "__main__":
    unittest.main()

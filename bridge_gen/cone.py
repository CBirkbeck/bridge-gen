"""The cone of an old version: what rebuilding some old declarations in the new environment needs.

From the roots, along what each constant's content refers to, through every constant whose meaning
hash differs between the versions (or that the new version lacks). A theorem in the cone brings its
proof, which can bring more constants, so the cone is computed in rounds, each running
`trust-extract bridge-closure` on the old version and `bridge-hashes` on the new one, until the
theorems whose proofs are needed no longer change. A tactic constant (`autoParam`, `._autoParam`,
`._auto_<n>`) is never in the cone: `autoParam T tac` reduces to `T` whatever `tac`, and the meaning
hash erases it, so the new version's constant of that name serves."""
from __future__ import annotations

import json
import re
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from .env import Workspace

TACTIC = re.compile(r"\._auto(Param|_\d+)$")


def is_tactic(name: str) -> bool:
    return name == "autoParam" or TACTIC.search(name) is not None


@dataclass
class Side:
    """One version: its workspace, the trust-extract built for its toolchain, and what to import."""
    workspace: Workspace
    extractor: Path
    imports: list[str]

    def call(self, sub: str, args: list[str]) -> None:
        argv = [str(self.extractor), sub, *(a for m in self.imports for a in ("--import", m)), *args]
        r = self.workspace.run(argv)
        if r.returncode != 0:
            raise RuntimeError(f"{sub} failed in {self.workspace.root}:\n{r.stdout}\n{r.stderr}")


@dataclass
class Cone:
    names: list[str]
    theorems: list[str]
    rounds: int
    old: dict = field(repr=False, default_factory=dict)


def compute(old: Side, new: Side, roots: list[str], work: Path, max_rounds: int = 12) -> Cone:
    work.mkdir(parents=True, exist_ok=True)
    (work / "roots.json").write_text(json.dumps(roots))
    proofs: list[str] = []
    for k in range(1, max_rounds + 1):
        (work / "proofs.json").write_text(json.dumps(proofs))
        old.call("bridge-closure", ["--names", str(work / "roots.json"), "--proofs", str(work / "proofs.json"),
                                    "--out", str(work / f"old-{k}.json")])
        x = json.loads((work / f"old-{k}.json").read_text())
        (work / f"names-{k}.json").write_text(json.dumps(sorted(x)))
        new.call("bridge-hashes", ["--names", str(work / f"names-{k}.json"), "--out", str(work / f"new-{k}.json")])
        y = json.loads((work / f"new-{k}.json").read_text())

        def changed(n: str) -> bool:
            if is_tactic(n) and n in y:
                return False
            return n not in y or y[n]["hash"] != x[n]["hash"]

        need, seen, todo = [], set(), list(roots)
        while todo:
            n = todo.pop()
            if n in seen or n not in x:
                continue
            seen.add(n)
            if not changed(n):
                continue
            need.append(n)
            todo.extend(x[n]["refs"])
        theorems = sorted(n for n in need if x[n]["kind"] == "thm")
        if theorems == proofs or set(theorems) <= set(proofs):
            return Cone(sorted(need), theorems, k, x)
        proofs = sorted(set(proofs) | set(theorems))
    raise RuntimeError(f"the cone did not settle in {max_rounds} rounds")


def export(old: Side, cone: Cone, goals: list[str], namespace: str, library: str, commit: str,
           out: Path, work: Path) -> None:
    (work / "cone-names.json").write_text(json.dumps(cone.names))
    (work / "goals.json").write_text(json.dumps(goals))
    old.call("bridge-export", ["--names", str(work / "cone-names.json"), "--goals", str(work / "goals.json"),
                               "--namespace", namespace, "--from-library", library, "--from-commit", commit,
                               "--out", str(out)])

"""bridge-gen's command line.

  bridge-gen cone   --old <workspace> --old-extractor <trust-extract> --new <workspace> --new-extractor <trust-extract>
                    --import <Module> --roots <names.json> --namespace <NS> --library <L> --commit <C>
                    --out <cone.json> [--goals <names.json>] [--work <dir>] [--max-rounds <n>] [--old-lake] [--new-lake]
  bridge-gen prove  --workspace <bridges workspace> --module <Module> --cone <path in workspace> --file <path>
                    --import <Module> [--minutes <n>] [--goal-seconds <n>] [--work <dir>]
  bridge-gen bump   --library <owner/name> [--repo <dir>] [--modules <dir>] [--import <Module>] [--package <name>]
                    [--root-package <name> …] [--old <commit> --new <commit>] [--max-rounds <n>]
                    [--minutes <n>] [--goal-seconds <n>] [--work <dir>] [--summary <file>]
  bridge-gen check  --base <rev> [--repo <dir>] [--modules <dir>]
  bridge-gen issues --dataset <dir> --repo <owner/name> [--modules <dir>]
  bridge-gen axioms --workspace <dir> --module <Module> [--work <dir>]

`cone` computes the cone of the roots between the two versions and writes the cone file; its goals are
`--goals`, the roots by default. `prove` writes the bridges module (the cone imported, its goals),
builds it, runs the proof ladder, and writes the module again with the bridges proved. `bump` moves
a bridges repository to the version of its dependency the library has moved to, with a new module
of bridges from the version it held (bridge_gen.bump). `check`
checks a contribution: only `@[bridge]` and `@[bridge_refuted]` theorems appended to existing
bridges modules. `axioms` checks, in the built workspace, that every bridge and refutation rests on
Lean's standard axioms only.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from . import cone as cone_mod
from . import module as module_mod
from .env import Workspace


def cmd_cone(a) -> int:
    old = cone_mod.Side(Workspace(Path(a.old), a.old_lake), Path(a.old_extractor), a.imports)
    new = cone_mod.Side(Workspace(Path(a.new), a.new_lake), Path(a.new_extractor), a.imports)
    roots = json.loads(Path(a.roots).read_text())
    goals = json.loads(Path(a.goals).read_text()) if a.goals else None
    work = Path(a.work or tempfile.mkdtemp(prefix="bridge-gen-"))
    c = cone_mod.compute(old, new, roots, work, a.max_rounds)
    c, kept, blocked = cone_mod.restrict(c, roots)
    for r, bad in blocked.items():
        print(f"cannot bridge {r}: its cone holds {', '.join(bad[:3])}{'…' if len(bad) > 3 else ''}, which cannot be rebuilt")
    print(f"cone of {len(kept)} roots: {len(c.names)} constants, {len(c.theorems)} theorems with their proofs, "
          f"{c.rounds} rounds")
    goals = [g for g in goals if g not in blocked] if goals is not None else cone_mod.goals_of(c, kept)
    cone_mod.export(old, c, goals, a.namespace, a.library, a.commit, Path(a.out).resolve(), work)
    print(f"wrote {a.out}")
    return 0


def build(workspace: Path, module: str) -> subprocess.CompletedProcess:
    return subprocess.run(["lake", "build", module], cwd=workspace, capture_output=True, text=True)


def cmd_prove(a) -> int:
    ws = Path(a.workspace)
    path = ws / a.file
    module_mod.write(path, a.imports, a.cone, [])
    r = build(ws, a.module)
    if r.returncode != 0:
        print(r.stdout[-3000:], r.stderr[-3000:], file=sys.stderr)
        return 1
    goals = module_mod.goal_order(ws / a.cone)
    results = module_mod.ladder(ws, a.module, goals, Path(a.work or tempfile.mkdtemp(prefix="bridge-ladder-")),
                                minutes=a.minutes, goal_seconds=a.goal_seconds)
    proved = [res["theorem"] for res in results if res["theorem"]]
    module_mod.write(path, a.imports, a.cone, proved)
    r = build(ws, a.module)
    untried = sum(1 for res in results if res.get("untried"))
    print(f"{len(proved)} of {len(goals)} goals proved" + (f"; {untried} not tried" if untried else ""))
    for res in results:
        state = ("proved " if res["theorem"] else "untried" if res.get("untried") else "crashed" if res.get("crashed")
                 else "stopped" if res.get("stopped") else "open   ")
        print(f"  {state}  {res['of']}"
              + (f"  ({next(x['rung'] for x in res['attempts'] if x['error'] is None)})" if res["theorem"] else ""))
    if r.returncode != 0:
        print("the module does not build with the bridges proved:", r.stdout[-3000:], file=sys.stderr)
        return 1
    return 0


def cmd_bump(a) -> int:
    from .bump import bump
    repo = Path(a.repo).resolve()
    work = Path(a.work or tempfile.mkdtemp(prefix="bridge-bump-")).resolve()
    result = bump(repo, a.library, a.modules, a.imports or ["Mathlib"], a.package,
                  set(a.root_package or ["mathlib", "lean4"]), work, a.old or "", a.new or "",
                  max_rounds=a.max_rounds)
    if result is None:
        print(f"{a.library} is still on the {a.package} pinned here: nothing to do")
        return 0
    print(f"{a.library} moved from {a.package} {result['old']['rev'][:12]} to {result['new']['rev'][:12]}: "
          f"{len(result['roots'])} declarations to bridge")
    for r, bad in result.get("blocked", {}).items():
        print(f"  cannot bridge {r}: its cone holds {', '.join(bad[:3])}, which cannot be rebuilt")
    code = 0
    if result["module"]:
        print(f"cone: {result['constants']} constants, {result['rounds']} rounds")
        file = result["cone"].removesuffix(".json") + ".lean"
        code = cmd_prove(argparse.Namespace(workspace=str(repo), module=result["module"], cone=result["cone"],
                                            file=file, imports=a.imports or ["Mathlib"], work=str(work / "ladder"),
                                            minutes=a.minutes, goal_seconds=a.goal_seconds))
        text = (repo / file).read_text()
        result["proved"] = text.count("@[bridge] theorem")
    if a.summary:
        Path(a.summary).write_text(json.dumps(result, indent=1) + "\n")
    return code


def cmd_issues(a) -> int:
    from evidence_core import Dataset
    from .issues import sync
    opened, closed = sync(a.repo, Dataset.load(a.dataset), a.modules)
    print(f"{opened} issues opened, {closed} closed")
    return 0


def cmd_check(a) -> int:
    from .contrib import check_change
    errs = check_change(Path(a.repo), a.base, a.modules)
    for e in errs:
        print(f"::error::{e}")
    print("ok" if not errs else f"{len(errs)} problems")
    return 1 if errs else 0


def cmd_axioms(a) -> int:
    from .contrib import axioms
    rows = axioms(Path(a.workspace), a.module, Path(a.work or tempfile.mkdtemp(prefix="bridge-axioms-")))
    bad = [r for r in rows if not r["ok"]]
    for r in bad:
        print(f"::error::{r['theorem']} rests on {', '.join(r['axioms'])}")
    print(f"{len(rows)} bridges and refutations, {len(bad)} with other axioms than Lean's standard ones")
    return 1 if bad else 0


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="bridge-gen")

    def limits(q) -> None:
        q.add_argument("--minutes", type=float, help="the proof ladder tries no new goal after this long: "
                       "the goals left are open, and what was proved is kept")
        q.add_argument("--goal-seconds", type=int, help="the proof ladder tries no new rung on a goal after this long on it")
    sub = p.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("cone")
    for k in ("old", "old-extractor", "new", "new-extractor", "roots", "namespace", "library", "commit", "out"):
        c.add_argument(f"--{k}", required=True)
    c.add_argument("--import", dest="imports", action="append", required=True)
    c.add_argument("--goals")
    c.add_argument("--work")
    c.add_argument("--max-rounds", type=int, default=cone_mod.MAX_ROUNDS,
                   help="give up when the cone has not settled after this many rounds")
    c.add_argument("--old-lake", action="store_true")
    c.add_argument("--new-lake", action="store_true")
    q = sub.add_parser("prove")
    for k in ("workspace", "module", "cone", "file"):
        q.add_argument(f"--{k}", required=True)
    q.add_argument("--import", dest="imports", action="append", required=True)
    q.add_argument("--work")
    limits(q)
    q = sub.add_parser("bump")
    limits(q)
    q.add_argument("--library", required=True, help="the repository of the library's dataset releases")
    q.add_argument("--repo", default=".")
    q.add_argument("--modules", default="MathlibBridges")
    q.add_argument("--import", dest="imports", action="append")
    q.add_argument("--package", default="mathlib", help="the dependency pinned in the lakefile")
    q.add_argument("--root-package", action="append", help="bridge the declarations of this package (repeatable)")
    q.add_argument("--old")
    q.add_argument("--new")
    q.add_argument("--max-rounds", type=int, default=cone_mod.MAX_ROUNDS,
                   help="give up when the cone has not settled after this many rounds")
    q.add_argument("--work")
    q.add_argument("--summary")
    q = sub.add_parser("issues")
    q.add_argument("--dataset", required=True)
    q.add_argument("--repo", required=True)
    q.add_argument("--modules", default="MathlibBridges")
    q = sub.add_parser("check")
    q.add_argument("--base", required=True)
    q.add_argument("--repo", default=".")
    q.add_argument("--modules", default="MathlibBridges")
    q = sub.add_parser("axioms")
    q.add_argument("--workspace", default=".")
    q.add_argument("--module", required=True)
    q.add_argument("--work")
    a = p.parse_args(argv)
    return {"cone": cmd_cone, "prove": cmd_prove, "bump": cmd_bump, "check": cmd_check,
            "axioms": cmd_axioms, "issues": cmd_issues}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())

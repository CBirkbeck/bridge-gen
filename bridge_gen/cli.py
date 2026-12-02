"""bridge-gen's command line.

  bridge-gen cone   --old <workspace> --old-extractor <trust-extract> --new <workspace> --new-extractor <trust-extract>
                    --import <Module> --roots <names.json> --namespace <NS> --library <L> --commit <C>
                    --out <cone.json> [--goals <names.json>] [--work <dir>] [--old-lake] [--new-lake]
  bridge-gen prove  --workspace <bridges workspace> --module <Module> --cone <path in workspace> --file <path>
                    --import <Module> [--work <dir>]

`cone` computes the cone of the roots between the two versions and writes the cone file; its goals are
`--goals`, the roots by default. `prove` writes the bridges module (the cone imported, its goals),
builds it, runs the proof ladder, and writes the module again with the bridges proved.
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
    goals = json.loads(Path(a.goals).read_text()) if a.goals else roots
    work = Path(a.work or tempfile.mkdtemp(prefix="bridge-gen-"))
    c = cone_mod.compute(old, new, roots, work)
    print(f"cone of {len(roots)} roots: {len(c.names)} constants, {len(c.theorems)} theorems with their proofs, "
          f"{c.rounds} rounds")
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
    results = module_mod.ladder(ws, a.module, goals, Path(a.work or tempfile.mkdtemp(prefix="bridge-ladder-")))
    proved = [res["theorem"] for res in results if res["theorem"]]
    module_mod.write(path, a.imports, a.cone, proved)
    r = build(ws, a.module)
    print(f"{len(proved)} of {len(goals)} goals proved")
    for res in results:
        print(f"  {'proved' if res['theorem'] else 'open  '}  {res['of']}"
              + (f"  ({next(x['rung'] for x in res['attempts'] if x['error'] is None)})" if res["theorem"] else ""))
    if r.returncode != 0:
        print("the module does not build with the bridges proved:", r.stdout[-3000:], file=sys.stderr)
        return 1
    return 0


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="bridge-gen")
    sub = p.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("cone")
    for k in ("old", "old-extractor", "new", "new-extractor", "roots", "namespace", "library", "commit", "out"):
        c.add_argument(f"--{k}", required=True)
    c.add_argument("--import", dest="imports", action="append", required=True)
    c.add_argument("--goals")
    c.add_argument("--work")
    c.add_argument("--old-lake", action="store_true")
    c.add_argument("--new-lake", action="store_true")
    q = sub.add_parser("prove")
    for k in ("workspace", "module", "cone", "file"):
        q.add_argument(f"--{k}", required=True)
    q.add_argument("--import", dest="imports", action="append", required=True)
    q.add_argument("--work")
    a = p.parse_args(argv)
    return {"cone": cmd_cone, "prove": cmd_prove}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())

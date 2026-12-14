"""Checking a contribution to a bridges repository.

A pull request may only add bridges: theorems marked `@[bridge]` or `@[bridge_refuted]`, appended to
existing bridges modules. Their statements are fixed (the attribute checks that a theorem states a
goal, or its negation), so only proofs are free; Lean checks them when the module builds, under the
default heartbeat limit, and `axioms` checks that each rests on Lean's standard axioms only.
"""
from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

#: Words a contributed proof may not contain: what changes options, the environment or the trust in
#: the kernel, or leaves a proof out.
FORBIDDEN = ("set_option", "axiom", "sorry", "admit", "native_decide", "implemented_by", "extern",
             "unsafe", "#eval", "#exit", "run_cmd", "run_tac", "run_elab", "elab", "macro", "syntax",
             "notation", "import", "attribute", "initialize", "builtin_initialize", "ofReduceBool",
             "ofNat_reduceBool", "debug", "open private", "export", "local instance", "instance",
             "opaque", "partial", "noncomputable", "decreasing_by", "termination_by", "namespace",
             "section", "end", "omit", "include", "variable", "universe")

_DECL = re.compile(r"^(/--.*?-/\s*)?@\[(bridge|bridge_refuted)\]\s+theorem\s+\S+", re.S)


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout


def blocks(text: str) -> list[str]:
    """Top-level declarations, each with the doc comment before it: a declaration starts on a line
    that is not indented, outside a comment."""
    out: list[str] = []
    in_doc = False          # inside a doc comment, which belongs to the declaration after it
    pending = ""            # a finished doc comment, waiting for its declaration
    for line in text.splitlines(keepends=True):
        starts = line.strip() and not line[0].isspace()
        if in_doc:
            pending += line
            in_doc = "-/" not in line
        elif starts and line.lstrip().startswith("/-"):
            pending += line
            in_doc = "-/" not in line
        elif starts:
            out.append(pending + line)
            pending = ""
        elif out:
            out[-1] += line
        elif line.strip():
            out.append(pending + line)
            pending = ""
    if pending.strip():
        out.append(pending)
    return [b for b in out if b.strip()]


def check_addition(added: str) -> list[str]:
    """What is wrong with text appended to a bridges module."""
    errs = []
    for b in blocks(added):
        if not _DECL.match(b.strip()):
            errs.append(f"only `@[bridge]` and `@[bridge_refuted]` theorems may be added: {b.strip()[:80]!r}")
            continue
        # comments are free text: check the code only
        code = re.sub(r"/-.*?-/", " ", b, flags=re.S)
        code = re.sub(r"--[^\n]*", " ", code)
        for w in FORBIDDEN:
            if re.search(rf"(?<![\w.]){re.escape(w)}(?![\w])", code):
                errs.append(f"`{w}` is not allowed in a contributed bridge: {b.strip().splitlines()[0][:80]}")
    return errs


def check_change(repo: Path, base: str, modules: str = "MathlibBridges") -> list[str]:
    """What is wrong with the change from ``base`` to the working tree's HEAD."""
    errs = []
    changed = [l.split("\t") for l in git(repo, "diff", "--name-status", f"{base}...HEAD").splitlines() if l]
    for status, *paths in changed:
        path = paths[-1]
        if status != "M" or not re.fullmatch(rf"{re.escape(modules)}/From[0-9a-f]+\.lean", path):
            errs.append(f"{path}: a contribution may only add bridges to an existing bridges module ({status})")
            continue
        before = git(repo, "show", f"{base}:{path}")
        after = (repo / path).read_text(encoding="utf-8")
        if not after.startswith(before.rstrip("\n")):
            errs.append(f"{path}: only additions at the end of the module are allowed")
            continue
        errs += [f"{path}: {e}" for e in check_addition(after[len(before.rstrip("\n")):])]
    if not changed:
        errs.append("nothing to check: the change adds no bridge")
    return errs


AXIOMS = """\
import {module}
import TrustAnnotations
open Lean in
run_meta do
  let standard := [`propext, `Classical.choice, `Quot.sound]
  let mut rows : Array Json := #[]
  for e in TrustAnnotations.entries (← getEnv) do
    if e.attr == `bridge || e.attr == `bridge_refuted then
      let ax ← collectAxioms e.decl
      rows := rows.push (Json.mkObj [("theorem", toString e.decl), ("attr", toString e.attr),
        ("axioms", toJson (ax.map toString)), ("ok", toJson (ax.all standard.contains))])
  IO.FS.writeFile {out} (Json.arr rows).compress
"""


def axioms(workspace: Path, module: str, work: Path) -> list[dict]:
    """Each bridge and refutation of ``module`` with its axioms, and whether they are standard."""
    work.mkdir(parents=True, exist_ok=True)
    out = (work / "axioms.json").resolve()
    src = work / "Axioms.lean"
    src.write_text(AXIOMS.format(module=module, out=json.dumps(str(out))), encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(src.resolve())], cwd=workspace, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"the axioms check failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.loads(out.read_text())

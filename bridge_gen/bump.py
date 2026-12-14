"""Moving a bridges repository to the dependency a library has moved to.

A bridges repository holds the bridges into one version of a dependency (Mathlib), pinned in its
lakefile. When the library it serves moves to a newer version, `bump`:

1. finds two datasets of the library: the newest on the pinned version, and its latest;
2. lists what needs a bridge: the dependency's declarations rewritten under the library's
   declarations stale underneath (evidence-core's `bridges.roots`);
3. sets up the old version as a workspace of its own, and moves the repository to the new one;
4. installs trust-extract for each toolchain, computes the cone and writes the cone file;
5. replaces the bridges modules by the new one, and runs the proof ladder on its goals.

The repository is then ready to commit: one module, `<Modules>/From<old7>.lean`, and its cone file.
"""
from __future__ import annotations

import json
import re
import shutil
import subprocess
import tarfile
import tempfile
from dataclasses import dataclass
from pathlib import Path

from . import cone as cone_mod
from . import module as module_mod
from .env import Workspace

EXTRACTOR = "LeanTrustBuilders/extractor"
ASSET = "trust-extract-linux-x86_64.tar.gz"


def run(argv: list[str], cwd: Path | None = None, check: bool = True) -> str:
    r = subprocess.run(argv, cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"{' '.join(argv)} failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return r.stdout


@dataclass
class Version:
    """A version of the dependency, as a library's dataset records it."""
    tag: str                 # the dataset's release
    commit: str              # the library's commit
    rev: str                 # the dependency's commit
    toolchain: str           # leanprover/lean4:v…
    path: Path               # the dataset, unpacked


def dataset(repo: str, tag: str, work: Path) -> Path:
    where = work / "datasets" / tag
    if not (where / "meta.json").exists():
        where.mkdir(parents=True, exist_ok=True)
        run(["gh", "release", "download", tag, "-R", repo, "-p", "dataset.tar.gz", "-D", str(where), "--clobber"])
        with tarfile.open(where / "dataset.tar.gz") as t:
            t.extractall(where, filter="data")
        (where / "dataset.tar.gz").unlink()
    return where


def version_of(repo: str, tag: str, package: str, work: Path) -> Version:
    path = dataset(repo, tag, work)
    meta = json.loads((path / "meta.json").read_text())
    rev = next((p.get("rev", "") for p in meta["packages"] if p["name"] == package), "")
    return Version(tag=tag, commit=meta["library"]["commit"], rev=rev, toolchain=meta["toolchain"], path=path)


def find_versions(repo: str, pinned: str, package: str, work: Path) -> tuple[Version, Version] | None:
    """The newest dataset of the library on the pinned version of ``package``, and its latest, when
    the latest is on another version; None when the library has not moved."""
    tags = run(["gh", "release", "list", "-R", repo, "--limit", "200", "--json", "tagName,createdAt",
                "--jq", 'sort_by(.createdAt) | reverse | .[].tagName | select(startswith("dataset-"))']).split()
    if not tags:
        raise LookupError(f"{repo} has no dataset releases")
    new = version_of(repo, tags[0], package, work)
    if new.rev == pinned:
        return None
    for tag in tags[1:]:
        old = version_of(repo, tag, package, work)
        if old.rev == pinned:
            return old, new
        shutil.rmtree(old.path)
    raise LookupError(f"no dataset of {repo} is on {package} {pinned[:12]}, the version pinned here")


def install_extractor(toolchain: str, work: Path) -> Path:
    """The newest trust-extract release for a toolchain, unpacked; the path of its binary."""
    v = toolchain.split(":v")[-1].strip()
    tags = run(["gh", "release", "list", "-R", EXTRACTOR, "--limit", "200", "--json", "tagName,createdAt",
                "--jq", "sort_by(.createdAt) | .[].tagName"]).split()
    ok = [t for t in tags if re.fullmatch(rf"(v[0-9.]+-lean-)?v{re.escape(v)}", t)]
    if not ok:
        raise LookupError(f"no trust-extract release for Lean {v}")
    where = work / "extractors" / ok[-1]
    binary = where / "trust-extract" / "trust-extract"      # the release unpacks to trust-extract/
    if not binary.is_file():
        where.mkdir(parents=True, exist_ok=True)
        run(["gh", "release", "download", ok[-1], "-R", EXTRACTOR, "-p", ASSET, "-D", str(where), "--clobber"])
        with tarfile.open(where / ASSET) as t:
            t.extractall(where, filter="data")
    if not binary.is_file():
        raise LookupError(f"{ok[-1]}: no trust-extract/trust-extract in {ASSET}")
    return binary


def manifest_rev(repo: Path, package: str) -> str:
    m = json.loads((repo / "lake-manifest.json").read_text())
    return next(p["rev"] for p in m["packages"] if p["name"] == package)


def set_lakefile_rev(lakefile: Path, package: str, rev: str) -> None:
    """Sets the ``rev`` of the ``[[require]]`` named ``package`` in a lakefile.toml."""
    text = lakefile.read_text()
    blocks = re.split(r"(?m)^(?=\[\[require\]\])", text)
    for i, b in enumerate(blocks):
        if re.search(rf'(?m)^name\s*=\s*"{re.escape(package)}"\s*$', b):
            blocks[i] = re.sub(r'(?m)^rev\s*=\s*".*"$', f'rev = "{rev}"', b)
            break
    else:
        raise LookupError(f"{lakefile}: no [[require]] named {package}")
    lakefile.write_text("".join(blocks))


def old_workspace(where: Path, package: str, url: str, rev: str, toolchain: str) -> Path:
    """A workspace requiring only ``package`` at ``rev``, built from its cache."""
    where.mkdir(parents=True, exist_ok=True)
    (where / "lean-toolchain").write_text(toolchain + "\n")
    (where / "lakefile.toml").write_text(f'name = "old"\n\n[[require]]\nname = "{package}"\ngit = "{url}"\nrev = "{rev}"\n')
    run(["lake", "update"], cwd=where)
    (where / "lean-toolchain").write_text(toolchain + "\n")
    run(["lake", "exe", "cache", "get"], cwd=where)
    return where


def move_repo(repo: Path, package: str, rev: str, toolchain: str) -> None:
    """Moves the bridges repository to ``package`` at ``rev`` on ``toolchain``, built from the cache."""
    set_lakefile_rev(repo / "lakefile.toml", package, rev)
    (repo / "lean-toolchain").write_text(toolchain + "\n")
    run(["lake", "update", package], cwd=repo)
    (repo / "lean-toolchain").write_text(toolchain + "\n")   # `lake update` may rewrite it
    run(["lake", "exe", "cache", "get"], cwd=repo)


def replace_modules(repo: Path, modules: str, module: str | None) -> None:
    """Removes every bridges module but ``module``, and imports it from the root module (which is
    empty when there is none: nothing to bridge)."""
    keep = module.split(".")[-1] if module else None
    for p in sorted((repo / modules).glob("From*")):
        if p.stem != keep:
            p.unlink()
    (repo / f"{modules}.lean").write_text(f"import {module}\n" if module else "")


def bump(repo: Path, library: str, modules: str, imports: list[str], package: str, packages: set[str],
         work: Path, old_commit: str = "", new_commit: str = "",
         max_rounds: int = cone_mod.MAX_ROUNDS) -> dict | None:
    """Moves the repository to the version of ``package`` the library ``library`` (its dataset
    releases) is on; None when it has not moved. Returns what was done."""
    from evidence_core import Dataset
    from evidence_core.bridges import roots as roots_of
    pinned = manifest_rev(repo, package)
    if old_commit and new_commit:
        old = version_of(library, f"dataset-{old_commit[:12]}", package, work)
        new = version_of(library, f"dataset-{new_commit[:12]}", package, work)
    else:
        found = find_versions(library, pinned, package, work)
        if found is None:
            return None
        old, new = found
    if pinned not in (old.rev, new.rev):
        raise LookupError(f"neither dataset is on {package} {pinned[:12]}, pinned here: the old one is on "
                          f"{old.rev[:12]}, the new one on {new.rev[:12]}")
    # with the new version pinned already, the module is built again from another old version
    roots = roots_of(Dataset.load(old.path), Dataset.load(new.path), packages)
    url = next(p["url"] for p in json.loads((repo / "lake-manifest.json").read_text())["packages"]
               if p["name"] == package)
    result = {"library": library, "old": old.__dict__ | {"path": None}, "new": new.__dict__ | {"path": None},
              "roots": roots}
    if not roots:
        move_repo(repo, package, new.rev, new.toolchain)
        replace_modules(repo, modules, None)
        return result | {"module": None}
    # the old version, then the repository moved to the new one
    old_ws = old_workspace(work / "old", package, url, old.rev, old.toolchain)
    move_repo(repo, package, new.rev, new.toolchain)
    old_x, new_x = install_extractor(old.toolchain, work), install_extractor(new.toolchain, work)
    rules = {x: re.search(r"meaning hash (\S+?),", run([str(x), "version"])) for x in (old_x, new_x)}
    if None in rules.values() or rules[old_x].group(1) != rules[new_x].group(1):
        raise LookupError(f"the two trust-extract releases hash by different rules: "
                          f"{[m.group(1) if m else None for m in rules.values()]}")
    short = old.rev[:7]
    module = f"{modules}.From{short}"
    cone_path = f"{modules}/From{short}.json"
    side_old = cone_mod.Side(Workspace(old_ws, True), old_x, imports)
    side_new = cone_mod.Side(Workspace(repo, True), new_x, imports)
    (repo / modules).mkdir(exist_ok=True)
    c = cone_mod.compute(side_old, side_new, roots, work / "cone", max_rounds)
    c, kept, blocked = cone_mod.restrict(c, roots)
    result["blocked"] = blocked
    if not kept:
        replace_modules(repo, modules, None)
        return result | {"module": None}
    cone_mod.export(side_old, c, cone_mod.goals_of(c, kept), module, package, old.rev, (repo / cone_path).resolve(),
                    work / "cone")
    replace_modules(repo, modules, module)
    run(["lake", "build", "TrustAnnotations"], cwd=repo)
    return result | {"module": module, "cone": cone_path, "constants": len(c.names), "rounds": c.rounds}

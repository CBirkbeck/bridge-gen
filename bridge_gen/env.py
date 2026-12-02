"""Running Lean tools in a built workspace, old or new.

A workspace is a directory with a `lean-toolchain` and its built packages under `.lake`. The tool runs
there, either under `lake env` or, when the workspace must stay untouched (someone's working copy),
with a `LEAN_PATH` made of its build directories."""
from __future__ import annotations

import os
import subprocess
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Workspace:
    root: Path
    #: Run under `lake env` (a workspace of our own) rather than with a hand-made LEAN_PATH.
    lake: bool = False

    def lean_path(self) -> str:
        dirs = [self.root / ".lake" / "build" / "lib" / "lean"]
        packages = self.root / ".lake" / "packages"
        if packages.is_dir():
            dirs += sorted(p / ".lake" / "build" / "lib" / "lean" for p in packages.iterdir())
        return ":".join(str(d) for d in dirs if d.is_dir())

    def run(self, argv: list[str], extra_path: list[Path] | None = None) -> subprocess.CompletedProcess:
        env = dict(os.environ)
        if self.lake:
            argv = ["lake", "env", *argv]
        else:
            env["LEAN_PATH"] = ":".join([*(str(p) for p in extra_path or []), self.lean_path()])
        return subprocess.run(argv, cwd=self.root, env=env, capture_output=True, text=True)

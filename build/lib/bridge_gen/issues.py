"""The open bridges as issues of the bridges repository: one per goal that the proof ladder left open
and nobody has proved or refuted since, labelled `open bridge`, closed when it is settled or gone.
The issue says what to prove and how to contribute it."""
from __future__ import annotations

import json
import subprocess

LABEL = "open bridge"


def gh(*args: str) -> str:
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def title(of: str) -> str:
    return f"Open bridge: {of}"


def body(goal, module_path: str) -> str:
    ns = goal.goal.rsplit(".goal.", 1)[0]
    src = goal.source or {}
    if goal.relation == "up-to":
        what = f"""The old version of the structure `{goal.of}` (from {src.get('library', '?')} \
`{str(src.get('commit', ''))[:12]}`) has not been proved to correspond to the new one: the automatic proof \
ladder (`bridge_structure`, then `grind` in each direction) did not close the goal

```lean
{goal.goal}
```

which is `∀ params data, (the Prop fields of {goal.old}) ↔ (those of {goal.of})`: the two have the same \
data fields, and their `Prop` fields are equivalent."""
    else:
        what = f"""The old version of `{goal.of}` (from {src.get('library', '?')} `{str(src.get('commit', ''))[:12]}`) \
has not been proved equal to the new one: the automatic proof ladder (rfl, unfolding with `grind` or `simp`, \
rewriting with the lower bridges, splitting the structure) did not close the goal

```lean
{goal.goal}
```

which is `∀ args, {goal.old} args = {goal.of} args` (for a theorem, the equality of the two statements)."""
    return f"""{what}

**To contribute a bridge**, append to `{module_path}`

```lean
@[bridge] theorem {ns}.bridge.{goal.of} : _root_.{goal.goal} := by
  delta _root_.{goal.goal}
  intros
  sorry -- your proof
```

and open a pull request. It is merged automatically when the module builds, the theorem rests on \
Lean's standard axioms only, and it adds nothing but `@[bridge]` or `@[bridge_refuted]` theorems (no \
`set_option`, no new definitions). If the two versions differ, prove `¬ _root_.{goal.goal}` with \
`@[bridge_refuted]` instead. Reviews of what rests on `{goal.of}` can then be carried to the new \
version, through bridges proved with this one.

<!-- bridge-goal: {goal.goal} -->"""


def sync(repo: str, ds, modules: str) -> tuple[int, int]:
    """Opens an issue for each open goal of the dataset ``ds`` that has none, and closes the
    `open bridge` issues whose goal is settled or gone. Returns (opened, closed)."""
    from evidence_core.bridges import goals as goals_of
    goals = goals_of(ds)
    open_now = {g.goal: g for g in goals.values() if g.open}
    try:
        gh("label", "create", LABEL, "-R", repo, "--color", "C5DEF5",
           "--description", "A bridge the automatic attempt did not prove")
    except subprocess.CalledProcessError:
        pass                                            # it exists
    issues = json.loads(gh("issue", "list", "-R", repo, "--label", LABEL, "--state", "open", "--limit", "500",
                           "--json", "number,body"))
    have = {}
    for i in issues:
        marker = (i.get("body") or "").rsplit("<!-- bridge-goal: ", 1)
        if len(marker) == 2:
            have[marker[1].split(" -->")[0].strip()] = i["number"]
    opened = closed = 0
    for name, g in sorted(open_now.items()):
        if name in have:
            continue
        module_path = f"{modules}/{name.split('.')[1]}.lean" if name.count(".") > 1 else f"{modules}.lean"
        gh("issue", "create", "-R", repo, "--title", title(g.of), "--label", LABEL, "--body", body(g, module_path))
        opened += 1
    for name, number in sorted(have.items()):
        if name in open_now:
            continue
        g = goals.get(name)
        why = (f"Proved by `{g.bridges[0]}`." if g and g.bridges else
               f"Refuted by `{g.refutations[0]}`." if g and g.refutations else
               "No longer a goal: the bridges moved to a newer version.")
        gh("issue", "close", str(number), "-R", repo, "--comment", why)
        closed += 1
    return opened, closed

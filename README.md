# bridge-gen

Bridges between the old and the new version of rewritten Lean definitions: computing the cone,
writing a bridges module, and proving its goals.

When a definition is rewritten, a review of anything above it reads as stale underneath. A bridge
proves that the old version equals the new one, or for a structure that the two have the same data
and equivalent `Prop` fields, so that the review can be carried. bridge-gen builds
the bridges; TrustAnnotations' `bridge_import` and `@[bridge]` hold them in Lean; the bridges
repositories ([mathlib-bridges](https://github.com/LeanTrustBuilders/mathlib-bridges)) keep them.

## Use

```
bridge-gen cone   --old <workspace> --old-extractor <trust-extract> --new <workspace> --new-extractor <trust-extract> \
                  --import Mathlib --roots roots.json --namespace MathlibBridges.From<commit> \
                  --library mathlib --commit <old commit> --out MathlibBridges/From<commit>.json [--goals goals.json]
bridge-gen prove  --workspace <bridges workspace> --module MathlibBridges.From<commit> \
                  --cone MathlibBridges/From<commit>.json --file MathlibBridges/From<commit>.lean --import Mathlib
```

**`cone`** runs `trust-extract bridge-closure` on the old version and `bridge-hashes` on the new one,
each workspace built and each trust-extract built for its toolchain, in rounds: from the roots, along
what each constant's content refers to, through every constant whose meaning hash differs between the
versions. A theorem in the cone brings its proof, which may bring more, until nothing changes. A
structure that is a root is rebuilt with its constructor. A root whose reach holds another changed
structure, inductive type or opaque constant is left out after the round that shows it, and reported:
nothing resting on it can be bridged, and the proofs it would bring can keep the cone from settling.
Round 1 (statements and values, no proofs) shows most such roots, and a proof brought by a later round
can reach such a constant too. The rounds stop with an error after `--max-rounds` (30). A
tactic constant (`autoParam`, `._autoParam`, `._auto_<n>`) is never in the cone: the new version's
constant of that name serves, since `autoParam T tac` reduces to `T` whatever `tac`. Then
`bridge-export` writes the cone file. Its goals are the roots and every definition of the cone under
them but the auxiliary ones (`--goals` chooses others): a library's dataset names only what it uses
directly, so what changed deeper is no root, and the roots' bridges are proved from its bridges.

**`prove`** writes the module (`bridge_import` of the cone file), builds it, and runs the proof
ladder on its goals, lower bridges first, each rung elaborated synchronously:

1. `rfl` at reducible and instance transparency, then `rfl`;
2. unfold both sides, then `grind` or `simp`;
3. with lower bridges: unfold both sides and their auxiliary definitions, rewrite with the lower
   bridges or back to the old versions, `rfl`;
4. split the structure (`congr 1` twice), unfold the auxiliary definitions, rewrite, `rfl`.

A structure's goal, `∀ params data, (old Prop fields) ↔ (new Prop fields)`, has its own: TrustAnnotations'
`bridge_structure`, then `grind` in each direction.

It writes the module again with a `@[bridge]` theorem for each goal proved, and builds it.

The ladder says on standard error where it is, a line a goal, and writes each result as it comes, so
a ladder that dies on a goal or is stopped keeps the bridges it proved: the goals after that one
stay open, and the module is written with what was proved. `--minutes <n>` (on `prove` and `bump`)
makes it try no new goal after that long, and `--goal-seconds <n>` no new rung on a goal after that
long on it. A rung that has started is not interrupted (`maxHeartbeats` bounds it); should one not
end, Lean is stopped ten minutes after `--minutes`.

**`bump`** moves a bridges repository to the version of its dependency that a library has moved to:
from the library's dataset releases, the newest dataset on the version pinned here and the latest;
the dependency's declarations rewritten under the library's declarations stale underneath, its
metaprograms aside (evidence-core's `bridge-roots`); the old version as a workspace of its own, the repository moved to
the new one, trust-extract installed for each toolchain; then `cone` and `prove`, with one module
from the old version replacing the previous ones. A root whose cone holds a changed structure other
than itself, inductive type or opaque constant cannot be rebuilt, and is reported instead. With `--old` and
`--new` given and the new version pinned already, the module is built again from that old version.
Both trust-extract releases must hash by the same rule.

```
bridge-gen bump   --library LeanMachineLearning/LML [--old <commit> --new <commit>] [--summary summary.json]
bridge-gen check  --base origin/main
bridge-gen axioms --module MathlibBridges
bridge-gen issues --dataset <dir> --repo LeanTrustBuilders/mathlib-bridges
```

**`check`** checks a contribution: it only appends `@[bridge]` or `@[bridge_refuted]` theorems to
existing bridges modules, without `set_option`, `sorry`, definitions or anything else that changes
the environment. **`axioms`** checks, in the built workspace, that every bridge and refutation rests
on Lean's standard axioms only. **`issues`** files each goal a bridges dataset leaves open as an issue
labelled `open bridge`, with the theorem to prove, and closes those settled or gone.

A workspace runs its tool with a `LEAN_PATH` of its build directories, which leaves a working copy
untouched, or under `lake env` (`--old-lake`, `--new-lake`).

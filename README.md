# bridge-gen

Bridges between the old and the new version of rewritten Lean definitions: computing the cone,
writing a bridges module, and proving its goals.

When a definition is rewritten, a review of anything above it reads as stale underneath. A bridge
proves that the old version equals the new one, so that the review can be carried. bridge-gen builds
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
tactic constant (`autoParam`, `._autoParam`, `._auto_<n>`) is never in the cone: the new version's
constant of that name serves, since `autoParam T tac` reduces to `T` whatever `tac`. Then
`bridge-export` writes the cone file, the goals being the roots unless `--goals` says otherwise.

**`prove`** writes the module (`bridge_import` of the cone file), builds it, and runs the proof
ladder on its goals, lower bridges first, each rung elaborated synchronously:

1. `rfl` at reducible and instance transparency, then `rfl`;
2. unfold both sides, then `grind` or `simp`;
3. with lower bridges: unfold both sides and their auxiliary definitions, rewrite with the lower
   bridges or back to the old versions, `rfl`;
4. split the structure (`congr 1` twice), unfold the auxiliary definitions, rewrite, `rfl`.

It writes the module again with a `@[bridge]` theorem for each goal proved, and builds it.

A workspace runs its tool with a `LEAN_PATH` of its build directories, which leaves a working copy
untouched, or under `lake env` (`--old-lake`, `--new-lake`).

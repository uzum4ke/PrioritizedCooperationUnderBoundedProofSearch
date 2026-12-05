# PriorityGames

A Lean 4 formalization of *Closed and contextual certificates in source-visible priority games*
(C. Sheridan). The manuscript is
[Prioritized_Cooperation_Under_Bounded_Proof_Search.pdf](Prioritized_Cooperation_Under_Bounded_Proof_Search.pdf).
The plan, and the status of each milestone, are in [MILESTONES.md](MILESTONES.md).

## Layout

| Path | Content |
|---|---|
| `PriorityGames/Meta/` | Tooling: the `@[headline]` attribute and the `#audit_axioms` and `#audit_headlines` commands |
| `PriorityGames/{Statements,Abstract,Categorical,Lob,Arith,Install,Literal}/` | One Lake library per package of MILESTONES.md, section 3 |
| `PriorityGames.lean` | Imports every package |
| `PriorityGames/Audit.lean` | Prints and checks the axioms of every `@[headline]` declaration |
| `PriorityGamesTest/` | Tests, run by `lake test` |
| `blueprint/src/` | Blueprint: the 35 numbered items of the manuscript and their dependencies |
| `scripts/` | Source checks run by CI |

Each library `L` has a root `PriorityGames/L.lean` that imports every file under
`PriorityGames/L/`. After adding a file, regenerate the root with
`lake exe mk_all --lib PriorityGames/L`.

## Building

The toolchain, Mathlib and Foundation are pinned together (Lean and Mathlib `v4.36.0`;
Foundation at the commit in `lakefile.toml`). Foundation pins its own Mathlib, so update all
three at once, never Mathlib alone. The manual `update.yml` workflow bumps only Mathlib.

```sh
lake exe cache get        # Mathlib binaries; Foundation builds from source
lake build --wfail        # every warning, including `sorry`, is an error
lake test
lake env lean PriorityGames/Audit.lean   # axioms of the headline theorems
python3 scripts/check_hygiene.py         # no sorry or axiom, import discipline, library roots
python3 scripts/check_blueprint.py       # the blueprint lists all 35 numbered items
```

The blueprint needs `pip install leanblueprint`, XeLaTeX and graphviz:
`leanblueprint pdf` and `leanblueprint web` (from the repository root).

## Proof hygiene

* Tag each formalized headline result `@[headline]`. Building `PriorityGames.Audit` fails if a
  headline declaration depends on an axiom other than `propext`, `Classical.choice` and
  `Quot.sound`; CI prints the axioms of every headline declaration in the job summary.
* CI (`.github/workflows/lean_action_ci.yml`) runs the source checks, `lake build --wfail`,
  `lake test`, lean-action's `axiom-audit` over every declaration in `PriorityGames`, and builds
  the blueprint (PDF and web, uploaded as an artifact).
* `.github/workflows/docs.yml` publishes the API documentation and the blueprint to GitHub
  Pages on pushes to `main`.

## GitHub configuration

Once the repository is on GitHub:

* In **Settings > Actions > General**, check **Allow GitHub Actions to create and approve pull
  requests** (used by `update.yml`).
* In **Settings > Pages**, set **Source** to "GitHub Actions" (used by `docs.yml`).
* In `blueprint/src/web.tex`, set `\home`, `\github` and `\dochome`.

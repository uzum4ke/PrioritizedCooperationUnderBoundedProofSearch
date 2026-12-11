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
| `PriorityGamesTest/` | Tests, run by `lake test`: the axiom-audit commands, and `Reference.lean`, `Checker.lean` and `Play.lean`, which check the definitions against the Python reference (generated, do not edit) |
| `blueprint/src/` | Blueprint: the 35 numbered items of the manuscript and their dependencies |
| `manuscript/` | The manuscript's source archive: `manuscript.tex`, the Python reference implementation and its data ([README](manuscript/README.md)) |
| `scripts/` | Source checks run by CI, `extract_listings.py` for the archive, `gen_reference_tests.py`, which writes the generated test files of `PriorityGamesTest/`, and `frozen.sha256`, the hashes of the frozen statement files |

Each library `L` has a root `PriorityGames/L.lean` that imports every file under
`PriorityGames/L/`. After adding a file, regenerate the root with
`lake exe mk_all --lib PriorityGames/L`.

`Statements` holds the executable definitions of the manuscript with their syntactic lemmas:
byte strings, menus and shortlex words (M2), the guest language and naming fold (M3, under
`Guest/` and `Surface/`), the surface syntax and certificate checker (M4, `Surface/`), and the
interpreter with its installations (M5, `Interpreter/`). `Claims/` states the results of
Phases 2 and 3 (M6): `Phase2.lean` is frozen at gate G1 and `Phase3.lean` at M13, together
with the certificate-calculus interface `CertLaws` (`Calculus.lean`). `Compared.lean` (Lemma 34
and the laws of the compared calculus) and `Main.lean` (Theorem 2 at gate G2) were frozen in
M16, and `Phase5.lean` (the graph provider, translation (15) and the concrete installation over
PA) in M17a. The other files there hold the definitions the statements need. CI checks the frozen files against
`scripts/frozen.sha256`. `lake test` checks the definitions against the Python reference. To
add a case, edit `scripts/gen_reference_tests.py` and rerun it.

`Abstract` proves the Phase 2 results that need only soundness in the standard model and
counting. So far it covers:

- M7, return labels: `Returns.lean` and `Support.lean`, with the parser facts in `Parse.lean`
  and the run tools in `Run.lean`.
- M8, ladder adequacy: `Ladder.lean`.
- M9, names and evidence wires: `Names.lean` and `Evidence.lean`.
- M10, soundness of both checkers in ℕ: `Semantics.lean`, `Base.lean`, `Reader.lean` and
  `Checker.lean`. Theorem 2(1) and the traces of Proposition 15 are in `Protection.lean`.
- M11, finite support and the combs: `FiniteSupport.lean`, `Trees.lean` and `Combs.lean`.
- M12, Proposition 31: `Designer.lean`. It needs soundness, which `Categorical` may not import.

`Categorical` holds the rest of M12 (`Games.lean`): forward wires, exposure, the encounter and
the designer game's best response. The computable half of Proposition 15 is milestone M10b.

`Lob` proves the Phase 3 results over the interface `CertLaws`, with provability a parameter; it
may import `Abstract`. So far it covers:

- M13, the length calculus and the interface's external parts: `Length.lean` (length recursion,
  numeral bounds, thresholds), `Certs.lean` and `Quotation.lean` (Proposition 33),
  `Dovetail.lean` (the dovetailing printer), with substitution lemmas in `Syntax.lean`.
- M14, half-budget lifting and logarithmic certificates: `HalfBudget.lean` (Lemma 17),
  `Scan.lean` and `Coordinate.lean` (scans and coordination), and `Logarithmic.lean`
  (Theorem 18, Corollaries 19 and 20, Theorem 2(2)).
- M15, the contextual installation: `Contextual.lean` (Lemma 26, Theorem 27, Theorem 2(4)) and
  `Sections.lean` (Section 9.3, Proposition 29).
- M16, the compared calculus and gate G2: `Closure.lean` (Lemma 34), `Division.lean` (the
  literal division proof), `Polynomial.lean` (the polynomial tail estimate and the compared
  cutoffs), `Padded.lean` (the padded checker of Appendix C), `Literal.lean` (the remarks of
  Appendix F.4) and `Theorem2.lean` (Theorem 2 assembled from named hypotheses, Lemmas 16 and 25
  among them).

`Arith` is the arithmetization toolkit of Phase 4. It may import `Abstract` and `Lob`.
- M17a, the trial under `Trial/`, which settled decision 2: `HandWritten.lean` defines the word
  layer of `β` and `good` by hand-written Σ₁ formulas, and `Compiler.lean` compiles programs of a
  small first-order language to Σ₁ graphs with one generic definability theorem.
- M17b, the definitional extension of Appendix B, proved through completeness of PA: `Syntax.lean`
  and `Semantics.lean` (surface formulas in an arbitrary model), `Graph.lean` (value graphs and
  the graph translation), `Extension.lean` (`ValueGraphUnique` and the translation identity (15)),
  `OfFoundation.lean` (registry entries from Foundation's Σ₁ definitions) and `Ground.lean` (the
  graphs of `cat`, `dec`, `len` and `quot`, built on the word layer of `Trial/HandWritten.lean`).
- M18, numeral instantiation and the diagonal lemma: `WireExact.lean` (a word that reads as a
  formula is its encoding), `Machine.lean` and `MachineComplete.lean` (a one-pass reading machine
  that computes `inst`), `Inst.lean` (the machine as compiler programs, correct in ℕ),
  `InstModel.lean` (Horner's rule and the instance equation in every model of IΣ₁, and the graphs
  of `d` and `inst`) and `Diag.lean` (the parameterized diagonal lemma for PA over every graph
  provider, and the field `diag` of `CertLaws`).
- M19, the bridge to Foundation's provability: `Logic.lean` and `Vars.lean` (the logic fields of
  `CertLaws` over PA), `Hilbert.lean` (the payload calculus and its soundness in PA),
  `Encode.lean` (every derivation is an accepted payload), `Kalmar.lean` and `Equality.lean`
  (propositional completeness, quantifier and equality rules, a replacement theorem),
  `Translate.lean` (Foundation's formulas as surface formulas), `Simulate.lean` (Foundation's
  sequent calculus simulated in the payload calculus) and `Complete.lean` (completeness:
  payloads and PA agree on the ordinary sentences, and the field `base` of `CertLaws`).
- M20a, the syntax layer of the checker as compiler programs, each correct in ℕ on word codes:
  `Scan.lean` and `ScanComplete.lean` (one scanner for the whole substitution family, sound and
  accepting exactly the encodings), `ScanProg.lean` (the scanner as programs), `Subst.lean`
  (`shift`, `subst`, `instantiate`, `general`, `many`, `plug`, `scope`, `frees`, `ordinary`),
  `Wire.lean` (the wire fields, `decodeWord` and `numer`), `ReadProg.lean` (the readers with
  payload declarations and template arguments), `LowerProg.lean` (`lower`) and `TrProg.lean`
  (the graph translation `tr gs`).
- M20c, the checker installed: `PayloadProg.lean` (the payload calculus as a program),
  `CertProg.lean` (the certificate checker `cert`, `decode` and `checkC` as programs, for both
  values of the padding flag) and `Verifier.lean` (the verifiers `V` and `V†` by
  diagonalization, the verifier fixed point (16) in ℕ and in PA, and erasure, Proposition 32:
  the end of an accepted closed certificate is a theorem of PA).

`Install` links the arithmetized checker and return formulas to the abstract results.
`Theorems.lean` proves the frozen `Theorem2PA` statement and the companion results for the
concrete PA installation. `LadderBounds.lean` handles paired ladders, `Comparison.lean`
verifies the fixed-endpoint translation, and `Benchmarks.lean` and `BudgetOne.lean` prove
the Section 7 table, the designer incentives, and the two Appendix D outcomes.

M24, the limits of internalization of Appendix C, is also in `Install`.
`ProtectionStatement.lean` holds the frozen statements: the protection sentence `Prot_D` and
two consistency sentences for the installed calculus `S_*`. `ProtectionTrue.lean` proves that
`Prot_D` holds in ℕ. `FixedProtection.lean` proves that PA proves it at each fixed budget, for
every partner. `ProtectionConsistency.lean` proves that, on a menu with at least two actions,
PA proves `Prot_D → Con(S_*)`, and that PA proves neither `Con(S_*)` nor `Prot_D`.
`PayloadConsistency.lean` proves in PA that `Con(S_*)` implies consistency of the payload
calculus. Here `Con(S_*)` says that no closed certificate of `S_*` has the end `⊥`. Its
unprovability is Lemma 17 at `⊥` (`Lob/Consistency.lean`). The proofs inside PA work in an
arbitrary model, on `Arith/ValueSlots.lean` (truth of a printed code with valued slots),
`Arith/DecodeSound.lean` (a decoded end is true in the model), `Arith/LoopModel.lean` (the
source `RM:0` never returns) and `Arith/BaseNodeModel.lean` (base nodes with a payload of the
model).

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
python3 scripts/check_blueprint.py --lean-decls blueprint/lean_decls   # all 35 numbered items
lake exe checkdecls blueprint/lean_decls # every \lean{...} name in the blueprint exists
python3 scripts/gen_reference_tests.py --check   # reference tests match the archive
shasum -a 256 -c scripts/frozen.sha256   # frozen statements unchanged (sha256sum -c on Linux)
```

The blueprint needs `pip install leanblueprint`, XeLaTeX and graphviz:
`leanblueprint pdf` and `leanblueprint web` (from the repository root).

## Proof hygiene

* Tag each formalized headline result `@[headline]`. Building `PriorityGames.Audit` fails if a
  headline declaration depends on an axiom other than `propext`, `Classical.choice` and
  `Quot.sound`; CI prints the axioms of every headline declaration in the job summary.
* CI (`.github/workflows/lean_action_ci.yml`) runs the source checks, `lake build --wfail`,
  `lake test`, lean-action's `axiom-audit` over every declaration in `PriorityGames`,
  `lake exe checkdecls` on every `\lean{...}` name in the blueprint, and builds the blueprint
  (PDF and web, uploaded as an artifact).

## GitHub configuration

* `update.yml` (manual) needs **Settings > Actions > General > Allow GitHub Actions to create and
  approve pull requests**.
* There is no published documentation site yet. The blueprint PDF and web version are attached
  to every CI run as the `blueprint` artifact.

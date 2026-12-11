# Lean formalization milestones

**Manuscript:** *Closed and contextual certificates in source-visible priority games* (C. Sheridan), [PDF in this repo](Prioritized_Cooperation_Under_Bounded_Proof_Search.pdf)
**Plan drafted:** 5 December 2026. **Last updated:** 11 December 2026 (M0 to M24 done, except M10b, the computability half of Proposition 15, split off from M10; M24b, the link to Foundation's consistency sentence, is optional; gates G1, G2 and G3 reached; Phase 3 statements frozen at M13, Phase 5 statements at M17a).

References use the manuscript's compiled numbering: Definition 1 to Proposition 35, equations (1) to (20), Sections 1 to 11, Appendices A to H.

## How to update this file

- The **status table** in section 1 is the only place a milestone's status is recorded. When a milestone changes state, edit its row: status, date, and a link to the commit or pull request.
- Add one dated line to the **progress log** (section 11) for each change of status, gate reached, or decision taken.
- When an open decision (section 9) is settled, set its status there and log it.
- If formalization changes a statement or finds an error in the manuscript, record it in **manuscript notes** (section 10).
- Status values: `Not started`, `In Progress`, `Blocked`, `Done`, `Optional`.
- **Frozen statements** are the files listed with their SHA-256 in `scripts/frozen.sha256`, and CI fails if one of them changes. To change a frozen statement, record the change in section 10, get it reviewed, regenerate the hashes (`shasum -a 256 <files> > scripts/frozen.sha256`) and log the re-freeze. When a later gate freezes more files (M13, M17a), add them to that list.

---

## 1. Status

### Gates

| Gate | Reached after | Status | Date |
|---|---|---|---|
| G1 | M6 | Done | 2026-12-05 |
| G2 | M16 | Done | 2026-12-07 |
| G3 | M23 | Done | 2026-12-11 |
| G4 (optional) | M28 | Optional | |

### Milestones

| ID | Milestone | Size | Status | Date | Link / notes |
|---|---|---|---|---|---|
| M0 | Library audit, toolchain decision, inputs | S | Done | 2026-12-05 | Audit verdicts, outside checks and re-sizing in [section 5, M0](#m0-library-audit-toolchain-decision-inputs-s). Archive in [`manuscript/`](manuscript/README.md). The pinned set builds (this repo's CI; Foundation's own CI at the pinned commit). Decisions 4 and 6, proposed here, adopted 2026-12-05. |
| M1 | Repository scaffold and proof hygiene | S | Done | 2026-12-05 | First green CI on GitHub: [run 47555507166](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47555507166) on commit [`02f5dd8`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/02f5dd8). Blueprint lists all 35 numbered items. |
| M2 | Menus, sources and words | S | Done | 2026-12-05 | [`Bytes`](PriorityGames/Statements/Bytes.lean), [`Words`](PriorityGames/Statements/Words.lean), [`Menu`](PriorityGames/Statements/Menu.lean); results in [section 5, M2](#m2-menus-sources-and-words-s). `\|W_k\| = N_b(k)` is proved for the nonempty words searched at `k > 0`; with the empty word, `\|W_k\| = 1 + N_b(k)`. Green CI: [run 47566338130](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47566338130) on commit [`58201e5`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/58201e5). |
| M3 | Guest language: printers, parsers, recognizers | M | Done | 2026-12-05 | [`Guest/`](PriorityGames/Statements/Guest/) and [`Surface/`](PriorityGames/Statements/Surface/); results in [section 5, M3](#m3-guest-language-printers-parsers-recognizers-m). Checked against the Python reference by [`PriorityGamesTest/Reference.lean`](PriorityGamesTest/Reference.lean). Green CI: [run 47566338130](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47566338130) on commit [`58201e5`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/58201e5). |
| M4 | Surface syntax and certificate checker | M | Done | 2026-12-05 | [`Surface/`](PriorityGames/Statements/Surface/): formulas, reader, payload calculus, [`Checker`](PriorityGames/Statements/Surface/Checker.lean), [`Elaborator`](PriorityGames/Statements/Surface/Elaborator.lean); results in [section 5, M4](#m4-surface-syntax-and-certificate-checker-m). Checked by [`PriorityGamesTest/Checker.lean`](PriorityGamesTest/Checker.lean). Green CI: [run 47576431117](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47576431117) on commit [`d8827c8`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/d8827c8). |
| M5 | Interpreter and installation interface | M | Done | 2026-12-05 | [`Interpreter/`](PriorityGames/Statements/Interpreter/); `trace_unique` and `firstReturn_frame_injective` (the map `m` is monic); results in [section 5, M5](#m5-interpreter-and-installation-interface-m). Green CI: [run 47576431117](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47576431117) on commit [`d8827c8`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/d8827c8). |
| M6 | Statement file (Phases 1–2) and conformance tests | M | Done | 2026-12-05 | Gate G1 reached. Phase 2 statements in [`Claims/Phase2.lean`](PriorityGames/Statements/Claims/Phase2.lean), reviewed by the project owner and frozen ([`scripts/frozen.sha256`](scripts/frozen.sha256), checked by CI; green CI: [run 47578672387](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47578672387) on commit [`2ff86f1`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/2ff86f1)), then completed and re-frozen after an audit (section 5, M6 results; green CI: [run 47581490797](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47581490797) on commit [`14343f7`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/14343f7)). Conformance tests pass ([`Play.lean`](PriorityGamesTest/Play.lean) added; green CI: [run 47576431117](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47576431117)). The Phase 3 drafts in [`Claims/Phase3.lean`](PriorityGames/Statements/Claims/Phase3.lean) are frozen at M13 (decision 9). See [section 5, M6](#m6-statement-file-phases-12-and-conformance-tests-m--g1). |
| M7 | Return-label analysis | M | Done | 2026-12-06 | Propositions 7, 11, 12 and 13 proved: `sourceInspection`, `retSoundness` and `conservativeSupport` in [`Abstract/Returns.lean`](PriorityGames/Abstract/Returns.lean), `leafSupport` in [`Abstract/Support.lean`](PriorityGames/Abstract/Support.lean). `Ret` soundness (3) holds for every source. See [section 5, M7](#m7-return-label-analysis-m). Green CI: [run 47650448489](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47650448489) on commit [`2404e77`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/2404e77). |
| M8 | Stage composition and adequacy | M | Done | 2026-12-06 | Propositions 14 and 35 proved: `actionAdequacy` and `traceAdequacy` in [`Abstract/Ladder.lean`](PriorityGames/Abstract/Ladder.lean). Re-sized after M6 (was S): the proofs follow the interpreter through every stage and search of the ladder. See [section 5, M8](#m8-stage-composition-and-adequacy-m). Green CI: [run 47650448489](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47650448489) on commit [`2404e77`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/2404e77). |
| M9 | Names and evidence wires | S | Done | 2026-12-06 | `literalRetraction` (Proposition 8, external parts) in [`Abstract/Names.lean`](PriorityGames/Abstract/Names.lean); `evidenceConventions`, `changeOfSource`, `proofTransformations` and `closedEvidence` (Definition 9, Lemma 10, Section 3) in [`Abstract/Evidence.lean`](PriorityGames/Abstract/Evidence.lean). See [section 5, M9](#m9-names-and-evidence-wires-s). Green CI: [run 47650448489](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47650448489) on commit [`2404e77`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/2404e77). |
| M10 | Soundness and protection | L | Done | 2026-12-06 | `checkerSoundness` (both checkers sound in ℕ) in [`Abstract/Checker.lean`](PriorityGames/Abstract/Checker.lean); `theorem2_1` (Theorem 2(1)) and the traces of Proposition 15 (`traces_of_joint`) in [`Abstract/Protection.lean`](PriorityGames/Abstract/Protection.lean). The `Nat.Partrec` half of Proposition 15 moved to M10b (owner decision, 2026-12-06). See [section 5, M10](#m10-soundness-and-protection-l). Green CI: [run 47683940341](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47683940341) on commit [`89c9cee`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/89c9cee). |
| M10b | Protection as a partial recursive operator | M | Not started | | Split from M10 on 2026-12-06 (owner decision): Proposition 15's `Nat.Partrec` claim on codes, the frozen statement `Protection`. Off the critical path. See [section 5, M10b](#m10b-protection-as-a-partial-recursive-operator-m). |
| M11 | Finite support and order of quantifiers | M | Done | 2026-12-06 | `finiteSupport` (Theorem 21) in [`Abstract/FiniteSupport.lean`](PriorityGames/Abstract/FiniteSupport.lean); `sharpOrder`, `leastCutoff`, `combLowerBound`, `combCounting` and `theorem2_3` (Theorem 22, Corollary 23, Proposition 24, Section 8, Theorem 2(3)) in [`Abstract/Combs.lean`](PriorityGames/Abstract/Combs.lean); runs of printed trees in [`Abstract/Trees.lean`](PriorityGames/Abstract/Trees.lean). See [section 5, M11](#m11-finite-support-and-order-of-quantifiers-m). Green CI: [run 47683940341](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47683940341) on commit [`89c9cee`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/89c9cee). |
| M12 | Designer game and categorical packaging | M | Done | 2026-12-06 | `forwardWires`, `exposure`, `encounter` and `designerBestResponse` (Definition 3, Propositions 5 and 6, Definition 30) in [`Categorical/Games.lean`](PriorityGames/Categorical/Games.lean); `designerIncentives` (Proposition 31) in [`Abstract/Designer.lean`](PriorityGames/Abstract/Designer.lean). Proposition 6 corrected (section 10). See [section 5, M12](#m12-designer-game-and-categorical-packaging-m). Green CI: [run 47683940341](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47683940341) on commit [`89c9cee`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/89c9cee). |
| M13 | Certificate-calculus interface and length calculus | M | Done | 2026-12-06 | The interface `CertLaws` and the length calculus in [`Claims/Calculus.lean`](PriorityGames/Statements/Claims/Calculus.lean); Phase 3 statements reviewed by the project owner and frozen with it (Lemma 34 deferred to M16, decision 9). `lengthRecursion`, `numeralBounds` and `thresholds` in [`Lob/Length.lean`](PriorityGames/Lob/Length.lean), `boundedQuotation` (Proposition 33, external parts) in [`Lob/Quotation.lean`](PriorityGames/Lob/Quotation.lean), `dovetailPrinter` (Appendix F.4) in [`Lob/Dovetail.lean`](PriorityGames/Lob/Dovetail.lean). See [section 5, M13](#m13-certificate-calculus-interface-and-length-calculus-m). Green CI: [run 47699641135](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47699641135) on commit [`aad4328`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/aad4328). |
| M14 | Half-budget lifting and logarithmic certificates | L | Done | 2026-12-06 | `lemma17` in [`Lob/HalfBudget.lean`](PriorityGames/Lob/HalfBudget.lean); `theorem18`, `corollary19`, `theorem2_2` and `corollary20` (Theorem 18, Corollaries 19 and 20, Theorem 2(2), with the premise (8) as hypothesis) in [`Lob/Logarithmic.lean`](PriorityGames/Lob/Logarithmic.lean). See [section 5, M14](#m14-half-budget-lifting-and-logarithmic-certificates-l). Green CI: [run 47699641135](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47699641135) on commit [`aad4328`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/aad4328). |
| M15 | Contextual installation | L | Done | 2026-12-06 | `lemma26`, `theorem27` and `theorem2_4` (Lemma 26 at interface level, Theorem 27 and Theorem 2(4) with the contextual premise as hypothesis) in [`Lob/Contextual.lean`](PriorityGames/Lob/Contextual.lean); `noUniformClosedSection` (Section 9.3) and `proposition29` in [`Lob/Sections.lean`](PriorityGames/Lob/Sections.lean). See [section 5, M15](#m15-contextual-installation-l). Green CI: [run 47699641135](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47699641135) on commit [`aad4328`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/aad4328). |
| M16 | Compared calculus and padded checker | M | Done | 2026-12-07 | Gate G2 reached. The compared-calculus laws in [`Claims/Compared.lean`](PriorityGames/Statements/Claims/Compared.lean) and the G2 statement of Theorem 2 in [`Claims/Main.lean`](PriorityGames/Statements/Claims/Main.lean), reviewed by the project owner and frozen before their proofs. `lemma34` in [`Lob/Closure.lean`](PriorityGames/Lob/Closure.lean), `divisionPrinter` in [`Lob/Division.lean`](PriorityGames/Lob/Division.lean), `polynomialTail` and `comparedThresholds` in [`Lob/Polynomial.lean`](PriorityGames/Lob/Polynomial.lean), `paddedChecker` (Appendix C) in [`Lob/Padded.lean`](PriorityGames/Lob/Padded.lean), `literalExpansion` and `dummySlot` (Appendix F.4) in [`Lob/Literal.lean`](PriorityGames/Lob/Literal.lean), and `theorem2` (Theorem 2 for an arbitrary installation, with Lemmas 16 and 25 as named hypotheses) in [`Lob/Theorem2.lean`](PriorityGames/Lob/Theorem2.lean). See [section 5, M16](#m16-compared-calculus-and-the-padded-checker-m--g2). Green CI: [run 47808620638](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47808620638) on commit [`f406d9b`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/f406d9b). |
| M17a | Arithmetization trial run and representation decision | M | Done | 2026-12-07 | Decision 2 settled with the owner: hybrid of a generic compiler and hand-written model functions. Trial in [`Arith/Trial/`](PriorityGames/Arith/Trial/). Phase 5 statements in [`Claims/Phase5.lean`](PriorityGames/Statements/Claims/Phase5.lean), reviewed by the project owner and frozen, after one correction (section 10). M17b to M22d re-sized; M20 split into M20a and M20b. See [section 5, M17a](#m17a-arithmetization-trial-run-and-representation-decision-m). Green CI: [run 47829945334](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47829945334) on commit [`0dd2a85`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/0dd2a85). |
| M17b | Definable functions with provable equations | L | Done | 2026-12-07 | `ValueGraphUnique` and `Translation15` proved for every graph provider, through completeness of PA ([`Arith/Extension.lean`](PriorityGames/Arith/Extension.lean)). The graphs of `cat`, `dec`, `len` and `quot` are correct in ℕ and meet every provider law ([`Arith/Ground.lean`](PriorityGames/Arith/Ground.lean)). No frozen statement changed. See [section 5, M17b](#m17b-definable-functions-with-provable-equations-l). Green CI: [run 47877181314](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47877181314) on commit [`ea770db`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ea770db). |
| M18 | Internal syntax and diagonalization | L | Done | 2026-12-07 | Scope settled with the owner: the core and the internal equations. The graphs of `d` and `inst` meet every provider law ([`Arith/InstModel.lean`](PriorityGames/Arith/InstModel.lean)). The parameterized diagonal lemma is proved for PA over every graph provider, which gives the field `diag` of `CertLaws` ([`Arith/Diag.lean`](PriorityGames/Arith/Diag.lean)). In every model of IΣ₁, numeral codes satisfy Horner's rule and `inst` satisfies the instance equation. `Arith` may import `Abstract` (owner decision). No frozen statement changed. See [section 5, M18](#m18-internal-syntax-and-diagonalization-for-the-surface-coding-l). Green CI: [run 47904745582](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47904745582) on commit [`6ab56c4`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/6ab56c4). |
| M19 | Bridge to Foundation's provability | L | Done | 2026-12-07 | Scope settled with the owner: the external bridge. Payloads and PA agree on the ordinary sentences, by soundness and completeness of the payload calculus (`payload_iff_paThm`, [`Arith/Complete.lean`](PriorityGames/Arith/Complete.lean)). This gives the fields `base` of `CertLaws` for every installation over PA, and `mp`, `allMp`, `taut`, `spec`, `ltMono`, `groundEq` and `groundLt` for every installation over PA whose registry is a graph provider ([`Arith/Logic.lean`](PriorityGames/Arith/Logic.lean)). The internal converse of decision 6 moves to M24. `Arith` may import `Lob` (owner decision). No frozen statement changed. See [section 5, M19](#m19-bridge-to-foundations-provability-l). Green CI: [run 47940137175](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47940137175) on commit [`ce1fcce`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ce1fcce). |
| M20a | Syntax layer of the checker | L | Done | 2026-12-08 | Split from M20 in M17a (owner decision, 2026-12-07). Split again when it started (owner decision, 2026-12-07): M20a arithmetizes the syntax layer of the checker, and the new M20c installs the checker. Every syntax function the checker calls is a program of the M17a compiler that computes it in ℕ on word codes: the wire fields, `decodeWord` and `numer` ([`Arith/Wire.lean`](PriorityGames/Arith/Wire.lean)), the readers with payload declarations and template arguments ([`Arith/ReadProg.lean`](PriorityGames/Arith/ReadProg.lean)), the substitution family, `scope`, `frees` and `ordinary` by one scanner ([`Arith/Subst.lean`](PriorityGames/Arith/Subst.lean)), `lower` ([`Arith/LowerProg.lean`](PriorityGames/Arith/LowerProg.lean)) and `tr gs` for every registry ([`Arith/TrProg.lean`](PriorityGames/Arith/TrProg.lean)). The five-constructor variant is dropped (section 10). No frozen statement changed. See [section 5, M20a](#m20a-syntax-layer-of-the-checker-l). Green CI: [run 47973234567](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47973234567) on commit [`ff7ac04`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ff7ac04). |
| M20c | Closed checker installed | L | Done | 2026-12-08 | Split from M20a when it started (owner decision, 2026-12-07). The payload calculus ([`Arith/PayloadProg.lean`](PriorityGames/Arith/PayloadProg.lean)) and the certificate checker `cert`, `decode` and `checkC`, for both values of the padding flag ([`Arith/CertProg.lean`](PriorityGames/Arith/CertProg.lean)), are compiler programs, correct in ℕ. The verifiers `V` and `V†` are fixed points of the graph of the checker, with the verifier fixed point (16) in ℕ and in PA; erasure (Proposition 32) gives `CertLaws.erasure` and the verifier part of `CertLaws.wf` ([`Arith/Verifier.lean`](PriorityGames/Arith/Verifier.lean)). No frozen statement changed. See [section 5, M20c](#m20c-closed-checker-installed-l). Green CI: [run 48091476396](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48091476396) on commit [`bab78ec`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/bab78ec). |
| M20b | Checker foundations in PA | L | Done | 2026-12-08 | Split from M20 in M17a. Split again when it started (owner decision, 2026-12-08) into M20b, M20d and M20e: about 7–11k lines in three reviews. Words, numerals, tables and the wire fields hold in every model of IΣ₁ ([`Arith/WordModel.lean`](PriorityGames/Arith/WordModel.lean), [`Arith/NumeralModel.lean`](PriorityGames/Arith/NumeralModel.lean), [`Arith/TableModel.lean`](PriorityGames/Arith/TableModel.lean), [`Arith/WireModel.lean`](PriorityGames/Arith/WireModel.lean), [`Arith/HexProg.lean`](PriorityGames/Arith/HexProg.lean)). In every model of PA the verifier holds exactly when the checker program accepts, and `ConcreteOps` fixes the meaning of `len`, `quot` and `inst` ([`Arith/VerifierModel.lean`](PriorityGames/Arith/VerifierModel.lean)). The facts about schemes are in [`Lob/Schemes.lean`](PriorityGames/Lob/Schemes.lean). The checker change (owner decision, 2026-12-08) runs every test on a word that may contain the budget numeral through the instance machine of M18. It changes the verifier `V`, but no statement of M20c ([`Arith/CertProg.lean`](PriorityGames/Arith/CertProg.lean)). The transport spike moves the entry of a modus ponens node into a larger word inside every model ([`Arith/TransportModel.lean`](PriorityGames/Arith/TransportModel.lean)). No frozen statement changed. See [section 5, M20b](#m20b-checker-foundations-in-pa-l). Green CI: [run 48127094297](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48127094297) on commit [`7fbfa7f`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/7fbfa7f). |
| M20d | Checker engine in PA | L | Done | 2026-12-08 | Split from M20b when it started (owner decision, 2026-12-08). In every model of IΣ₁ the instance machine of M18 runs from any state on words that contain the code of a nonstandard numeral, with concatenation and the numeral block by Horner's rule ([`Arith/RunModel.lean`](PriorityGames/Arith/RunModel.lean)). Printed words carry words of the model in their free slots, and printer expressions evaluate in a model ([`Arith/PrintModel.lean`](PriorityGames/Arith/PrintModel.lean)). By the template principle a printed end is accepted and closed, and specialization works on printed templates ([`Arith/TemplateModel.lean`](PriorityGames/Arith/TemplateModel.lean)). The table entry of every node a scheme prints is computed from its fields and from the entries of its children; the leaves come from ℕ and from the verifier ([`Arith/NodeModel.lean`](PriorityGames/Arith/NodeModel.lean)). No frozen statement changed. See [section 5, M20d](#m20d-checker-engine-in-pa-l). Green CI: [run 48176525751](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48176525751) on commit [`acd9e50`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/acd9e50). |
| M20e | Uniform bounded quotation in PA | L | Done | 2026-12-08 | Split from M20b when it started (owner decision, 2026-12-08). PA proves Proposition 33 uniformly in the budget and the input word: for the verifier `V` over a graph provider with concrete ground symbols, the tail of the internal statement of every well-typed certificate scheme is a theorem of PA (`uniform_paThm`), which gives the field `uniform` of `CertLaws` (`certLaws_uniform`, [`Arith/Uniform.lean`](PriorityGames/Arith/Uniform.lean)). In every model of IΣ₁, entries of the checker table move into larger words at larger fuel ([`Arith/TableTransport.lean`](PriorityGames/Arith/TableTransport.lean)), the length recursion and the thresholds hold ([`Arith/LengthModel.lean`](PriorityGames/Arith/LengthModel.lean)), printed node words have their entries ([`Arith/EntryModel.lean`](PriorityGames/Arith/EntryModel.lean)), and a printed scheme is accepted with its length bound, by induction on schemes ([`Arith/SchemeModel.lean`](PriorityGames/Arith/SchemeModel.lean)). With M21, discharges the M13 interface for `S_*`. No frozen statement changed. See [section 5, M20e](#m20e-uniform-bounded-quotation-in-pa-l). Green CI: [run 48187216856](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48187216856) on commit [`a47b073`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a47b073). |
| M21a | Graphs of `β` and `good`; registry completed | L | Done | 2026-12-10 | The text, menu, canonical-parser and ladder programs establish `betaP_nat` and `goodP_nat`. The eight graphs form `gsC`, with `graphProvider_gsC`, `concreteOps_gsC` and the ground-operation readings in models of PA. Local strict build of [`Arith/Registry.lean`](PriorityGames/Arith/Registry.lean). See [section 5, M21a](#m21a-graphs-of-β-and-good-registry-completed-l). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M21b | Literal parser and source-level programs | L | Done | 2026-12-10 | The literal parser, tree view, return labels, compiled instructions, register operations, rank words, names, and ground evaluation have correctness theorems in ℕ under [`Arith/`](PriorityGames/Arith/). See [section 5, M21b](#m21b-literal-parser-and-source-level-programs-l). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M21c | Trace check, the three return formulas, and the concrete installation | L | Done | 2026-12-10 | The count checker implements the interpreter, and each mode has its return equation in ℕ and PA. The concrete installation gives the PA certificate laws and the standard-model equations. See [section 5, M21c](#m21c-trace-check-the-three-return-formulas-and-the-concrete-installation-l). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M21d | Proposition 8 and determinism inside PA | L | Done | 2026-12-10 | PA proves literal retraction and return determinism in all three modes. See [section 5, M21d](#m21d-proposition-8-and-determinism-inside-pa-l). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M22a | Range identity (4) with the budget free | L | Done | 2026-12-11 | `opponentRange_pa`, `ladderName_pa`, and `ladderValue_pa` prove the frozen statements in [`TemplateStatement.lean`](PriorityGames/Arith/TemplateStatement.lean). See [section 5, M22a](#m22a-range-identity-with-the-budget-free-l). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M22b | Lemma 25 | L | Done | 2026-12-11 | [`lemma25_dC`](PriorityGames/Install/ContextualReturn.lean) proves the frozen contextual premise at cutoff seven. The two scan lemmas give `concreteExists`. See [section 5, M22b](#m22b-lemma-25-l). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M22c | Lemma 16 | L | Done | 2026-12-11 | [`lemma16_dC`](PriorityGames/Install/OpponentReturn.lean) proves the frozen positive-branches premise for every recognized template. See [section 5, M22c](#m22c-lemma-16-l). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M22d | Corollary 20 membership computation | M | Done | 2026-12-11 | `ladderOpaque_pa`, `ladderRange_pa`, and [`ladderExchange_dC`](PriorityGames/Install/LadderExchange.lean) prove the frozen statements. See [section 5, M22d](#m22d-common-first-choice-membership-m). Green CI: [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196) on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0). |
| M23 | Unconditional theorems | M | Done | 2026-12-11 | Gate G3 reached. [`theorem2_pa`](PriorityGames/Install/Theorems.lean), the concrete companion results, the [benchmark table and designer incentives](PriorityGames/Install/Benchmarks.lean), and the [budget-one outcomes](PriorityGames/Install/BudgetOne.lean). See [section 5, M23](#m23-unconditional-theorems-m--g3). Green CI: [run 48848446379](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48848446379) on commit [`e195095`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/e195095), the clean-up commit after M23. |
| M24 | Limits of internalization | L | Done | 2026-12-11 | The six statements frozen in [`Install/ProtectionStatement.lean`](PriorityGames/Install/ProtectionStatement.lean) are proved. `Prot_D` holds in ℕ ([`protectionTrue`](PriorityGames/Install/ProtectionTrue.lean)). PA proves it at each fixed budget ([`fixedProtection_provable`](PriorityGames/Install/FixedProtection.lean)). On a menu with at least two actions PA proves `Prot_D → Con(S_*)`, and PA proves neither `Con(S_*)` nor `Prot_D` ([`Install/ProtectionConsistency.lean`](PriorityGames/Install/ProtectionConsistency.lean)). PA proves that `Con(S_*)` implies consistency of the payload calculus ([`certPayloadConsistency`](PriorityGames/Install/PayloadConsistency.lean)). The consistency sentence is that of the installed calculus, and the milestone was not split (decision 11). The link to Foundation's consistency sentence is the optional M24b. See [section 5, M24](#m24-limits-of-internalization-l). Green CI: [run 48880674849](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48880674849) on commit [`ea5d917`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ea5d917). |
| M24b | Foundation's consistency sentence | L | Optional | | Split off M24 on 2026-12-11 (decision 11): PA proves that consistency of the installed calculus implies Foundation's `𝗣𝗔.consistent`, by the converse half of M19 inside an arbitrary model of PA. No other milestone depends on it. |
| M25 | Constructive companions | L | Not started | | Re-sized in M0 (was M–L): HA and both translations must be built. Off the critical path; split before starting. Its statements are frozen when it starts (decision 9). |
| M26 | Compiler pipeline in Lean | L | Optional | | Phase 6, pending decision 1 |
| M27a | Compilation invariant | L | Optional | | Phase 6, pending decision 1 |
| M27b | Run formula characterizes machine runs | L | Optional | | Phase 6, pending decision 1 |
| M27c | PA termination of installed entries | L | Optional | | Phase 6, pending decision 1 |
| M28 | Linked names and numerical claims | M | Optional | | Phase 6, gate G4 |
| M29 | Release audit | S | Not started | | |

**Size legend.** Sizes are relative to each other. Recalibrated after M6 and after M17a (section 5, M6 and M17a results).
S: mostly definitions or one short proof. M: several files, no new infrastructure. L: new infrastructure or long proofs inside PA.
No milestone is XL. Anything that grows past L should be split before work on it starts.

---

## 2. Scope, assumptions and definition of done

**Target.** By default, "complete" means gate G3: every numbered statement, and every unnumbered claim in section 7 outside Appendix F.3, has a `sorry`-free Lean theorem for a concrete installation that keeps the manuscript's wire format. Gate G4 adds the manuscript's literal compiler-generated formulas and the byte-level numbers of Appendix F.3. G4 is optional until decision 1 is settled.

**Decisions this plan assumes.** Changing any of them changes the plan.

| # | Decision | Consequence |
|---|---|---|
| D1 | Foundations are Lean 4, Mathlib and the Foundation library, pinned to a mutually compatible set chosen in M0. The effective-topos repository is not a dependency. | Readers verify with public libraries only. An optional bridge package (M25) can connect to the effective-topos work. |
| D2 | Fidelity is staged. Phases 2 and 3 are proved against an `Installation` interface. The concrete installation of Phase 5 keeps the manuscript's wire format for sources, queries and certificates, but uses Lean-generated arithmetic formulas for the eight ground graphs, the verifier `V` and the return predicate `R_D`. The optional Phase 6 swaps in the manuscript's compiler-generated formulas. | Only the "graph provider" differs between Phases 5 and 6, so no theorem is proved twice. Constants that depend on formula size (for example 8,092,472,809,264) appear only in Phase 6. |
| D3 | PA derivations whose length is never charged to a budget are obtained by existence (completeness, or reasoning in an arbitrary model of PA). Explicit construction with length accounting is used only for the charged certificate constructors: base, modus ponens, specialization, comparison, quotation. | Cutoffs such as `K_{i,T}` and `K_A` are proved to exist and to be computable by the dovetailing search of Appendix F.4. They are not evaluated numerically. |
| D4 | Effectivity claims are formalized as executable Lean definitions with correctness proofs. Mathlib `Partrec`/`Computable` statements are used only where the manuscript's claim is itself about tracking by a partial recursive function (Proposition 15, Corollary 28). | Avoids large volumes of `Primrec` bookkeeping for claims such as "computes a finite listing". |
| D5 | The bounded-Löb package uses Foundation's formula syntax, not an abstract formula type. | The M13 interface is stated in the same language M20 instantiates, so its hypotheses cannot silently drift from what the installation provides. |

**Global definition of done.**

- No `sorry` anywhere. `#print axioms` on every headline theorem shows only `propext`, `Classical.choice`, `Quot.sound`.
- No `native_decide` inside proofs. Executable conformance tests are tests, not theorems.
- Every row of the coverage table in section 7 links to a Lean declaration.
- The statements package has been reviewed against the manuscript by someone who did not write it.

---

## 3. Package layout

| Package | Imports | Content |
|---|---|---|
| `Meta` | Lean core | Tooling: the `@[headline]` attribute and the axiom audit commands. Every package may import it. |
| `Statements` | Lean core, minimal Mathlib, Foundation syntax | Definitions and theorem statements. This is the audit surface. One exception (M17a, approved with the Phase 5 statements): `Claims/Phase5.lean` also imports `Foundation.FirstOrder.Arithmetic.Schemata`, where `𝗣𝗔` is defined, to name PA provability (`FILE_EXTERNAL` in `scripts/check_hygiene.py`). |
| `Abstract` | Mathlib | Results that need only soundness in the standard model and counting. |
| `Categorical` | Mathlib | Open games, exposure, monads. A leaf package, off the critical path. |
| `Lob` | Mathlib, Foundation syntax, `Abstract`; provability as an interface parameter | Proofs over the certificate-calculus interface: the length calculus, the lifting lemma, the closed and contextual theorems. It may import `Abstract` (owner decision, 2026-12-06), to reuse the checker, run and comb lemmas of M7–M11. |
| `Arith` | Foundation, `Abstract`, `Lob` | Definable functions with provable equations, internal syntax, diagonal lemma, the bridge to Foundation's provability. It may import `Abstract` (owner decision, 2026-12-07), to reuse the reader lemmas and the standard semantics of M4–M10, and `Lob` (owner decision, 2026-12-07, M19), to reuse its syntax and encoding lemmas. |
| `Install` | all of the above | Concrete installation and the unconditional theorems. |
| `Literal` (optional) | `Install` | Compiler-generated formulas and the numerical claims. |
| `EffBridge` (optional) | `Install`, effective-topos repo | Realizability route to Corollary 28. Not created in M1; added only if decision 5 calls for it. |

---

## 4. Gates

| Gate | Reached after | What can be claimed |
|---|---|---|
| G1 | M6 | Statements for Phases 1 and 2 are frozen, and the Lean port agrees with the Python reference on the published test vectors. The Phase 3 statements are frozen at M13 and the Phase 5 statements at M17a. |
| G2 | M16 | Conditional main theorem: Theorem 2 and the results of Sections 2 to 10 hold for any `Installation` satisfying the interface laws, **assuming Lemmas 16 and 25 as hypotheses**. Most of the PA-internal work sits in those two lemmas, so G2 must always be quoted with this condition. |
| G3 | M23 | Unconditional theorems for the concrete installation (manuscript wire format, Lean-generated formulas). Default completion target. |
| G4 | M28 | Optional. The same theorems for the manuscript's literal installation, with the numerical claims of Appendix F.3. |

```mermaid
graph LR
  P0[Phase 0: audit and setup] --> P1[Phase 1: statements]
  P1 --> P2[Phase 2: soundness and counting]
  P1 --> P3[Phase 3: bounded Lob, abstract]
  P0 --> P4[Phase 4: arithmetization toolkit]
  P2 --> G2((G2))
  P3 --> G2
  G2 --> P5[Phase 5: concrete installation]
  P4 --> P5
  P5 --> G3((G3))
  G3 -.-> P6[Phase 6: literal encoding, optional]
  P6 -.-> G4((G4))
```

---

## 5. Milestones

### Phase 0. Audit and setup

#### M0. Library audit, toolchain decision, inputs (S)
- **Check in Foundation:** (a) PA, the standard model, the completeness theorem; (b) reasoning inside an arbitrary model of IΣ1 and its internal syntax; (c) a diagonal lemma with free parameters; (d) the second incompleteness theorem from abstract derivability conditions; (e) HA, the Gödel–Gentzen translation and Friedman's A-translation; (f) provably total functions with provable recursion equations (van Oosten, Theorems 4.9 and 4.13).
- **Check elsewhere:** licence and API fit of the Duclaux et al. development (bounded provability, evaluator); any existing Lean 4 open-games library. Confirm the Duclaux et al. citation and its line count before quoting either.
- **Toolchain:** find a Lean toolchain, Mathlib commit and Foundation commit that build together. Foundation pins its own Mathlib, so this choice replaces the repo's current `v4.37.0-rc2` pin.
- **Inputs:** add to the repo the accompanying source archive: `source/*.py`, `cde-names.json.gz`, `link-receipt.json` and `manuscript.tex`. M6 needs these, and so do M26 and M28 if Phase 6 is kept. `check.py` reads `manuscript.tex` directly.
- **Done when:** each of (a) to (f) is marked "available", "adapt" or "build"; the pinned set builds; the archive is in the repo; M17b to M19, M24 and M25 are re-sized.

**M0 results (2026-12-05).** Foundation at commit `175a8c13`; paths are relative to `Foundation/FirstOrder/`.

| Item | Verdict | What Foundation has | What this project must add |
|---|---|---|---|
| (a) PA, standard model, completeness | available | `𝗣𝗔` (`Arithmetic/Schemata.lean`), `models_Peano : ℕ ⊧* 𝗣𝗔`, soundness `Theory.Proof.sound`, completeness `Theory.Proof.complete`, and `Arithmetic.complete` (true in every model of `T` gives `T ⊢ φ`; `Arithmetic/Basic/Model.lean`), which is the route of D3. | A check that the manuscript's signature and axioms match ℒₒᵣ and `𝗣𝗔` (`equiv_of_models` makes this cheap). |
| (b) Arbitrary model of IΣ1, internal syntax | adapt | `Arithmetic/Bootstrapping/` (about 13.6k lines): internal terms, formulas, substitution and proofs (`Provable`) in every model of `𝗜𝚺₁`; `internalize_provability` and `provable_iff_provable` relate internal and external provability. | The surface coding: Horner numerals, `inst`, `d`, the wire format, line-list proofs and proof-length accounting, built with Foundation's coding-independent toolkit (`PR.Blueprint`, `Fixpoint`, HFS sequences, the `definability` tactic). Foundation's `⌜·⌝` is a global instance, so the surface coding needs its own notation or local instances. |
| (c) Diagonal lemma with free parameters | adapt | `parameterized_diagonal` (`Bootstrapping/FixedPoint.lean`), for Foundation's coding. | A proof for the surface `d`. Foundation's proof depends on the coding only through a Σ1 definition of the substitution function and one ground calculation, so it carries over. |
| (d) Second incompleteness from abstract conditions | adapt | `Incompleteness/ProvabilityAbstraction/Basic.lean`: `Provability` (D1), `HBL2`, `HBL3`, `Diagonalization`, then `con_unprovable` and `löb_theorem` for any predicate satisfying them; Foundation's own instance gives `consistent_unprovable`. | Using it for the payload predicate needs a numbering, a diagonalization instance, D1, D2 and above all D3 (formalized Σ1-completeness) for the payload calculus. Decision 6 proposes a route that avoids this. |
| (e) HA, Gödel–Gentzen, A-translation | build | Only LJ, intuitionistic theories and the Gödel–Gentzen translation for pure logic (`Provable.gödel_gentzen`, `LJ/GoedelGentzen.lean`). | HA, the negative translation at the level of theories, Friedman's A-translation, Π2-conservativity and number realizability. |
| (f) Provably total functions with provable recursion equations | adapt (recursion, sequences); build (definitional extension) | `Arithmetic/HFS/PRF.lean`: primitive recursion with a Σ1-defined result and its recursion equations in every model of `𝗜𝚺₁`; HFS sequences (`HFS/Seq.lean`). | Each function is set up by hand: there is no general "every primitive recursive function is provably total" theorem. Sequences are HFS-coded, not van Oosten's remainder coding (relevant only to Phase 6). The extension by the eight ground symbols, `F ↦ F°` and (15) are absent. |

Foundation contains no `axiom` declaration, no `native_decide` and no live `sorry`; the seven textual occurrences of `sorry` are in comments.

*Outside Foundation.*
- **Duclaux et al.** Citation confirmed (six authors; arXiv v1 15 November 2026, v2 26 November 2026). Code: https://github.com/ColombanD/open-source-game-theory. It has **no licence**, pins Lean and Mathlib `v4.33.1` with Foundation `58c76ac8`, and the paper says LLM agents wrote most of it. It has a bounded provability predicate (`LenBox`) and a bounded Löb theorem (`family_found`), but stated for PA with constants for the two Prisoner's Dilemma actions. It is a reference, not a dependency.
- **Open games in Lean 4.** None found. `elazarg/GameTheory` (Apache-2.0, same Lean and Mathlib pin) has normal-form and extensive-form games and mechanism design, but no open games. `bmorphism/paraoptic` (no licence) has a small open-games layer and serves as a design reference only. So M12 builds its own layer; decision 3 recommends plain structures.
- **Foundation paper.** arXiv:2609.13780 confirmed: Saitou and Noguchi, describing Foundation at its tag `v1`.

*Inputs.* The source archive is in [`manuscript/`](manuscript/README.md). `manuscript.tex` was supplied by the author and compiles to the text of the PDF. The ten `source/*.py` files are extracted verbatim from Appendix H by `scripts/extract_listings.py`. `cde-names.json.gz` and `link-receipt.json` were regenerated by `source/install.py`. Their lengths match the table of Appendix F.3 exactly, `source/check.py` passes with the counts stated in Appendix F, and the report is stored as `source/expected-conformance-report.json`.

*Toolchain.* Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`) and Foundation `175a8c13`. Foundation at that commit pins the same toolchain and Mathlib revision, and its CI (`lake build Foundation --wfail`) passed there. A local build of the whole library completed 2,876 of its 3,022 jobs without an error before it was stopped for lack of memory.

*Re-sizing.* M17b stays L, M18 stays L, M19 goes from M to L, M24 from L to M, and M25 from M–L to L (status table).

#### M1. Repository scaffold and proof hygiene (S)
- **Deliverables:** Lake project with the packages of section 3, on the toolchain chosen in M0. CI that builds, rejects `sorry`, and prints the axioms of headline theorems. A blueprint (dependency graph of statements) seeded from section 7.
- **Done when:** CI is green on the empty skeleton and the blueprint lists all 35 numbered items.

### Phase 1. Statements

#### M2. Menus, sources and words (S)
- **Covers:** Definition 1. Shortlex enumeration and rank inversion used in (6). The count `N_b(k)`. The zero-budget convention of Section 1.2.
- **Deliverables:** ordered menus with immutable identifiers and default last; sources as byte strings; words over the 100-character alphabet in `string.printable` order; the rank-to-word bijection.
- **Done when:** the bijection and `|W_k| = N_b(k)` are proved.

**M2 results (2026-12-05).** All in `PriorityGames.Statements`, sorry-free.
- *Menus* (`Menu.lean`). `Menu α`: a nonempty duplicate-free list of actions with `default` the last one. The installed menus of Appendix A: `Installed.menugood`, the immutable identifiers `aid` (bench actions `C`–`F`, then `act_n`), `menucode` and `getmenu`, with `getmenu_menucode`, `aid_injOn` and `Menu.ofGood`.
- *Sources* (`Bytes.lean`). `Bytes := List UInt8`, with the byte-level readers that M3 needs: lines, canonical decimals (`readCanonical_eq_some_iff`), identifiers, the UTF-8 test, and the sentinel code `wordnum` with its inverse `decodeWord`.
- *Words* (`Words.lean`). `rankEquiv : SearchWord b k ≃ Fin N` is the rank-to-word bijection of the scan (6), with the zero-budget convention (`N = 1` and the empty word at `k = 0`); `unrank_eq_some_iff` says `w_j` is the unique word of rank `j`; `shortlex_iff_rank_lt` says rank order is shortlex order. `card_nonemptyWord`: there are `N_b(k)` nonempty words of length at most `k`. `rankword` instantiates the enumeration with the 100 characters of `string.printable`.

*On `|W_k| = N_b(k)`.* Section 3 defines `W_n = {w : |w| ≤ n}`, which contains the empty word, so `card_word` proves `|W_k| = 1 + N_b(k)`. The manuscript only uses `N_b(k)` for the nonempty candidates searched at `k > 0` (Theorem 21, Section 8), which is `card_nonemptyWord`. The plan's wording was loose; the manuscript is consistent.

#### M3. Guest language: printers, parsers, recognizers (M)
- **Covers:** Appendix D printer and parser, (18), (19). Appendix A literal-variant scanner and the opaque register-machine language. The `Ret` box of Section 4. The recognizer (10) with `lad`, `head` and the budget reader of Section 9.1. The comb family of Section 8. The naming fold (1).
- **Deliverables:** executable definitions with their purely syntactic lemmas.
- **Done when:** parse-after-print (18), the address lemma (19) and pairwise distinctness of comb texts are proved.

**M3 results (2026-12-05).** All in `PriorityGames.Statements`, sorry-free.
- *Parse-after-print (18).* `Guest.parse_ops` for the generic parser `P_j` on classified lines, and for the canonical printer `Canonical.parse_body` (`P_j(E_j(T) v) = (T, v)`) with its converse `eq_body_of_parse`; on whole texts `parseText_print`, `eq_print_of_parseText` and `print_injective`.
- *The address lemma (19).* `compile o T` is `C_o(T)`; `length_compile` gives `|C_o(T)| = n(T)`, and `LocatedAt.node` says that if `C_o(node(d, b, U, V))` sits at `o` in a code, then the instruction at `o` is `ask(d, b, f)` with `f = o + 1 + n(U)`, `C_{o+1}(U)` sits at `o + 1` and `C_f(V)` sits at `f`.
- *Comb texts.* `combText_injective`: distinct bit strings give distinct comb texts, at every budget; `combText_injective_of_menugood` for `a_i` and the default of an installed menu; `nodup_combTexts` for the `2^m` combs of length `m`.
- *Other deliverables.* The literal-variant scanner (`Literal.normrowsRaw`, a line-by-line port of the raw mode of `normrows`) and `treeview`; `Ret` with `ret_print` and the identity (4) for a printed root (`mem_ret_root`); the `RM:` syntax with the list code (`unlist_listint`, `listint_unlist`); the ladder printer with `lad` (`ladread_ladder`), `head` and `β` (`beta_ladder`, `beta_print`); the recognizer (10) (`good_print`, `eq_of_good`, `good_combText`); surface terms and the naming fold `Q` of (1), with `evalWord_name` (`Q(s)` evaluates to the code of `s`), `name_injective` and the computable inverse `unname` (`unname_name`).

*Representation.* The Python reference parses into a flat code with a stack. The Lean parser builds the tree, and `compile 0` gives the flat code `C_0(T)`; the tests check that it equals the reference's. The syntactic lemmas live next to their definitions in `Statements` (its docstring now says so).

*Tests.* `scripts/gen_reference_tests.py` writes `PriorityGamesTest/Reference.lean` from the reference and the fixtures of `manuscript.tex`, and CI checks that it is current. Its 177 `#guard`s compare the Lean definitions with the reference on: ranks (all 10,000 two-character ranks and the edges), menus, ladders, 15 comb texts and their parses, `good` and `β` on all 768 combs of `check.py`, the literal cases and `Ret`, the list code and `RM:` texts, and `Q`. This is part of the M6 test suite.

#### M4. Surface syntax and certificate checker (M)
- **Covers:** Appendix B: terms and formulas with the eight ground symbols, the wire encoding, the line-list payload calculus with its fourteen schemes and declarations, the six certificate constructors, the graph translation and logical lowering. The contextual elaborator (11).
- **Deliverables:** the checker `C(v, w, F)` and the contextual decoder as executable definitions, parametric in the ground-graph registry and the verifier formula.
- **Done when:** the two worked byte vectors of Appendix B are accepted and the rejection cases of Appendix G are rejected.

**M4 results (2026-12-05).** All in `PriorityGames.Statements.Surface`, executable and sorry-free.
- *Syntax* (`Term.lean`, `Formula.lean`). Terms with the eight ground symbols and formulas with `=`, `<`, `⊥`, `→`, `∧`, `∨`, `∀`, `∃` over de Bruijn indices; the wire encoding `encode`; substitution as in `definitions.py` (`subst`, `many`, `instantiate`, `general`); the logical lowering `lower`; Horner numerals with their reader (`numer_num`). Template arguments `param j` (wire `?j.`) carry the declarations of the payload format.
- *Reader and payload* (`Reader.lean`, `Payload.lean`). The wire reader with declarations (`~`), the fourteen schemes (`scheme`) and the record lines of a payload (`Payload.lines`, `payload`).
- *Checker* (`Checker.lean`). The value-graph translation `graph`, `tr` (`F°`), the six certificate constructors (`cert`), the closed decoder `decode` (`∂*`) and the checker `checkC` (`C(v, w, F)`), parametric in the registry (a list of graph formulas, inputs in argument order then the value) and the verifier formula; `pad = true` gives the padded checker of Appendix C. Recursion is by fuel `|w| + 1`.
- *Evaluation and elaboration* (`Eval.lean`, `Elaborator.lean`). Values of the ground symbols (`instcode`, `catCode`, `Term.value`, `teval`), truth in ℕ (`Formula.Holds`), and the contextual decoder `elaborate` (11) with `elaborate_at` (the converse half of Lemma 26).

*Tests.* `PriorityGamesTest/Checker.lean` (generated) has 44 `#guard`s mirroring `kernel_checks` and the checker cases of `compiler_checks`: both worked vectors of Appendix B (decoded ends and `checkC`), the rejections (wrong end, `1 < 0`, a mutated and a truncated modus ponens, a wrong payload, the side condition of scheme 4, an undeclared `~1.1`), the contextual words `a@`, `s@`, `b@`, `d@`, `p@`, the joint word with and without padding, exact quotation, the quote and tail words, and the ground functions `inst`, `d`.

#### M5. Interpreter and installation interface (M)
- **Covers:** Definition 4. The transition (20), traces (13) at the semantic level, the scan (6), the ladder map (5), the query maps `X_a`, `Y_a`, `J_a` of Section 2.1.
- **Deliverables:** small-step semantics, `Returns`, `Out`. The `Installation` structure: decoder at a frame, word grading, single-end flag, and the specifications of (14) and (16) as predicates on candidate formulas.
- **Done when:** uniqueness of first-return traces is proved (the map `m` of Section 2 is monic).

**M5 results (2026-12-05).** All in `PriorityGames.Statements.Interpreter`, sorry-free.
- *Configurations and queries* (`Config.lean`). Frames with the swap `τ`; configurations with the tags `0`–`6` of Appendix D and their list code `κ` (`Config.code`); the query strings and the query maps `X_a`, `Y_a`, `J_a` (`queryX`, `queryY`, `queryJ`); `eventgoal`; the `Installation` structure (decoder at a frame, installed return formula, single-end flag with frame independence) with the grading `decodeAt` and the closed, padded and contextual installations.
- *Semantics* (`Step.lean`). The transition (20) as `step`; traces (13) as `Trace`; `Returns`, `returnSet`, `Out` and `ObsEq` (Definition 4); `trace_unique` (two traces at one frame are equal and return the same action), `firstReturn_frame_injective` (the map `m : H_D → Γ` is monic) and `retCodes_subsingleton` (`e(x) ∈ Part(A)`); the executable runs `run` and `traceFrom`.
- *Scan, ladder map and specifications* (`Ladder.lean`). The scan (6) as `search`, the ladder map (5) as `ladderMap`, and (16) and (14) as predicates on candidate formulas in their standard-model reading (`VerifierSpec`, `ReturnSpec`).

*Note.* The reference interpreter fails a trial on a word of fewer than three bytes without decoding it (`transition` in `definitions.py`); `step` does the same. Every principal checker rejects such words, so this changes no outcome; adequacy (Proposition 14) is stated with that hypothesis (`RejectsShort`).

#### M6. Statement file (Phases 1–2) and conformance tests (M) → G1
- **Covers:** statements of every item proved in Phase 2, and the unnumbered claims of section 7 that Phase 2 covers. Drafts of the Phase 3 statements, handed to M13. Appendix G fixtures. The wire-format part of "Extent of the executable checks" (Appendix F.4).
- **Deliverables:** one file stating the Phase 2 theorems, and one with the Phase 3 drafts. An executable test suite reproducing: the Appendix G assertions, the 768 comb parses, the 10,000 two-character shortlex ranks, and the budget-one outcomes (E,D) and (E,E) in both installations.
- **Done when:** the Phase 2 statements are reviewed and frozen; tests pass in CI.
- **Not frozen here:** the Phase 3 statements. They are parametric in the certificate-calculus interface that M13 designs against the APIs planned for M18 and M20, so they are frozen at M13 (decision 9). The statements of the concrete-installation theorems (Phase 5): their form depends on the formula representation chosen in M17a, and they are frozen there.

**M6 results (2026-12-05).** The tests are complete and pass in CI; the Phase 2 statements are reviewed and frozen. Gate G1 is reached.
- *Tests.* `PriorityGamesTest/Play.lean` (generated, 41 `#guard`s) reproduces `play_checks` and the comb assertions of the Appendix G listing: the budget-one outcomes `(E, D)` against `DU_1` and `(E, E)` against `EU_1` in both installations (by action identifier, `(3, 2)` and `(3, 3)`), each with its trace accepted by `Trace` and rejected when extended, reversed or given the wrong action; the `RM:0` sink and the one-instruction register machine; all 768 comb parses with `Ret = {D, E}`; for all 768 combs, the paired joint target whose first conjunct is the projected root target and differs from the second, with 256 distinct targets per budget; and the remaining `Ret` cases, the joint string and the query-closure identities. With `Reference.lean` (the 10,000 two-character ranks among its 177 guards) and `Checker.lean`, this is the test suite of M6.
- *Statements.* Every item of Phases 2 and 3 is stated as a `def … : Prop` in the namespace `PriorityGames.Claims`; [`Claims.lean`](PriorityGames/Statements/Claims.lean) imports both files. [`Claims/Phase2.lean`](PriorityGames/Statements/Claims/Phase2.lean) (M7–M12, frozen at G1) is stated against the executable interpreter, with the standard-model readings of (14) and (16) and correct ground graphs as hypotheses (`StandardModel`); its definitions are in `Claims/Support.lean` and `Claims/Games.lean`. [`Claims/Phase3.lean`](PriorityGames/Statements/Claims/Phase3.lean) (M13–M16, drafts frozen at M13) is stated over `LobData` (`Claims/Lob.lean`: provability on Foundation sentences, decision D5, and the formulas of an installation), parametric in the interface laws `Laws` that M13 writes, with Lemmas 16 and 25 entering through their premise displays (`Premise8`, `ContextualPremise`). Not stated here: Lemmas 16 and 25 themselves, Corollary 28 and the PA forms of Propositions 8 and 32 (Phase 5, frozen at M17a).
- *Review and freeze.* The Phase 2 statements were written by Claude and reviewed and approved by the project owner on 2026-12-05, including the two choices put to the reviewer: (1) Proposition 15's tracking claim is `Nat.Partrec` on codes (D4); (2) Propositions 14 and 35 assume that the checker rejects words of fewer than three bytes (`RejectsShort`), matching the reference interpreter (see the M5 note). The frozen files are `Claims/Phase2.lean` and the definitions written for it, `Claims/Support.lean` and `Claims/Games.lean`; their hashes are in `scripts/frozen.sha256`, and CI checks them. The M2–M5 definitions the statements rest on are not hashed, so that later milestones can add syntactic lemmas next to them. The conformance tests guard their behaviour, and a change that alters what a frozen statement says is a statement change (section 10, R7). The points about the Phase 3 drafts moved to M13.
- *Completion audit and re-freeze (2026-12-05).* M0 to M6 were checked item by item against their "Covers" and "Done when" lines, with the project owner's approval to close the gaps found. (1) M9 covers the grade maps and proof transformations of Section 3, which had no statement: `ProofTransformations` (proof transformations compose, with the composite grade function) and `ClosedEvidence` (closed evidence is `Γ ×_Sent Pr_n`) were added to `Claims/Phase2.lean`, with `Cert` and `ProofTransformation` in `Claims/Support.lean`; both were checked to be provable before freezing. (2) A docstring of `LeafSupport` cited the grafting identity as (6); it is (2). (3) Of the wire-format checks listed in "Extent of the executable checks" (Appendix F.4), only the quotient-step endpoints had no test: `Checker.lean` now ports `prefix_rules` of `division.py` and runs the chain check of `compiler_checks` on all 774 inputs (six divisors, `n < 129`), with samples compared against the reference (50 `#guard`s in all). (4) The blueprint promised to list unnumbered claims once stated in Lean; the seven unnumbered statements of M6 are now in the `\lean` list of the nearest numbered item, each with a note. The statements of the Phase 2 items are otherwise unchanged; `scripts/frozen.sha256` was regenerated for the two edited files.
- *Re-sizing after M6.* With the statements written, M8 goes from S to M (Propositions 14 and 35 are simulation proofs through every stage and search of the ladder) and M10 from M to L (Proposition 15's `Nat.Partrec` claim needs computability proofs on codes for the trace check, which runs the checker). M7, M9, M11, M12 and M13 keep their sizes; M13's added freeze is statements, not infrastructure. Phases 4 and 5 are recalibrated after M17a.

### Phase 2. Results that need only soundness and counting

#### M7. Return-label analysis (M)
- **Covers:** Propositions 7, 11, 12, 13. Equations (2), (3), and (4) for a fixed printed tree. The lax naturality comparison of Section 4.2.
- **Done when:** `Ret` soundness (3) holds for every source, including opaque and partial ones.

**M7 results (2026-12-06).** All in `PriorityGames.Abstract`, sorry-free, proving the statements frozen at G1.
- *Leaf and conservative support* (`Support.lean`). `leafSupport` (Proposition 11): `supp` is finite and inhabited, it is the unique fold with singleton leaves and binary unions, and it satisfies the grafting identity (2). The monad laws of `H` (`pure_bind`, `bind_pure`, `bind_assoc`, through `join_bind`); `alpha_graft` and `alpha_finite` (`α` is a monad morphism with finite values); `alpha_ofTree` (on a recognized tree `α` is the leaf set); the lax naturality of the concretization (Section 4.2, `image_conc_subset`).
- *What the parsers accept* (`Parse.lean`). The leaves of the syntax view, canonical or literal, are menu labels (`leaves_treeview`). A ladder print is not recognized as a tree at any menu (`treeview_ladder`), so `Ret` is the whole menu on it. The ladder reader accepts only exact prints over a good menu (`ladread_sound`).
- *Runs* (`Run.lean`). `Path`: the configurations reached by non-halting steps, with their search events. A path from the initial configuration to a halt is a first-return trace, and it fixes the transcript and the return set (`Path.trace`, `Path.transcript_eq`, `returnSet_eq_singleton`). An invariant of the transition holds at the returned configuration (`halt_of_trace`). M8 uses the same tools.
- *Return labels* (`Returns.lean`). `retSoundness` (3), for every source: the run of a recognized tree stays among counters, guard scans between counters and returns of its leaves (`TreeInv`), and every other source is opaque with `Ret = A`. `conservativeSupport` (Proposition 13), whose source clause is `concMenu_alpha_parseOpaque`. `sourceInspection` (Proposition 7): for distinct actions `a₁, a₂`, the prints of `node(0, a₁, leaf a₁, leaf a₂)` and of `leaf a₂`, with the identifier `P` (valid at every good menu), both return `a₂` against every argument under every installation, because the only word searched at budget 0 is empty and a trial word needs three bytes; their `Ret` are `{a₁, a₂}` and `{a₂}`. The manuscript's proof pairs a leaf with an opaque register program; the Lean witness uses two recognized prints and needs no register-machine run.
- Equation (4) for a fixed printed tree was proved at M3 (`mem_ret_root`).

#### M8. Stage composition and adequacy (M)
- **Covers:** the exception monad of Section 5, (5), (6), Proposition 14. Appendix E: the writer-exception monad and Proposition 35.

**M8 results (2026-12-06).** All in `PriorityGames.Abstract.Ladder`, sorry-free.
- *The scan (6).* `path_scan`: the scan for a query with goal `H` accepts at the first word that decodes to `H`, logging each trial and the commitment of the stage, or exhausts the words and passes to the next stage. It uses `RejectsShort` for the three-byte test, and `eventgoal_joint` (the joint query of a menu action asks `J_a`, with `jointQuery_inj`).
- *The stage composite (5).* `path_stage`: the run from stage `i` follows the remaining lifted stages of `liftedLadder` and logs their events (fold lemmas `foldl_inl`, `foldl_inr`, `finish_append`); `path_ladder` starts it at the initial configuration of the ladder print.
- `actionAdequacy` (Proposition 14): `e(s_k, t) = {L_k(t)}` for every installation that rejects words of fewer than three bytes, whatever the opponent.
- `traceAdequacy` (Proposition 35): the log of the writer-exception lift is the transcript of the first-return trace, and the lift erases to `ladderMap` at every frame (`liftedLadder_snd`, through `scanLog_snd`: a scan log accepts exactly when `search` finds a word).

#### M9. Names and evidence wires (S)
- **Covers:** Proposition 8, external parts: retraction in the standard model, injectivity, computable inverse, the budget contexts `U`, `V`. Definition 9. Lemma 10. Grade maps and proof transformations of Section 3.

**M9 results (2026-12-06).** All in `PriorityGames.Abstract`, sorry-free.
- *Evidence wires* (`Evidence.lean`). `evidenceConventions` (Definition 9: the empty word has no end under either principal installation, and the wires nest in the grade); `changeOfSource` (Lemma 10, with the explicit isomorphism `(d, (v d, w)) ↦ (d, w)`); `proofTransformations` (identities, and composites with the composite grade function); `closedEvidence` (a single-end decoder cuts out the wire at one frame).
- *Names* (`Names.lean`). `literalRetraction` (Proposition 8, external parts). Runs split where the digit class changes (`runs_append`), so the budget `δ(k)`, which sits between `(` and `,` in every print, is one run, with chunk `dec(k‾)`. A print is written as `Block`s (literal text, or a hole `u δ(k) v` between non-digits), and `tmpl` folds them with `dec(#0)` at each hole (`tmpl_spec`, `name_flatMap`). The contexts `U` and `V` are `tmpl` of the ladder blocks and of the opponent blocks (the header, then one block per body line; `opponent_eq`), for every identifier, action and fallback tree. M21d proves the retraction equation in PA, and M22a covers specialization inside PA with the budget free.
- The eleven theorems of M7–M9 are tagged `@[headline]`, so CI prints their axioms (`PriorityGames/Audit.lean`): at most `propext`, `Classical.choice` and `Quot.sound`.

#### M10. Soundness and protection (L)
- **Covers:** soundness of both checkers in the standard model (the semantic halves of Proposition 32 and Lemma 26). Proposition 15 with the factorization (7), except its computable operator on codes (M10b). Theorem 2(1).
- **Notes:** protection follows from soundness in ℕ. The Friedman-and-realizability route is deferred to M25.
- **Done when:** Theorem 2(1) holds for every installation whose formulas satisfy the standard-model reading of (14) and (16).

**M10 results (2026-12-06).** All in `PriorityGames.Abstract`, sorry-free. With the owner's approval (2026-12-06), Proposition 15's computable operator on codes, the `Nat.Partrec` half of the frozen statement `Protection`, moved to M10b.
- *Semantics* (`Semantics.lean`, `Base.lean`). Truth of substitution instances (`holds_bind`, with `holds_shift`, `holds_instantiate`, `holds_general` and `holds_many_env`), coincidence on the free slots, and the values of numerals and names. The payload calculus is valid in ℕ (`payload_valid`), and under correct ground graphs the graph translation preserves truth (`holds_graph`, `true_of_payload`).
- *Reader and certificates* (`Reader.lean`, `Checker.lean`). The reader inverts the wire encoding (`readFormulaAll_encode`). A certificate reads the same end in any window with the same bytes (`cert_transport`), so a child slice decodes to its end. An accepted word with end `e` has at least `2|e| + 2` bytes (`length_of_decode`). All six certificate tags preserve truth in ℕ (`cert_true`), and so does the contextual elaborator (`elaborate_true`).
- `checkerSoundness` (the semantic halves of Proposition 32 and Lemma 26): closed, padded and contextual ends are true in ℕ, under `GroundSpec` and the verifier specification (16). Both principal checkers reject words of fewer than three bytes (`rejectsShort_principal`).
- *Protection* (`Protection.lean`). `traces_of_joint` (Proposition 15, the traces): joint evidence `∂(x, w) = J_a(x)` gives first-return traces at `(x, a)` and `(τx, a)`, unique by `trace_unique`. `theorem2_1` (Theorem 2(1)): a nondefault return of `L_k` comes from an accepted scan for its joint query, whose second conjunct is the partner's return.

#### M10b. Protection as a partial recursive operator (M)
- **Covers:** Proposition 15, its computability half: one `Nat.Partrec` operator on codes computes the two traces on accepted inputs (the frozen statement `Protection`).
- **Notes:** split from M10 on 2026-12-06 with the project owner's approval, and off the critical path. The traces themselves are M10's `traces_of_joint`. The extractor is unbounded search over trace codes, shown partial recursive and total on accepted inputs; this needs computability proofs for the trace check on codes, including the checker.
- **Done when:** `Protection` is proved as frozen.

#### M11. Finite support and order of quantifiers (M)
- **Covers:** Theorem 21 with a verified listing algorithm for (9). Theorem 22, first part, and the explicit counterexample search, stated as a computability claim with the search as witness. Proposition 24 with its literal constants (these depend on the wire format only). Corollary 23, stated as computability of the least cutoff by the finite search of its proof, and the final sentence of Theorem 22, both conditional on a per-template tail. The proportion bound `N_b(k)/2^m`. Theorem 2(3).

**M11 results (2026-12-06).** All in `PriorityGames.Abstract`, sorry-free.
- *The table* (`FiniteSupport.lean`). The slot reader returns the argument of a free slot that occurs (`formulaSlot_many`). A return formula that witnesses a return mentions slots `0`, `1` and `2` (`frees_zero`, `frees_one`, `frees_two`, from (14) read in ℕ), so the joint query determines `(t, a)` (`queryJ_inj`) and `unquery` inverts it (`unquery_queryJ`). An accepted scan fixes the ladder's action (`ladderMap_of_accept`). `finiteSupport` (Theorem 21): the listing (9) is exact, `|E_k| ≤ N_b(k)` for `k > 0`, the empty word is rejected and `E_0 = ∅`.
- *Runs of printed trees* (`Trees.lean`). Every scan halts (`path_scan_any`), so a printed tree returns one of its leaves against every argument (`returns_print`). A guard of identifier `p` asks the goal `Y_b` (`eventgoal_opp`; `validid` excludes `opp`, for which the own and opponent queries coincide). When the ladder defaults against a comb, soundness makes the comb's root fail, and the encounter is `(a_r, a_r)` (`coordinates_comb`).
- *Combs* (`Combs.lean`). `sharpOrder` (Theorem 22, first two sentences, from `2^{7(k+1)} > N_b(k)`), `leastCutoff` (Corollary 23, `kmin_isLeast`), `combCounting` (Section 8) and `theorem2_3` (Theorem 2(3)). `combLowerBound` (Proposition 24) by spelling. An accepted word has `|w| ≥ 2|J| + 2`, the joint end `J` holds two copies of the partner's name (`queryJ_encode_ge`), a name costs at least 48 bytes per nondigit byte (`name_encode_ge`), and a comb with `n` guards has at least `2n(n+1) + 50n` nondigit bytes (`nondigits_combText`). So every accepted word has at least `384n(n+1) + 9600n + 4` bytes, which exceeds every `k < 64n(n+1) + 4nℓ(k)` (`budget_lt`, from `2^{ℓ(k)-1} ≤ k` and `L² < 2^{L-1}`). The manuscript also counts the budget digit runs; the nondigit count with this numeric step suffices.

#### M12. Designer game and categorical packaging (M)
- **Covers:** Definition 3 and forward wires. Propositions 5 and 6. Definition 30, the best-response relation (12), Proposition 31 conditional on the two benchmark outcomes, and the weak-equilibrium remark of Section 10.
- **Notes:** needs a small open-games library (open games, sequential and tensor composition, decisions, the tensor-of-decisions best response of Ghani et al., Section VII) and Kavvos-style P-categories with exposures.

**M12 results (2026-12-06).** Sorry-free.
- `PriorityGames.Categorical` (`Categorical/Games.lean`): `forwardWires` (Definition 3, Section 3), `exposure` (Proposition 5), `encounter` (Proposition 6, with the menu hypothesis of section 10) and `designerBestResponse` (Definition 30, (12)).
- `designerIncentives` (Proposition 31, conditional on the two benchmark outcomes, with the two remarks of Section 10) is in `PriorityGames/Abstract/Designer.lean`, because it needs soundness and adequacy, which the `Categorical` package may not import. The ladder and the printed trees are total (`ladder_total`, `print_total`). A guard returns its label only when the partner returns that label against it (`guard_returns`), and the partner mirrors the ladder's nondefault returns (Theorem 2(1)).
- The thirteen theorems of M10–M12 are tagged `@[headline]`, so CI prints their axioms: at most `propext`, `Classical.choice` and `Quot.sound`.

### Phase 3. Bounded Löb over an abstract certificate calculus

#### M13. Certificate-calculus interface and length calculus (M)
- **Covers:** the constructor laws of Appendix B as an interface, stated over Foundation's formula syntax (D5). The length recursion (17). The thresholds `T_h(a, b)`. Numeral bounds `ℓ(k) ≤ |k̄| ≤ c(1 + ℓ(k))`. The statement of Proposition 33 as an interface field. **The Phase 3 statements** (decision 9), starting from the M6 drafts in [`Claims/Phase3.lean`](PriorityGames/Statements/Claims/Phase3.lean): the parameter `Laws` replaced by the interface; the laws of the compared calculus of Lemma 34 (Critch's Properties 1–4, linear case), which the drafts leave as a stub; and the computability, by the dovetailing printer of Appendix F.4, of the Phase 3 cutoffs, the certificate generators and the grade map of Proposition 29 (D3), which M14 and M16 prove.
- **Notes:** the interface lists the constructor laws that must be provable inside PA uniformly in the word and the budget, including the diagonal-lemma instance that Lemma 17 needs. Keep the charged/uncharged distinction of D3 explicit. The freeze moved here from G1 (decision 9) adds work to M13; recalibrate its size with the others after M6.
- **Review points carried over from M6:** (1) Theorem 27 and Theorem 2(4) assume the contextual premise display, which the manuscript derives from Lemma 25 and the first-accepting-rank construction; (2) Proposition 33's external form omits the literal-bound case; the frozen statement should include it, or the omission should be recorded in section 10; (3) whether the computability claims above are stated separately or as part of each theorem. All three were settled with the owner on 2026-12-06 (see the results below).
- **Done when:** the interface is written, and each field has been checked against the API planned for M18 and M20, either by a toy instance or by a written mapping. This catches fields that M20 cannot provide, and fields that quietly assume a conclusion. The Phase 3 statements are reviewed by someone who did not write them and frozen.

**M13 results (2026-12-06).** Statements frozen with the owner's approval; proofs in `PriorityGames.Lob`, sorry-free.
- *The interface* ([`Claims/Calculus.lean`](PriorityGames/Statements/Claims/Calculus.lean)). The charged constructors of D3 are printed with their lengths counted: the certificate printers `baseWord`, `mpWord`, `specWord` and `cmpWord`, the printer expressions `Printer` with their length vectors `lam` for (17), and certificate schemes `Scheme` (base, modus ponens, specialization at the budget numeral, comparison, the input word and its bounded quotation). The uncharged reasoning is the structure `CertLaws d`: well-formedness of the installed formulas (`wf`), the logic of the theory (`mp`, `allMp`, `taut`, `spec`, `ltMono`, `groundEq`, `groundLt`), Proposition 32 in both directions (`erasure`, `base`), the parameterized diagonal lemma (`diag`) and Proposition 33 in its PA-uniform form (`uniform`). No field mentions the half-budget implication or its conclusion.
- *The written mapping to M17b–M21.* `wf`: M20, M21. `mp`, `allMp`, `taut`: M19. `spec`, `ltMono`, `groundEq`, `groundLt`: M17b, M19. `erasure`, `base`: M19, M20. `diag`: M18. `uniform`: M20. Each field is stated in Foundation syntax through the graph translation (D5), as M20 will instantiate it; the mapping is also the module docstring of `Claims/Calculus.lean`.
- *The freeze.* `Claims/Lob.lean` (with the box `boxDiv` at any divisor), `Claims/Calculus.lean` and `Claims/Phase3.lean` are frozen and hashed in `scripts/frozen.sha256`. The project owner reviewed and approved them on 2026-12-06. Lemma 34 moved to the unfrozen `Claims/Compared.lean`: M16 writes the compared-calculus laws against its own proof and freezes them (decision 9).
- *The M6 review points, settled with the owner.* (1) Theorems 27 and 2(4) keep the contextual premise display (`ContextualPremise`) as their hypothesis. (2) Proposition 33 (`BoundedQuotation`) includes the literal-bound case. (3) Effectivity is stated once, as `DovetailPrinter`; every cutoff and generator of Phase 3 is the printer's output on a tail theorem, maximized with thresholds `T_h`.
- *Proofs.* `lengthRecursion` (17), `numeralBounds` and `thresholds` (`Lob/Length.lean`). `boundedQuotation` (Proposition 33, external parts: quotient and literal bounds, and exact quotation with `e_* = 340|⌜V⌝| + 2`) in `Lob/Quotation.lean`, from the decoding lemmas for the six node types in `Lob/Certs.lean`. `dovetailPrinter` (Appendix F.4) in `Lob/Dovetail.lean`: the search halts at stage `K + |p|` once `p` is a payload for the tail at `K`, and the instance words `tail(p, K, k)` certify `F(k̄)` for `k > K` with length `a + b ℓ(k)`. Substitution lemmas in `Lob/Syntax.lean`.

#### M14. Half-budget lifting and logarithmic certificates (L)
- **Covers:** Lemma 17 with the proof of Appendix B.2 and the tail generator. With Lemma 16 as a hypothesis: Theorem 18, Corollaries 19 and 20, Theorem 2(2). The dovetailing proof printer of Appendix F.4 as the source of effectivity.

**M14 results (2026-12-06).** All in `PriorityGames.Lob`, over `CertLaws`, sorry-free.
- `lemma17` (`HalfBudget.lean`, Appendix B.2 with divisor 8). The diagonal lemma gives `ψ(k) ↔ (□*_{⌊k/8⌋} ψ(k) → F(k))`. The scheme that applies the base word of `ψ → (□*_{⌊k/8⌋} ψ → F)` to the input and to its quotation gives `⊢ ∀k > K₁ (□*_{⌊k/8⌋} ψ(k) → □*_{⌊k/2⌋} F(k))` by `uniform`. With the premise and the fixed point this proves a tail of `ψ`; the instance word of that tail gives `⊢ ∀k > K₂ □*_{⌊k/8⌋} ψ(k)` by `uniform` again, hence a tail of `F` (`halfBudget_tail`). The certificates are the instance words of a payload for that tail (`tail_generator`).
- *Scans* (`Scan.lean`). The scan at budget `k` tries every printable word of length `1, …, k` (`mem_searchWords`); instance words are printable; the first accepted word is a shortest accepted word (`search_length_le`); a query at the ladder is longer than `ℓ(k)`, since it holds the numeral `k̄` (`ell_lt_name_ladder`).
- *Coordination* (`Coordinate.lean`). Against the print of a root `node(k, a_i, leaf a_i, V)` whose fallback leaves come after position `i`, the ladder commits to `a_i` once its joint scan succeeds (`ladderMap_print`), and the encounter coordinates once the root scan succeeds too (`coordinates_print`). A ladder print in another order of the menu returns its first action against a ladder print (`returnSet_ladder_perm`).
- *The theorems* (`Logarithmic.lean`). From the premise (8), Lemma 17's tail for `P = X ∧ Y` and propositional logic give tails of `J_a(x_k)` and of `X(k) = Y_a(τx_k)`, whose instance words are the two certificates, beyond `T_1(A, B)` tried by the scans (`premise_words`). `theorem18`; `corollary19` with `c = 1`, `C = A + B` (above: the shortest-word lemma; below: `|w| ≥ 2|J| + 2` and `|J| > ℓ(k)`); `theorem2_2`, with a common cutoff over a finite list; `corollary20`, with one cutoff over all pairs of permutations of the menu.

#### M15. Contextual installation (L)
- **Covers:** Lemma 26 at interface level. With Lemma 25 as a hypothesis: Theorem 27 with the words `dadb@p` and `pdsdb@p` and the cutoff `K_A`. The sections of Section 9.3 and the absence of a uniform closed section. Proposition 29. Theorem 2(4).

**M15 results (2026-12-06).** All in `PriorityGames.Lob`, over `CertLaws`, sorry-free.
- *The recognizer* (`Contextual.lean`). The parser accepts a guard only with an identifier from the menu, so every text accepted by `g_i(k, ·)` is a complete canonical print of `node(k, a_i, leaf a_i, V)` (`printed_of_good`), and a recognized opponent is accepted (`good_opponent`).
- `lemma26` (Lemma 26, interface level). The converse is `elaborate_at`. Erasure: each instruction step (specialization at a name or numeral, discharge of a true ground comparison, the left conjunct) maps closed theorems to closed theorems (`contextual_erasure`).
- `theorem27` and `theorem2_4`. From the contextual premise of priority `i`, Lemma 17 and base encoding give a closed word `p_i` of end `∀k (K̄_i < k → F_i(k))`. The words `dadb@p_i` and `pdsdb@p_i` elaborate to `J_{a_i}(s_k, t)` at `(s_k, t)` and to `Y_{a_i}(t, s_k)` at `(t, s_k)` for every `k > K_i` and accepted `t`, using `β(s_k) = β(t) = k` (`contextual_words`). `K_A` is the largest `K_i`, raised so that the words fit the budget; coordination follows by `coordinates_print`. For `r ≥ 2` the combs at priority 1 are accepted and pairwise distinct, so the nondefault partners at each `k > K_A` are infinitely many. Theorem 2(4) follows, since recognized opponents are accepted.
- *Sections* (`Sections.lean`). `noUniformClosedSection`: the closed checker ignores the frame and the return formula mentions the partner slot (by (14), `frees_one`), so closed certificates of length at most `k` for the joint queries against all combs would inject the infinitely many combs into the finitely many words of length at most `k`. `proposition29`: clause 1 by `elaborate_at`; clause 2 by contextual erasure and base encoding, with the grade map `ρ(n)` the largest chosen closed length over contextual words of length at most `n`; clause 3 as for Section 9.3, applied to the fixed word `dadb@p_i` of Theorem 27. The manuscript argues clause 3 from the comb lower bound; the Lean proof counts words instead, which needs only that `R_loc` mentions the partner slot (`CertLaws.wf`).
- The fifteen theorems of M13–M15 are tagged `@[headline]`, so CI prints their axioms: at most `propext`, `Classical.choice` and `Quot.sound`.

#### M16. Compared calculus and the padded checker (M) → G2
- **Covers:** the laws of the compared calculus, written against M16's own proof and frozen before it starts (decision 9, revised 2026-12-06; draft in [`Claims/Compared.lean`](PriorityGames/Statements/Claims/Compared.lean)). Lemma 34, including the literal division proof printer and the polynomial tail estimate. Appendix C, padded-checker paragraph: the padded checker is conservative, has linear exact quotation, and fails both logarithmic specialization and the lifting conclusion. The quantitative remarks of Appendix F.4.
- **Done when:** Theorem 2 is assembled for an arbitrary `Installation` from named interface hypotheses, with Lemmas 16 and 25 listed explicitly among them.

**M16 results (2026-12-07).** Gate G2 reached. Statements reviewed and approved by the project owner and frozen before their proofs; proofs in `PriorityGames.Lob`, sorry-free.
- *The compared calculus* ([`Claims/Compared.lean`](PriorityGames/Statements/Claims/Compared.lean)). A compared calculus `S` has its own proofs `prf n F`, its formula `Bew_S`, and the constants `e`, `c`, `C` of Critch's Properties 1–4 in the linear case. Compared schemes `CScheme` carry Critch's costs. Their constructors are fixed proofs, specialization at `k̄` (`spec`) or at `m̄` then `k̄` (`spec2`), the input and its inner box `C_φ(m̄, k̄)` (`nec`), modus ponens, the literal division proof of `m̄ = ⌊k̄/D̄⌋` and the comparison proof of `j̄ < k̄`. The last two are built from the fixed rules `divRules` and `cmpRules`. `ComparedLaws S` holds the logic, equality substitution, the fixed rules, the diagonal lemma and one uniform law, whose cutoffs come from the polynomial tail estimate. No law mentions the half-budget implication or its conclusion. `S_*` is not claimed to be an instance (owner decision).
- `lemma34` (`Closure.lean`). Set `D = 2e + 3`. The diagonal gives `ψ(k) ↔ (□^S_{⌊k/D⌋} ψ(k) → P(k))`. The first scheme applies `ψ → (□ψ → P)` to the input. It turns the inner box `C_ψ(m̄, k̄)` into `□^S_{⌊k/D⌋} ψ(k)` by equality substitution and the division proof. It costs `(1 + e) m + O((1 + ℓ(k))²)`, and `2(1 + e) < D`, so `uniform` gives `S ⊢ ∀k > K₁ (□^S_{⌊k/D⌋} ψ(k) → □^S_{⌊k/2⌋} P(k))`. The rest is Lemma 17's proof, with the comparison proof in place of the comparison node. The manuscript takes `D = 8` for its realization in `S_*`, where `e = 1`; a general linear expansion `e` needs `D > 2(1 + e)`.
- `divisionPrinter` (`Division.lean`, `division.py`). From accepted words for the rules, the printer certifies `⌊n/D⌋‾ = quot(n̄, D̄)` in `S_*` with at most `a (1 + ℓ(n))²` bytes. The prefix chain proves `E_{n mod D}(n̄, ⌊n/D⌋‾)` one binary digit at a time. While the quotient prefix is zero it uses the one-variable rule, since `A_0(0)` is not the numeral `0`.
- `polynomialTail` and `comparedThresholds` (`Polynomial.lean`). First, `h u ℓ(k)^t ≤ k` for `k ≥ 2^M`, with `M = max{2(t+1), h u 2^{2t+1}(t+1)!}`. Second, when `n D' < D`, beyond a scheme's cutoff its cost at grade `⌊k/D⌋` fits grade `⌊k/D'⌋`.
- `paddedChecker` (`Padded.lean`, Appendix C). An accepted padded word whose end `F` is a conjunction has at least `2^|⌜F⌝|` bytes. The four claims of Appendix C follow:
  - exact quotation stays linear for a verifier whose outer connective is not a conjunction;
  - specializing `(x = x) ∧ (0 = 0)` at `k̄` needs more than `k` bytes;
  - the closed box at half budget is empty for `(x ≠ x) ∧ (0 = 0)`;
  - `E_k = ∅` at every positive budget, because the joint query is a conjunction that holds the ladder's name.
- `literalExpansion` and `dummySlot` (`Literal.lean`, Appendix F.4). On a genuine template, literal quotation costs at most `e_φ m` bytes, uniformly in `k` and `m`, since `ℓ(k) ≤ |k̄| ≤ |w| ≤ m`. A dummy slot has an accepted instance; when the verifier reads its formula argument, no `e` works. One fixed word would then have to certify infinitely many distinct literal boxes within `e m` bytes.
- `theorem2` (`Theorem2.lean`, gate G2). Its hypotheses, named in `Claims/Main.lean`, are `CertLaws`, the standard-model readings of the closed and contextual installations, and Lemmas 16 and 25. From these it proves Theorem 2 for the data of any installation, in four parts:
  1. protection in both installations;
  2. coordination of each recognized template, with Corollary 19's word lengths, and a common cutoff for a finite collection;
  3. finite support, with unbounded comb cutoffs;
  4. one contextual cutoff.
- The eight theorems are tagged `@[headline]`. Blueprint: `\leanok` on Lemma 34; Theorem 2 waits for M23.

### Phase 4. Arithmetization toolkit

Design work for M17a can start during Phase 1 (stream D in section 6), since it is on the critical path.

#### M17a. Arithmetization trial run and representation decision (M)
- **Covers:** a one-week trial of the candidate approaches on two real targets: the budget reader `β` and the tree recognizer `good` of Section 9.1. Candidates: a small first-order language with a generic compiler to graphs; a metaprogram over ordinary Lean definitions; hand-written Σ1 definitions in the style of Foundation.
- **Done when:** decision 2 (section 9) is settled and logged; M17b to M22d are re-sized; the statements of the Phase 5 theorems are written and frozen.

**M17a results (2026-12-07).** Decision 2 settled, Phases 4 and 5 re-sized, and the Phase 5 statements frozen in [`Claims/Phase5.lean`](PriorityGames/Statements/Claims/Phase5.lean) after review by the project owner. The trial is kept in [`Arith/Trial/`](PriorityGames/Arith/Trial/).
- *Target.* The trial covered the word layer that `β` and `good` share: words as numbers (`wordnum`), their length and concatenation, the decimal printer and the decimal reader. In every model of IΣ₁ the round trip `rdec (dec n) = n + 1` holds, and at ℕ each function agrees with its executable definition in `Statements`. The parsers of `β` and `good` above this layer were not trialled; the costs below extrapolate from it.
- *Hand-written Σ₁ definitions* ([`Trial/HandWritten.lean`](PriorityGames/Arith/Trial/HandWritten.lean), 790 lines). Eleven functions in the style of Foundation, each with a defining formula and its proof:
  - definability, about 190 lines;
  - the round trip inside the model, about 107;
  - a bridge from Foundation's instances at ℕ to Lean's, written once, about 78;
  - agreement with `Statements`, about 213.

  Internal reasoning costs about five times the proof of the same fact in ℕ.
- *A small first-order language with a generic compiler* ([`Trial/Compiler.lean`](PriorityGames/Arith/Trial/Compiler.lean)). Programs `Fn k` are built from constants, variables, `+ · - / %`, `2^x`, `log₂`, a conditional, calls and primitive recursion. One generic theorem, `eval_defined`, shows that the compiled graph `Fn.graph` defines the program's value in every model of IΣ₁. The core is about 160 lines, written once. After it, graphs and definability cost nothing per function, and each program's equations are simp lemmas. The trial's arithmetic functions were rewritten as programs and proved equal to the hand-written ones.
- *A metaprogram over Lean definitions*, rejected without a trial. It would compile Lean's structural and well-founded recursion, and its graphs would be correct at ℕ only. The equations inside PA that M20b and M22 need would still have to be proved separately, so it saves nothing over the compiler.
- *Decision 2: a hybrid.* `CertLaws.uniform` (M20b) and Lemmas 16 and 25 (M22b, M22c) reason inside PA about the checker and the parsers. They need named functions on an arbitrary model with equation lemmas, as hand-written definitions provide. Graphs and definability are mechanical, and the compiler makes them free. So functions are programs of the compiled language wherever possible. Named model functions with equation lemmas carry the internal reasoning, and a transfer layer at ℕ connects them to the executable definitions.
- *A pitfall at ℕ.* Foundation's instances on ℕ are not Lean's. `≤` unfolds to `x = y ∨ x < y`, numerals go through a unary cast, and `/`, `%`, `-` are Foundation's own instances. The trial's bridge lemmas (`fle_nat`, `fofNat_nat`, `fdiv_nat`, `fmod_nat`, `fsub_nat`) rewrite them to Lean's, and `omega` must not see Foundation terms.
- *The Phase 5 statements.*
  - `GraphProvider gs`: the eight ground graphs are correct in ℕ (`GroundSpec`), have no template arguments, and lower to ordinary formulas of the right arity. PA proves each of them total and single-valued, and proves its true closed instances.
  - `ValueGraphUnique` and `Translation15`: PA proves that the value graph of a ground term is single-valued, and proves the translation identity (15), for every provider.
  - `ConcreteInstallation m d`: provability is PA's, the interface `CertLaws` holds, both principal installations have their standard-model readings, and Lemmas 16 and 25 hold. `ConcreteExists` asks for one at every installed menu.
  - `Theorem2PA`: the conclusions of the G2 theorem (`Claims/Main.lean`) for that installation.
  - Frozen later, each when its milestone starts: the PA-internal statements of M22a and M22d, and those of M24 and M25 (decision 9, revised).
- *One correction before the freeze* (section 10). Without the law `numerals`, (15) is false for some providers; it was added, with `ordinary`, and the owner approved the corrected file.
- *Re-sizing.* With the compiler, a ground graph costs a program and its agreement with the executable definition, so the graphs move to the milestones that build their functions:
  - M17b stays L: the toolkit, `GraphProvider`, (15), and the graphs of `cat`, `dec`, `len` and `quot`;
  - M18 stays L, with the graphs of `d` and `inst`;
  - M19 stays L;
  - M20 would pass L, so it is split into M20a (L: the checker, (16), erasure, the five-constructor variant and the padded mode) and M20b (L: Proposition 33 uniformly in PA);
  - M21 stays L, with the graphs of `β` and `good`, which complete the provider;
  - M22a to M22c stay L, and M22d stays M.

#### M17b. Definable functions with provable equations (L)
- **Covers:** Appendix F.1. Sequence coding and provably total functions with provable defining equations. The definitional extension by the eight ground symbols, the translation `F ↦ F°` and (15). A `GraphProvider` interface that Phase 5 implements, and that Phase 6 would implement if kept. The graphs of `cat`, `dec`, `len` and `quot` (re-sizing of M17a).
- **Done when:** `ValueGraphUnique` and `Translation15` (`Claims/Phase5.lean`) are proved, and the four graphs meet every provider law.

**M17b results (2026-12-07).** Both frozen statements are proved and tagged `@[headline]`, and four of the eight registry entries are built, in six files of [`Arith/`](PriorityGames/Arith/) (about 2,260 lines).
- *A semantic route.* Foundation's completeness and soundness give `paThm_of_sat` and `sat_of_paThm`: PA proves an ordinary surface sentence exactly when it holds in every model of PA. So (15) and `∃!v D_S(v)` are proved by reading surface formulas in an arbitrary model, with the ground symbols interpreted by any operations ([`Semantics.lean`](PriorityGames/Arith/Semantics.lean)). No PA derivation is built.
- *The definitional extension.* Let `M` be a model of PA. The totality law of a provider gives functions on `M` whose graphs are the registry entries. Then the value graph `D_S(v)` holds exactly at the value of `S`, and `F°` is equivalent to `F` ([`Graph.lean`](PriorityGames/Arith/Graph.lean)). Single-valuedness and the law `numerals`, added in M17a, make a ground term denote the numeral of its standard value ([`Extension.lean`](PriorityGames/Arith/Extension.lean)).
- *Registry entries from Σ₁ definitions* ([`OfFoundation.lean`](PriorityGames/Arith/OfFoundation.lean)). A Foundation formula of ℒₒᵣ converts to a surface formula, and the two agree in every model of PA⁻. Suppose a Σ₁ formula defines a function in every model of PA and a given function in ℕ. Then its entry meets every provider law (`entryLaws_graphOf`):
  - totality comes from the definition in each model;
  - the numeral law comes from Σ₁ upward absoluteness.

  `graphProvider_of` assembles a provider from eight such entries, and M21 completes it.
- *The four graphs* ([`Ground.lean`](PriorityGames/Arith/Ground.lean)). `cat`, `dec` and `len` use the hand-written word layer of the M17a trial (`wcat`, `dec`, `wlen`), and `quot` uses Foundation's division. So the word layer of `Trial/HandWritten.lean` is now production code. One bridge lemma is new: `wcat_nat`, which identifies `wcat` with `catCode` in ℕ.
- *Reuse.* Sequence coding and recursion are Foundation's, through the trial's word layer; M17b adds no coding of its own. `Arith` may not import `Lob`, so `Arith/Syntax.lean` restates the free-slot lemmas of `Lob/Syntax.lean`.
- *Blueprint.* An unnumbered Appendix B entry for `ValueGraphUnique` and (15) sits under the erasure proposition, with the four graphs.

#### M18. Internal syntax and diagonalization for the surface coding (L)
- **Covers:** codes of surface terms and formulas inside an arbitrary model of PA. Substitution, Horner numerals, `inst`, self-substitution `d`. A diagonal lemma with free parameters for this coding, with the ground calculation `d(h̄) = ⌜·⌝`. The graphs of `d` and `inst` (re-sizing of M17a).
- **Done when** (scope settled with the owner, 2026-12-07: the core and the internal equations):
  - registry entries `4` (`d`) and `5` (`inst`) meet every provider law;
  - the parameterized diagonal lemma is proved for PA over every graph provider, which gives the field `diag` of `CertLaws`;
  - in every model of IΣ₁, numeral codes satisfy their Horner recursion, and for each fixed formula `F` the instance equation holds: `inst(⌜F⌝, k)` is the concatenation of `F`'s fixed pieces with `numcode(k)`.

  M20b then starts with the internal facts it needs.

**M18 results (2026-12-07).** All three parts are done, in six new files of [`Arith/`](PriorityGames/Arith/) (about 2,190 lines) and five new constructors of the M17a compiler.
- *A reading machine* ([`Machine.lean`](PriorityGames/Arith/Machine.lean), [`MachineComplete.lean`](PriorityGames/Arith/MachineComplete.lean)). `instcode u k` parses the word coded by `u`, instantiates the outermost free slot by `k̄` and encodes the result. It is computed by a machine that reads the word once, left to right, with a state of a few numbers. Each step emits a fixed word, or the numeral at a free slot. The machine accepts exactly the encodings of formulas without template arguments, and its output is the encoding of the instance (`instcode_eq`). The reader needs one exact form: a word that reads as a formula is that formula's encoding (`readFormulaAll_eq_some_iff`, [`WireExact.lean`](PriorityGames/Arith/WireExact.lean)).
- *Programs* ([`Inst.lean`](PriorityGames/Arith/Inst.lean)). The step, the run over a word, the output pieces, acceptance, Horner numerals (`numcodeP`), `instP` and `dP` are programs of the M17a compiler, each proved equal to the machine in ℕ. The compiler gained Foundation's pairing and projections, and the concatenation and length of word codes (`Trial/Compiler.lean`).
- *The internal equations and the two entries* ([`InstModel.lean`](PriorityGames/Arith/InstModel.lean)). In every model of IΣ₁:
  - `numcodeM 0` is the code of the numeral `0̄`, and for `n > 0`, `numcodeM n` is `numcodeM (n/2)` wrapped by Horner's step for the bit `n % 2` (`numcodeM_zero`, `numcodeM_horner`);
  - for each fixed `F` without template arguments, `inst(⌜F⌝, k)` joins `F`'s fixed pieces with `numcodeM k` (`instM_formula`).

  In ℕ, `instP` is `instcode` and `dP` is `d` (`instP_nat`, `dP_nat`). So entries `4` and `5` meet every provider law (`dGraph_laws`, `instGraph_laws`), by `entryLaws_graphOf` of M17b.
- *The diagonal lemma* ([`Diag.lean`](PriorityGames/Arith/Diag.lean)). For `G(u, x₁, …, xₙ)` take `H(z, x⃗) = G(d(z), x⃗)`, `h = ⌜H⌝` and `ψ = H(h̄, x⃗)`. In ℕ, `d(h) = ⌜ψ⌝` (`instcode_diagH`). By the numeral law of the provider and the semantic route of M17b, `PA ⊢ ∀x⃗ (ψ ↔ G(⌜ψ⌝, x⃗))`, read through the provider's graphs, for every graph provider (`diagonal`, tagged `@[headline]`). The case `n = 1` is the field `diag` of `CertLaws` for any installation over PA whose registry is a graph provider (`certLaws_diag`).
- *Imports.* `Arith` now imports `Abstract/Reader.lean` and `Abstract/Semantics.lean`, by owner decision (section 3), and does not restate the reader.
- *Blueprint.* An unnumbered Appendix B entry for the diagonal lemma and the graphs of `d` and `inst` sits under the M17b entry.

#### M19. Bridge to Foundation's provability (L)
- **Covers:** equivalence of the line-list payload calculus with Foundation's PA derivability. The converse half of Proposition 32: every PA proof has a base encoding.
- **Notes:** this is the route by which uncharged derivations (`Λ`, `δ`, `π`, `Π`, the conjunction-exchange proof) are imported by existence.
- **Done when** (scope settled with the owner, 2026-12-07: the external bridge):
  - payloads and PA agree on the closed ordinary sentences, by soundness and its converse;
  - this gives the field `base` of `CertLaws`, and the logic fields `mp`, `allMp`, `taut`, `spec`, `ltMono`, `groundEq` and `groundLt`, for every installation over PA whose registry is a graph provider.

  The converse proved inside an arbitrary model of PA, the core of decision 6, moves to M24. It needs M20a's arithmetized payload predicate anyway, and M24 goes back from M to L.

**M19 results (2026-12-07).** Both directions are done, in nine new files of [`Arith/`](PriorityGames/Arith/) (about 3,470 lines). `Arith` now imports `Lob/Syntax.lean` and `Lob/Certs.lean`, by owner decision (section 3).
- *The logic fields* ([`Logic.lean`](PriorityGames/Arith/Logic.lean), [`Vars.lean`](PriorityGames/Arith/Vars.lean)). By the semantic route of M17b, PA proves an ordinary sentence exactly when it holds in every model of PA, and in such a model the graph translation means the formula with the ground symbols read through the registry. So `mp`, `allMp`, `taut`, `spec`, `ltMono`, `groundEq` and `groundLt` hold for every installation over PA whose registry is a graph provider (`thm_mp` to `thm_groundLt`). The graph translation and the lowering keep every free variable (`scope_le_tr`, `scope_le_lower`).
- *Soundness* ([`Hilbert.lean`](PriorityGames/Arith/Hilbert.lean)). `HProv` is the payload calculus as an inductive predicate: instances of the fourteen schemes, modus ponens and generalization. Every accepted payload ends in an `HProv` formula, every `HProv` formula holds in every model of PA, and so PA proves the closed end of an accepted payload (`paThm_of_payload`).
- *Encoding* ([`Encode.lean`](PriorityGames/Arith/Encode.lean)). Conversely, every `HProv` formula is the end of an accepted payload, written line by line (`payload_of_hprov`).
- *Propositional and first-order toolkit* ([`Kalmar.lean`](PriorityGames/Arith/Kalmar.lean), [`Equality.lean`](PriorityGames/Arith/Equality.lean)). Kalmár's lemma makes every tautology of the `→`, `⊥` fragment derivable (`hprov_of_taut`). Then come the quantifier rules at fresh variables, symmetry, transitivity and congruence of equality, and a replacement theorem: a formula is derivable exactly when its normal form, with `S t` written `t + S0`, is (`hprov_normF_iff`).
- *Translation* ([`Translate.lean`](PriorityGames/Arith/Translate.lean)). Foundation's formulas of `ℒₒᵣ` translate into the ordinary surface signature, with `1` as `S0` and `x < y` as `¬∀z ¬(x + (z + S0) = y)` (`tr2`). The translation commutes with Foundation's rewritings, read as surface substitutions (`tr2_rew`), and on the image of `toSemiformula` it is the normal form (`tr2_toSemiformula`).
- *Simulation* ([`Simulate.lean`](PriorityGames/Arith/Simulate.lean)). `SThy` is the theory of the sentences whose translations are derivable. A derivation in Foundation's sequent calculus from `SThy` becomes a derivation of the disjunction of its translated sequent, with fresh variables for the quantifier rules, so every theorem of `SThy` has a derivable translation (`hprov_of_sThy`).
- *Completeness* ([`Complete.lean`](PriorityGames/Arith/Complete.lean)).
  - `SThy` contains the equality axioms and the definition of `<` that the translation uses, whose translations are computed by `rfl`.
  - In a model of `SThy` every derivable formula holds. So induction holds on every ordinary formula, the axioms of PA⁻ follow, and since the translation means what it translates (`sat_tr2`), so does Foundation's induction scheme. So every model of `SThy` is a model of PA.
  - By Foundation's completeness theorem, a theorem of PA is a theorem of `SThy`, and so its translation is derivable (`hprov_of_paProv`).
  - Hence payloads and PA agree on the ordinary sentences (`payload_iff_paThm`, tagged `@[headline]`). For every installation over PA this gives the field `base` (`thm_base`), with no graph provider needed.
- *Blueprint.* Proposition 32 now names `payload_iff_paThm`. It has no `\leanok` yet: the expansion of certificates is M20a.

### Phase 5. Concrete installation

M20 was split into M20a and M20b in M17a (owner decision, 2026-12-07): together they were past L. When M20a started, it was split again into M20a and M20c (owner decision, 2026-12-07). Decision 2 asks for the whole checker `checkC` as programs of the compiler, because M20b and the M22 group reason about it inside PA. That is about three times the size of M19. When M20b started, three reviews put Proposition 33 inside PA at about 7–11k lines, so it was split into M20b, M20d and M20e (owner decision, 2026-12-08).

#### M20a. Syntax layer of the checker (L)
- **Covers:** the syntax functions the checker calls, as programs of the M17a compiler, each with its value in ℕ:
  - the wire fields: `chunk`, `numField`, `hexField` and `decodeWord`;
  - the readers `readTermAll`, `readFormulaAll` and `readSynAll`, with payload declarations and template arguments;
  - the substitution family, as one generic transducer for `Formula.bind`: `shift`, `plug`, `subst`, `many`, `instantiate` and `general`;
  - `scope`, `frees`, `ordinary` and `numer`;
  - `lower`, and the graph translation `tr gs` for every fixed registry `gs`.
- **Done when:** each of these functions is computed in ℕ by a program, on the word codes of its arguments and result.
- **Dropped** (owner decision, 2026-12-07): the five-constructor variant (section 10).

**M20a results (2026-12-08).** Every function of the list is done, in eight new files of [`Arith/`](PriorityGames/Arith/) (about 4,780 lines). Each program `fooP` comes with a theorem `fooP_nat`: on the word codes of the arguments it evaluates to the word code of the result, and an optional result is coded by `0` for `none` and one more than the code of the value for `some`.
- *One scanner for the substitution family* ([`Scan.lean`](PriorityGames/Arith/Scan.lean), [`ScanComplete.lean`](PriorityGames/Arith/ScanComplete.lean), [`ScanProg.lean`](PriorityGames/Arith/ScanProg.lean)). The reading machine of M18 is generalized to template arguments. At each variable and template argument it emits a hole with the binder depth, and a caller renders the holes. When the rendering prints the replacements of `Formula.bind`, the output is the encoding of the bound formula (`fEnc_bind`). The scanner accepts exactly the encodings (`lang_of_accepts`), so the readers without declarations succeed exactly when it accepts (`readFormulaAll_iff`). It also keeps the flags `ordinary` and `noParam`.
- *The substitution family* ([`Subst.lean`](PriorityGames/Arith/Subst.lean)). `shift`, `subst`, `instantiate`, `general`, `many` and `plug` are the scanner with one rendering program each. The tests `scope ≤ s` and `frees` reduce to substitutions that leave a formula unchanged (`shift_eq_self_iff`, `subst_zero_eq_self_iff`), and `ordinary` and `noParam` are read off the flags.
- *Wire fields* ([`Wire.lean`](PriorityGames/Arith/Wire.lean)). `chunk`, `numField`, `hexField` and `decodeWord`, and `numer` by a bounded search: the code of a numeral bounds the numeral.
- *Readers* ([`ReadProg.lean`](PriorityGames/Arith/ReadProg.lean)). `readTermAll`, `readFormulaAll` and `readSynAll`, with payload declarations and template arguments. The readers recurse on fuel, so the program computes the table of all their values at one fuel from the table at the fuel below (`table_spec`); a declaration use plugs its arguments into the shifted body.
- *`lower` and `tr gs`* ([`LowerProg.lean`](PriorityGames/Arith/LowerProg.lean), [`TrProg.lean`](PriorityGames/Arith/TrProg.lean)). One table over the positions of the word holds, for each term or formula starting there, its end and an attribute computed from its children's (`attr_table`). For `lower` the attribute of a formula is the code of its lowering (`lowerP_nat`). For `tr gs` the attribute of a term is the code of its value graph: for each tag, a fixed core, or an entry of the registry, which comes in as an input, instantiated by `many`. The attribute of a formula is the code of its graph translation (`trP_nat`).
- *Blueprint.* Proposition 32 now lists M20c, which expands certificates to PA derivations, instead of M20a.

#### M20c. Closed checker installed (L)
- **Covers:** the payload calculus `payload` and the certificate checker `cert`, `decode` and `checkC` as programs, for both values of the padding flag. The verifier `V` by diagonalization, with the verifier fixed point (16) in ℕ (`VerifierSpec`) and in PA, for the closed mode and for the padded mode with its own verifier. Proposition 32 as erasure to a PA derivation (`CertLaws.erasure`), and the verifier part of `CertLaws.wf`.
- **Done when:** for every graph provider `gs`, `VerifierSpec false gs V` and `VerifierSpec true gs V†` hold, and every installation over PA with verifier `V` and registry `gs` satisfies `CertLaws.erasure`.

**M20c results (2026-12-08).** Everything in the list is done, in three new files of [`Arith/`](PriorityGames/Arith/) (about 3,050 lines). [`Diag.lean`](PriorityGames/Arith/Diag.lean) now states the fixed point in every model of PA (`sat_fixpt`) and in PA (`fixpt_paThm`).
- *The payload calculus* ([`PayloadProg.lean`](PriorityGames/Arith/PayloadProg.lean)). `payload` is a program: `payloadP_nat` computes it on the codes of the payload and of its end.
- *The certificate checker* ([`CertProg.lean`](PriorityGames/Arith/CertProg.lean)). `cert` recurses on fuel, so the program tabulates it, as the readers do. The entry at a position after `f` rounds is the node there at fuel `f`, and one constructor per node kind builds it from the entries of its children (`tabC_nat`). `decodeCP_nat` and `checkCP_nat` give `decode` and `checkC` on codes, for both values of the padding flag.
- *The verifier* ([`Verifier.lean`](PriorityGames/Arith/Verifier.lean)). `verifier pad gs` is the fixed point of the graph of the checker program `checkCP pad (gsCode gs)`, read as a surface formula: `V` for the closed mode and `V†` for the padded mode. (16) holds in ℕ for every registry (`verifierSpec_closed`, `verifierSpec_padded`) and in PA over every graph provider (`verifier_paThm`). The verifier part of `CertLaws.wf` is `certLaws_wf_vf`.
- *Erasure* (Proposition 32). In every model of PA the end of an accepted closed node is true, by induction on the certificate (`certM_true`). A payload node is true by soundness of the payload calculus. A quotation node is true since `V` holds at the casts of every pair the checker accepts: the graph of the checker is Σ₁, so it goes up from ℕ. The comparison and bounded quotation nodes are true since a term denotes the cast of its value. Completeness gives `decode_paThm`, and `certLaws_erasure` is the field for every installation over PA with verifier `V` and a graph provider as registry.
- *A pitfall for M20b and M21.* The encoding of `V` contains the whole graph of the checker. A definitional check that meets `⌜V⌝` with a term that only reduces to it makes the elaborator, or the kernel, compute that encoding, and the build runs out of memory. So the verifier is irreducible (`verifier_def` unfolds it), the facts about the checker formula are proved at an arbitrary code (`holds_verG`, `sat_verG`), and the erasure induction is stated for any verifier formula with the properties it needs (`VerifierSat`). `@[irreducible]` does not bind the kernel. Rewrites with `rfl` lemmas count as definitional checks, so normalize until `⌜V⌝` occurs only syntactically, or keep it behind a variable.
- *Blueprint.* Proposition 32 now has `\leanok`, with `decode_paThm` and `certLaws_erasure`. Appendix B gains the verifier fixed point (16).

#### M20b. Checker foundations in PA (L)
- **Covers:**
  - words, numerals, stacks and tables in an arbitrary model of IΣ₁: concatenation and bytes, the numeral code by Horner's rule with its length bounds, `numer`, and the table equation;
  - the wire fields in a model: slices, separators and hexadecimal fields at any position of any word, and a program `xfieldP` that prints the field `X(b)`;
  - the verifier in a model of PA at any values: `V(x, y)` holds exactly when the checker program accepts `(⌜V⌝, x, y)`. `ConcreteOps`: registry entries `2`, `3` and `5` are the graphs of length, division and instantiation, so `len`, `quot` and `inst` mean these in every model;
  - the syntactic facts about schemes that the internal proof needs: well-formed ends, and the end of a specialization node;
  - **the checker change** (owner decision, 2026-12-08). Every test of the checker on a word that may contain the budget numeral goes through the instance machine of M18: its acceptance test for `rfa`, `inst(F, 0̄) = F` for closedness, and `inst` equations at the specialization and bounded quotation nodes. This changes the verifier `V` of M20c but not its statements, and re-proves M20c's ℕ lemmas for the changed programs;
  - a transport spike: the transport inside a model of PA of the entry of one node kind into a larger word, to size M20e.
- **Done when:** the foundations are proved, the checker change passes CI with every M20c theorem unchanged, and the transport of the modus ponens node is proved inside a model of PA.

**M20b results (2026-12-08).** Everything in the list is done. The work is in seven new files of [`Arith/`](PriorityGames/Arith/) and one of [`Lob/`](PriorityGames/Lob/) (about 1,770 lines), plus a change to [`CertProg.lean`](PriorityGames/Arith/CertProg.lean) (about 240 lines net).
- *Words, numerals and tables* ([`WordModel.lean`](PriorityGames/Arith/WordModel.lean), [`NumeralModel.lean`](PriorityGames/Arith/NumeralModel.lean), [`TableModel.lean`](PriorityGames/Arith/TableModel.lean)). In every model of IΣ₁, words form a monoid under concatenation: lengths add up, and bytes are read from either part. The code of the numeral `n̄` is a word of between `6‖n‖ + 1` and `7‖n‖ + 1` bytes, and `numer` finds the largest `j` with that code. The table equation (`nthM_tableM_succ`) computes each entry from the table one round earlier.
- *Wire fields* ([`WireModel.lean`](PriorityGames/Arith/WireModel.lean), [`HexProg.lean`](PriorityGames/Arith/HexProg.lean)). These hold at nonstandard positions of nonstandard words. `sliceP` cuts a word back out of a larger word that holds it at some position (`HasAt`). `sepP` finds the first separator, and a hexadecimal field reads back its bytes (`hexFieldM_hasAt`). The new program `xfieldP` prints the field `X(b)` (`xfieldP_nat`).
- *The verifier in a model* ([`VerifierModel.lean`](PriorityGames/Arith/VerifierModel.lean)). In every model of PA and at every value, `V(x, y)` holds exactly when the checker program accepts `(⌜V⌝, x, y)` (`sat_verifier_iff`). The code of `V` stays a symbolic cast. Under `ConcreteOps`, `len`, `quot` and `inst` mean length, division and instantiation (`provOps_len`, `provOps_quot`, `provOps_inst`).
- *Schemes* ([`Lob/Schemes.lean`](PriorityGames/Lob/Schemes.lean)). The ends of well-typed schemes are well formed (`typed_wf`), and `spec_end` gives the end of a specialization node.
- *The checker change* ([`CertProg.lean`](PriorityGames/Arith/CertProg.lean)). `rfa` is now the acceptance test of the instance machine of M18 (`accepts_encode`), and closedness is `inst(F, 0̄) = F` (`closedP`). When its term is a numeral, the specialization node instantiates its body with `inst`. The bounded quotation node computes, with `inst`, both the end its child must have and its own end (`b52End`). `rta` reads a numeral directly. `rta_nat`, `rfa_nat`, `stepC_nat`, `tabC_nat`, `decodeCP_nat` and `checkCP_nat` keep their statements, so every theorem of M20c holds unchanged for the changed verifier.
- *The transport spike* ([`TransportModel.lean`](PriorityGames/Arith/TransportModel.lean)). Slices, chunks and hexadecimal fields inside a window read the same values in the larger word (`sliceM_shift`, `hexFieldM_shift`), and one round of the table is computed from the fields of the node (`stepCM_field`). The result holds in every model of IΣ₁: when the entries of its children move into a larger word, shifted by its position, the entry of a modus ponens node moves too (`mp_transport`). The spike is 322 lines: about 240 for the shift lemmas and the round equation, which every node kind shares, and about 80 for the node itself. The other five node kinds should follow the same pattern, since their tests read only field values and differences of positions, which the shift preserves.

#### M20d. Checker engine in PA (L)
- **Covers:** the instance machine of M18 run inside a model of PA on words that contain the budget numeral: one step at a nonstandard counter, concatenation, the numeral block by Horner's rule, and runs on instances of templates, by a template principle with two fillers and an ℕ blueprint. Also the node equations of the checker table for the node kinds that schemes print: word, input, bounded quotation, modus ponens, specialization and comparison.
- **Done when:** in every model of PA, the table entry of every node a scheme prints is computed from its fields and from the entries of its children.

**M20d results (2026-12-08).** Everything in the list is done, in four new files of [`Arith/`](PriorityGames/Arith/) (about 2,350 lines). The results hold in every model of IΣ₁; only `input_leaf_verifier` needs a model of PA.
- *The instance machine in a model* ([`RunModel.lean`](PriorityGames/Arith/RunModel.lean)). The machine of M18 runs from any state over the bytes of any word of the model (`runA`, `outA`). On a concatenation it runs the second part from the state the first part leaves (`runA_wcat`, `outA_wcat`), and on a standard word it is the cast of the run in ℕ (`runA_cast`, `outA_cast`). The code of a numeral, at any value, is a block: it lowers the term counter by one and is copied to the output unchanged (`isBlock_numcodeM`), by a Π₁ induction along Horner's rule.
- *Printed words* ([`PrintModel.lean`](PriorityGames/Arith/PrintModel.lean)). `fPrintM L n G` is the encoding of `G` with words of the model in the free slots that `L` assigns. Slots past the scope do not matter (`fPrintM_append_of_scope`), and specialization at the budget slot fills two slots with the same word (`fPrintM_instantiate_var0`). A printer expression of `Calculus.lean` evaluates in a model to a printed word (`printerM_formulaPrinter`), and at standard values to the cast of `Printer.eval` (`printerM_cast`).
- *The template principle* ([`TemplateModel.lean`](PriorityGames/Arith/TemplateModel.lean)). On a printed template whose slots hold blocks, the machine does what it does on the template in ℕ and fills the first open slot (`run_termM`, `run_formulaM`). So a printed formula passes the acceptance test (`acceptAtP_fPrintM`), its instance is the template with the numeral in its slot (`instM_fPrintM`), it is closed when its scope is at most one (`instM_fPrintM_closed`), and the body of a printed `∀H` instantiates to `H(x/x)` (`instM_specBody`).
- *The node equations* ([`NodeModel.lean`](PriorityGames/Arith/NodeModel.lean)). `atM G k` is the code of `G(k̄)` in a model. For each kind of node that schemes print, the entry after `f + 1` rounds, at any position of any word, is computed from the fields of the node and from the entries of its children after `f` rounds: modus ponens (`mp_node`), specialization at the budget numeral (`spec_node`), the comparison `j̄ < k̄` for `j < k` (`cmp_node`), and bounded quotation with the length bound `⌊k/D⌋` (`qhole_node`). At a standard numeral, `numer` is computed by absoluteness, so the injectivity of numeral codes is never needed. Each leaf has its entry in its own table: a standard certificate by the cast of its entry in ℕ (`word_leaf`), and a word the checker program accepts by the checker itself (`input_leaf`). In a model of PA, `input_leaf_verifier` reads the input leaf off the verifier, and the code of `V` stays symbolic.
- *Left to M20e.* The transport of the leaves into the printed word and fuel monotonicity, the length recursion and the thresholds inside PA, and the induction on schemes.
- *A pitfall for M20e.* `lake env lean` does not run the linters of the lakefile (`weak.linter.mathlibStandardSet`), but `lake build --wfail` does. A file that elaborates cleanly can still fail CI, for example on `show` where `change` is meant. Check new files with `lake build --wfail`.

#### M20e. Uniform bounded quotation in PA (L)
- **Covers:** Proposition 33 with its length bounds, uniformly in PA, as the law `CertLaws.uniform`: transport of entries of the checker table into larger words, the length recursion and the thresholds inside PA, and the assembly by induction on schemes.
- **Done when:** every installation over PA with verifier `V`, a graph provider as registry and `ConcreteOps` satisfies `CertLaws.uniform`. With M21, which completes `wf` and the provider, this discharges the M13 interface for `S_*`.

**M20e results (2026-12-08).** Everything in the list is done, in five new files of [`Arith/`](PriorityGames/Arith/) and additions to [`Lob/Schemes.lean`](PriorityGames/Lob/Schemes.lean) (about 1,460 lines, as the design review estimated). Only [`Uniform.lean`](PriorityGames/Arith/Uniform.lean) needs a model of PA; the rest holds in every model of IΣ₁.
- *Transport* ([`TableTransport.lean`](PriorityGames/Arith/TableTransport.lean)). A nonzero entry `(q, c)` at position `p` of the table of a word `u` has `p < q ≤ |u|`. It moves to the entry `(a + q, c)` at position `a + p` of any word that holds `u` at `a`, at any larger fuel (`tabM_transport`, `leaf_transport`). One lemma per constructor covers all six kinds of node, and a Π₁ induction on the rounds, with the extra rounds fixed, gives the whole table (`tabM_moves`). Fuel monotonicity is the case `W = u`, `a = 0` (`tabM_mono`).
- *Lengths* ([`LengthModel.lean`](PriorityGames/Arith/LengthModel.lean)). Inside a model: `‖k‖² ≤ k` for `k ≥ 64` (`length_sq_le`, from `(y + 7)² ≤ 2^(y + 6)` by Σ₁ induction); the thresholds `a + b‖k‖ ≤ ⌊k/h⌋` beyond `T_h(a, b)` (`thresholdM`); the grade step `x + m⌊k/D⌋ ≤ ⌊k/D'⌋` for `mD' < D` (`grade_step`); the length recursion (17) as an upper bound (`printerM_len`); and the length of a printed scheme beyond its cutoff (`schemeM_len`).
- *Node entries* ([`EntryModel.lean`](PriorityGames/Arith/EntryModel.lean)). A printed node word `u` at position `a` of any word has the entry `(a + |u|, G(k̄))` after `f + 1` rounds once `|u| ≤ f`, for modus ponens, specialization, comparison and bounded quotation nodes and for leaves (`entry_mp`, `entry_spec`, `entry_cmp`, `entry_qhole`, `entry_leaf`). Conversely to `input_leaf`, the checker program accepts a word with its root entry (`accept_of_entry`).
- *The induction on schemes* ([`SchemeModel.lean`](PriorityGames/Arith/SchemeModel.lean)). The printer of each constructor is its node word (`printerM_mp`, …), and by induction on the scheme its printed word has the entry of its end (`scheme_entry`). At the root the checker program accepts it, and beyond the cutoff its length is at most `⌊k/D'⌋` (`scheme_accept`).
- *Uniform acceptance in PA* ([`Uniform.lean`](PriorityGames/Arith/Uniform.lean)). The box `□*_{⌊x/D⌋} F(x)` holds in a model of PA exactly when the checker program accepts some word of length at most `⌊x/D⌋` with the end `F(x̄)` (`sat_boxDiv_iff`). So the tail of the internal statement is true in every model of PA (`uniform_model`), and completeness makes it a theorem of PA (`uniform_paThm`, tagged `@[headline]`). As in M20c the verifier stays generic (`VerifierIff`), so the code of `V` is never computed. The type of `certLaws_uniform` was checked to be the frozen field `CertLaws.uniform`.
- *Blueprint.* Proposition 33 now has `\leanok`, with `uniform_paThm` and `certLaws_uniform`. Lemma 17 now names M20e; it stays without `\leanok` until M21 completes the interface.
- *Handed to M21.* `certLaws_uniform` assumes `ConcreteOps`: registry entries 2, 3 and 5 are `lenGraph`, `quotGraph` and `instGraph`. These graphs carry their entry laws at exactly those indices, so the registry that M21 completes satisfies it by `rfl`. `ConcreteOps` is not a field of `ConcreteInstallation`, so the final assembly supplies it.
- *Checking single files.* `lake env lean` runs without the `[leanOptions]` of `lakefile.toml`. Passing them as flags (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false`) makes a check of one file report what `lake build --wfail` reports. This closes the pitfall noted in M20d.

#### M21. Return predicate installed: split into M21a–M21d
- **Covers:** the trace check arithmetized. The return predicate (14) for the closed, contextual and padded modes. Determinism of traces inside PA. The PA-internal half of Proposition 8. Lemma 26 for the concrete contextual checker. The graphs of `β` and `good`, which complete the graph provider (re-sizing of M17a). The completed registry has `lenGraph`, `quotGraph` and `instGraph` at entries 2, 3 and 5, so it satisfies `ConcreteOps`, which `certLaws_uniform` (M20e) assumes.
- **Split when it started** (decision 10, 2026-12-09). A design review of five reports put M21 at about 10.5k lines (range 7.4k–15k), more than twice the largest L so far (M20a, 4.8k). It splits into four parts, each at most L and each ending in theorems that CI checks. The design choices are decision 10: design B for traces, `dec` and `rdec` as compiler programs, goal codes through the instance machine of M18, and the constants of `R` as formula-level numerals.
- **Shared rules.** Never compute `⌜V⌝`, `⌜R⌝` or `gsCode gsC`: prove facts at a generic code and plug the concrete one in syntactically, and keep `retFormula` irreducible, as `verifier` is (section 5, M20c results). Every program is at most 3-ary in its calls, so wider inputs are packed with `pr`.

#### M21a. Graphs of `β` and `good`; registry completed (L)
- **Covers:** decimals as programs (`decP`, `rdecP`, `canonP`, identified with the hand-written `dec` and `rdec` in every model of IΣ₁); a text toolkit (byte classes, scans, occurrences, lines, `validtext`, identifiers, reserved words); the menu (`numbertag`, `aid`, `menugood`, `getmenu`, `validid`); the canonical line classifier and parser (`canonask`, `classify`, `headname`, `parseText`); the ladder print and `ladread` by extraction and reprint; `head` and `β`; the recognizer `good`; the completed registry.
- **Done when:** `betaP_nat` and `goodP_nat` hold, with the program lemmas they rest on (`ladreadP_nat`, `headP_nat`, `getmenuP_nat`, `parseTextP_nat`); the registry `gsC = [catGraph, decGraph, lenGraph, quotGraph, dGraph, instGraph, betaGraph, goodGraph]` satisfies `GroundSpec`, `@[headline] graphProvider_gsC : GraphProvider gsC` and `concreteOps_gsC : ConcreteOps gsC`; and in every model of PA the operations of the registry read as the model functions (`provOps_gsC_cat`, `_dec`, `_d`, `_beta`, `_good`). The blueprint note on Appendix B covers all eight graphs. No frozen statement changes.
- **Depends on:** M18 and M20c (done).
- **Estimate:** about 3.4k lines (range 2.4k–4.8k) in nine new Arith files. Pre-agreed contingency: if it grows past L, `good` and the registry move to an M21a2.

**M21a results (2026-12-10).** The canonical parser uses a table on classified rows. Each entry gives the end position for a parse at the level of that row, and the lookup checks the requested level. This table is shared with the literal parser. `betaP_nat` and `goodP_nat` prove agreement on all numeric inputs, including invalid word codes. The resulting `gsC` supplies `graphProvider_gsC`, `concreteOps_gsC` and the five model readings listed above. The targeted strict build and the axiom checks of the recognizers and registry pass locally.

#### M21b. Literal parser and source-level programs (L)
- **Covers:** the literal parser `parseRaw`, `treeview` and `ret` (`Guest/Literal.lean`); the compiled instruction list of a tree and its fetch; the register machine (`rmProgram`, `writeReg`); `rankword`; `name`; and the ground evaluator `teval` of the elaborator.
- **Done when:** `parseRawP_nat`, `treeviewP_nat`, `retP_nat`, `compileP_nat`, `rmProgramP_nat`, `rmInstrP_nat`, `writeRegP_nat`, `rankwordP_nat`, `nameP_nat` and `tevalP_nat` hold. These are the program names the M22a statement will cite.
- **Depends on:** M21a.
- **Estimate:** about 3.1k lines (range 2.3k–4.4k).

**M21b results (2026-12-10).** The literal parser classifies rows with an indentation stack and
passes them to the positional parser from M21a. `treeviewP` selects the canonical or literal parse,
and `retP` follows the menu-order filter on the resulting tree. The tree compiler and register
machine include the fetch equations `fetchP_nat` and `rmFetchP_nat`. The ground evaluator uses
a table over encoded term positions, with each entry storing the value and the end position.
All ten correctness theorems listed above hold in ℕ.

#### M21c. Trace check, the three return formulas, and the concrete installation (L)
- **Covers:** goal codes (`instTP`, `eventgoal`), the elaborator, the step function on configuration codes, the trace check by step count (design B), the return formulas for the closed, padded and contextual modes, and the concrete installation `dC`.
- **Done when:** `returns_iff_iterate`, `trCP_nat`, `@[headline] returnSpec` for the three modes, `ret_paThm`, `RetIff`, the run API in models (`iterM_add`, `iterM_halt`, `stepM` at `halt` and `sink`), `certLaws_dC`, `standardModel_closed`, `standardModel_contextual`, `concreteInstallation_of`, `lemma26_dC` and `exceptions_padded_dC` hold. Lemma 17 and Lemma 26 get `\leanok` in the blueprint. The coverage row of Appendix A records design B.
- **Depends on:** M21b.
- **Estimate:** about 2.7k lines (range 1.9k–3.9k).

**M21c results (2026-12-10).** The count iterator carries the Appendix D configuration tag and
a paired payload. It passes the immutable frame as part of the run data. The step-count
equivalence connects the program with the first-return trace of (13), which retains its list
representation. Each return fixed point inserts the verifier, registry and menu codes as
formula-level numerals. Reflexive equations make both source slots occur in the formula.
`dC` gives `CertLaws` and the standard-model equations. `concreteInstallation_of` takes Lemmas 16
and 25 as inputs from M22c and M22b. The padded mode has an empty exception set.

#### M21d. Proposition 8 and determinism inside PA (L)
- **Covers:** Proposition 8 (a) inside PA, `val ∘ name = id` with the source free, where `val` is the ground evaluator of the elaborator (M22b and M22c run the elaborator on `good(…, name t)`, M24 disquotes the joint template); determinism of traces inside PA (M24).
- **Done when:** `ret_functional_model`, `@[headline] ret_functional_paThm`, `tevalM_nameM`, `@[headline] literalRetraction_pa` and `name_paThm` hold, and Proposition 8 has `\leanok`. These are unfrozen `@[headline]` theorems in `Arith`, as `verifier_paThm` and `uniform_paThm` are (decision 10).
- **Depends on:** M21b for Proposition 8; M21c for determinism.
- **Estimate:** about 1.3k lines (range 0.9k–1.9k).
- **Not in M21:** Proposition 8 (b), the specialization clause inside PA (the name of the ladder print `s_k` is the instance `U(k̄)`, with `k` free), goes to M22a (decision 10). The readings of `cat`, `dec`, `β` and `good` as model functions that it needs come from M21a.

**M21d results (2026-12-10).** The value table reads numeral, decimal-printing and
concatenation blocks in every model of IΣ₁. A Π₁ invariant for the naming fold tracks the value
of the consumed source prefix. This gives `tevalM_nameM` for all source word codes.
`literalRetraction_pa` states the retraction using the program graphs in PA, and `name_paThm`
proves the computation of the name of each literal string. Proposition 8 has `\leanok`.
For return determinism, two accepting counts at one frame are comparable, and the halt
reached at the smaller count persists through the larger count. This gives `ret_functional_model` and
`ret_functional_paThm` for all three decoder modes.

Milestones M22a to M22d replace the original single M22. They share one rule: prove parser and scan lemmas once over an arbitrary model of PA and specialize to ℕ, so that Phase 2 facts are not re-proved internally.

#### M22a. Range identity with the budget free (L)
- **Covers:** equation (4), `Ret(t_k) = {a_i} ∪ supp(T)`, proved in PA with `k` free, including preservation of delimiters and leaf labels under budget substitution (Section 4.1). Also Proposition 8 (b) inside PA, with `k` free: the name of the ladder print `s_k` is the instance `U(k̄)`, and `U(k)` evaluated through the registry is `s_k` (decision 10, 2026-12-09). M22c uses it to match the goal code of the scan with the end of the box.

**M22a results (2026-12-11).** [`TemplateRange.lean`](PriorityGames/Arith/TemplateRange.lean)
proves `opponentRange_pa` for the installed return-range program. The model proof preserves the
printed delimiters, indentation and leaf labels, and the parser recovers the guard budget even
when its decimal print has nonstandard length. [`NameRun.lean`](PriorityGames/Arith/NameRun.lean)
proves `ladderName_pa`, and [`TemplatePA.lean`](PriorityGames/Arith/TemplatePA.lean) proves
`ladderValue_pa`. All three PA theorems quantify over the budget. The targeted strict builds
checked the three theorems against the statements frozen at the start of M22a.

#### M22b. Lemma 25 (L)
- **Covers:** uniform access to the two local calls: for all `k, t` with `g_i(k, t) = 1`, the ladder reaches its `a_i` call first and `t` reaches its root test, both at budget `k`. Uses the parser and address equations (18)–(19) internally.

**M22b results (2026-12-11).** [`GoodEntry.lean`](PriorityGames/Arith/GoodEntry.lean) proves that
the ladder reaches its first enabled call and the recognized source reaches its root test at
the same model budget. [`GoalQueryModel.lean`](PriorityGames/Arith/GoalQueryModel.lean) checks the
root's selected goal for any recognized model identifier.
[`ReadEntryModel.lean`](PriorityGames/Arith/ReadEntryModel.lean) verifies the installed
subexpression reader on model-sized names and formulas.
[`ContextualDecoder.lean`](PriorityGames/Arith/ContextualDecoder.lean) verifies specialization,
discharge and projection for the two contextual prefixes.
[`ContextualReturn.lean`](PriorityGames/Install/ContextualReturn.lean) uses the budget bounds and
the first accepting rank of each scan to construct the two counted returns. The strict target
build checked `lemma25_dC` at cutoff seven and `concreteExists` for every installed menu.

#### M22c. Lemma 16 (L)
- **Covers:** the uniform derivation (8), including the construction of the two return traces from accepting ranks of the scan (6) and the transition (20).
- **Depends on:** M22a, and M20e. Inside PA the right call receives the word `MP(spec(base(Λ), k̄), w)`, and its acceptance with its length bound is `CertLaws.uniform` (found in M20d, 2026-12-08).

**M22c results (2026-12-11).** The fixed PA implication supplies the base certificate for the
specialization and modus ponens scheme in [`BoundedTransform.lean`](PriorityGames/Lob/BoundedTransform.lean).
The strict target build checked its half-budget to full-budget projection and conjunction exchange.
[`ScanModel.lean`](PriorityGames/Arith/ScanModel.lean) verifies that a bounded accepted closed
certificate yields a first accepting scan in the installed interpreter.
[`OpponentReturn.lean`](PriorityGames/Install/OpponentReturn.lean) connects that result to the
ladder's joint call and the opponent's root call. Lean checks both return traces in every model of
PA and derives the frozen `Lemma16 (dC m) m` as `lemma16_dC`.

#### M22d. Common-first-choice membership (M)
- **Covers:** the membership computation for ladder pairs in Corollary 20 (both ladder prints parse as opaque and receive the whole menu), and the conjunction-exchange variant of (8).
- **Depends on:** M20e, for the word of the conjunction exchange, as in M22c (found in M20d, 2026-12-08).

**M22d results (2026-12-11).** The frozen [`LadderPairStatement.lean`](PriorityGames/Arith/LadderPairStatement.lean)
states the installed parser and range equations in PA and the premise for the exchange of the
two joint queries. `ladderOpaque_pa` and `ladderRange_pa` establish the parser and range equations.
[`LadderExchange.lean`](PriorityGames/Install/LadderExchange.lean) proves `ladderExchange_dC`.
The exchange scheme fits the reversed joint certificate within budget beyond its cutoff, and the
first-accepting-rank proof gives both interpreter traces in every model of PA.

#### M23. Unconditional theorems (M) → G3
- **Covers:** Theorem 2 in full. Theorems 18, 21, 22, 27. Corollaries 19, 20, 23. Propositions 29 and 31. The benchmark table of Section 7. The budget-one outcomes of Appendix D as theorems.

**M23 results (2026-12-11).** [`Install/Theorems.lean`](PriorityGames/Install/Theorems.lean)
proves the frozen `Theorem2PA` and the concrete forms of Theorems 18, 21, 22 and 27,
Corollaries 19, 20 and 23, and Proposition 29. The finite least-cutoff search tests the ladder's
selected action and agrees with `kmin` at a nondefault action by protection. Every fixed comb
has a least cutoff, and these cutoffs are unbounded.
[`LadderBounds.lean`](PriorityGames/Install/LadderBounds.lean) proves the logarithmic generator
and first-word bounds for paired ladders. [`Comparison.lean`](PriorityGames/Install/Comparison.lean)
computes the least output grade that covers a given input grade at a fixed frame and verifies
the same-end translation.
[`Benchmarks.lean`](PriorityGames/Install/Benchmarks.lean) proves all three rows of Section 7
and Proposition 31 for both concrete checkers. [`BudgetOne.lean`](PriorityGames/Install/BudgetOne.lean)
proves the Appendix D outcomes in both modes by bounding every trial word by one byte.
The local strict build, headline axiom audit, reference tests, frozen hashes, and blueprint
declaration check passed.

#### M24. Limits of internalization (L)
- **Covers:** Appendix C: for each fixed budget, PA proves protection (partial satisfaction at bounded depth). PA proves that protection at every budget implies consistency (`Con(S_*)`, decision 11; the plan said Con(PA)). Unprovability of uniform protection.
- **Notes:** the last step needs the second incompleteness theorem for the payload provability predicate. Either verify the derivability conditions for it or prove it PA-equivalent to Foundation's predicate (decision 6).
- **Added in M19** (owner decision, 2026-12-07): the converse half of M19 proved inside an arbitrary model of PA, on the arithmetized payload predicate of M20c (M20a before its split). M19 proved it externally (`payload_iff_paThm`), and its route can be reused: completeness for the theory of sentences with derivable translations, and a simulation of Foundation's sequent calculus. Moved to M24b on 2026-12-11 (decision 11).
- **Design (2026-12-11, decision 11).** `Con` is the consistency sentence of the installed calculus: no certificate of `⊥` in `S_*` (`certConsistency`), with the payload form `payloadConsistency` as a consequence inside PA. Its unprovability is Lemma 17 at `F := ⊥`, a second incompleteness theorem for the bounded certificate predicate, so neither the derivability conditions for the payload predicate nor Foundation's theorem is needed. The statements are in [`Install/ProtectionStatement.lean`](PriorityGames/Install/ProtectionStatement.lean), frozen on 2026-12-11 after `ProtectionTrue` was proved against them:
  - `ProtectionTrue`: the sentence `Prot_D` holds in ℕ, for both principal checkers.
  - `FixedProtection`: for each budget `j`, PA proves `∀t Prot_D(j̄, t)`.
  - `ProtectionConsistency`: on a menu with at least two actions, PA proves `Prot_D → Con(S_*)`.
  - `CertPayloadConsistency`: PA proves `Con(S_*) → Con` of the payload calculus.
  - `CertConsistencyUnprovable` and `ProtectionUnprovable`: PA proves neither `Con(S_*)` nor, on such a menu, `Prot_D`.

**M24 results (2026-12-11).** The six statements are proved and tagged `@[headline]`, in about
2,700 lines. The frozen file did not change.
- [`Install/ProtectionTrue.lean`](PriorityGames/Install/ProtectionTrue.lean): `protectionTrue`,
  from Theorem 2(1) and the return equation (14).
- [`Install/FixedProtection.lean`](PriorityGames/Install/FixedProtection.lean):
  `fixedProtection_provable`. The proof works in an arbitrary model of PA, against a partner word
  of the model that may be nonstandard. The budget is standard, so the ladder scans finitely many
  standard words ([`RunProg.iterM_ladder_standard`](PriorityGames/Arith/LadderRun.lean)). A
  decoded end is the print of a standard formula over valued slots and is true in the model
  ([`Arith/DecodeSound.lean`](PriorityGames/Arith/DecodeSound.lean)), and truth depends only on
  the code ([`sat_of_code_eq`](PriorityGames/Arith/ValueSlots.lean)). This replaces the
  manuscript's partial satisfaction predicate: truth is read off a standard formula outside the
  model, and the model only supplies the values of the terms. The argument is the same for the
  closed and for the contextual checker.
- [`Install/ProtectionConsistency.lean`](PriorityGames/Install/ProtectionConsistency.lean):
  `protectionConsistency`, `certConsistencyUnprovable` and `protectionUnprovable`. In a model with
  a certificate of `⊥`, the ladder returns its first action against the opaque source `RM:0`,
  which never returns ([`Arith/LoopModel.lean`](PriorityGames/Arith/LoopModel.lean)), so
  protection fails at some budget of the model. Unprovability of `Con(S_*)` is Lemma 17 at
  `F := ⊥` ([`boundedSecond`](PriorityGames/Lob/Consistency.lean)), with soundness of PA in ℕ
  for the consistency of the installation.
- [`Install/PayloadConsistency.lean`](PriorityGames/Install/PayloadConsistency.lean):
  `certPayloadConsistency`. A payload of the model for `⊥` is wrapped into a base node word,
  which the checker accepts ([`CertProg.accept_base`](PriorityGames/Arith/BaseNodeModel.lean)).
  The payload program rejects a code that is not a word, so the statement needed no change.
- Existing files changed: new lemmas in `Arith/ElabProg.lean` (the instructions of the contextual
  elaborator in a model, and an induction principle over a standard instruction word),
  `Arith/LadderRun.lean` (the ladder at a standard budget) and `Arith/ValueProg.lean`;
  `halt_of_count` in `Arith/ReturnFunctional.lean` and five definitions in `Arith/StepProg.lean`
  are no longer private.

The local strict build, the headline axiom audit (the six theorems use only `propext`,
`Classical.choice` and `Quot.sound`), the tests, the frozen hashes, the hygiene check and the
blueprint declaration check passed.

#### M24b. Foundation's consistency sentence (L, optional)
- **Covers:** PA proves that `certConsistency` implies Foundation's `𝗣𝗔.consistent`. With M24 this restates Appendix C for Foundation's sentence, and Foundation's `consistent_unprovable` gives a second proof of unprovability.
- **Notes:** the converse half of M19 inside an arbitrary model of PA: a simulation of Foundation's internal Tait calculus by payload proofs, estimated at 3,000 to 6,000 lines in the design review of 2026-12-11. No other milestone depends on it.

#### M25. Constructive companions (M to L)
- **Covers:** Corollary 28: Π2-conservativity of PA over HA by the negative and A-translations, then recursive selectors of the two traces. The Friedman-and-realizability extractor of Proposition 15 as a second proof.
- **Notes:** off the critical path. The optional `EffBridge` package can supply the realizability step if the effective-topos repository has a deep-embedded HA with soundness.

### Phase 6. Fidelity to the literal encoding (optional, pending decision 1)

#### M26. Compiler pipeline in Lean (L)
- **Covers:** Appendices H.3 and H.4: register code, value codes, the run formula, and formulas as shared acyclic descriptions with a verified length function.
- **Done when:** the Lean pipeline reproduces the eighteen published formula lengths as tests (and the description hash, if byte-identical serialization is practical).

Milestones M27a to M27c replace the original single M27 (Appendix F.2).

#### M27a. Compilation invariant (L)
- **Covers:** the invariant that each bound source variable holds its value in its assigned register, proved by expression, statement and loop induction; a terminating source evaluation gives a machine run with the same result.

#### M27b. Run formula characterizes machine runs (L)
- **Covers:** the run formula `U_f` holds exactly for the coded tableaux of machine runs; uniqueness of the reported value independently of the β-codes `A, B`.

#### M27c. PA termination of installed entries (L)
- **Covers:** PA-provable termination of every installed entry by the decreasing measures listed in Appendix F.2.
- **Done when (M27a–c together):** the compiler-generated graphs implement the `GraphProvider` interface of M17b.

#### M28. Linked names and numerical claims (M) → G4
- **Covers:** Appendix F.3: the registry, `V` and `R` by first-slot substitution, the five diagonal identities, the byte-count table, and the lower bound 4 + 4|R| = 8,092,472,809,264. Transfer of every Phase 5 theorem to the literal installation.

### Phase 7. Release

#### M29. Release audit (S)
- **Deliverables:** axiom report; completed coverage table; independent statement review; the manuscript notes of section 10 turned into a correction list; a tagged archive with build instructions.

---

## 6. Critical path, parallel work and scale

**Critical path to G3.** M0 → M17a → M17b → M18 → M20a → M20c → M21a → M21b → M21c and M22a → M22c → M23. M21c and M22a both need M21b and run side by side; M22c needs both. M4, M5 and M13 must also land before M20a starts. M20b, M20d and M20e run alongside M21 and the M22 group, after M20c, and M20e must land before M22c and M22d (all three are done, 2026-12-08); M22b and M22d run alongside M22a and M22c.

**Critical path to G4 (if Phase 6 is kept).** G3 → M26 → M27a → M27b → M27c → M28.

**Cost drivers.** The M22 group, then M20a, M20c and M20b, M20d and M20e. After M17a, M17b costs less than planned: the compiler makes graphs and definability free. If Phase 6 is kept, the M27 group is the largest block in the project. Everything before G2 is comparatively cheap and already yields a checkable result.

**Parallel workstreams once M5 is done.**

| Stream | Milestones | Depends on |
|---|---|---|
| A. Soundness and counting | M7 to M11, then M10b | M5 |
| B. Categorical | M12 | M5 |
| C. Abstract Löb | M13 to M16 | M5 |
| D. Arithmetization | M17a to M19 | M0 only; start M17a design during Phase 1 |
| E. Compiler port (optional) | M26 | M4 |

**Scale anchor.** Duclaux et al. use about 159,000 lines of Lean for the arithmetized part of their development (bounded Löb and agent outcomes on Foundation), out of about 202,000 in total (arXiv:2611.33193, Appendix C.2; measured in M0). The paper says LLM agents wrote most of it. Expect Phases 4 and 5 to be of the same order.

---

## 7. Coverage table

### Numbered items

| Item | Name | Milestone(s) |
|---|---|---|
| Definition 1 | Menu, source and budget | M2 |
| Theorem 2(1) | Protection | M10 |
| Theorem 2(2) | Closed coordination tails and word lengths | M14, M23 |
| Theorem 2(3) | Finite support, unbounded cutoffs | M11, M23 |
| Theorem 2(4) | Contextual uniform cutoff | M15, M23 |
| Definition 3 | Open game and forward maps | M12 |
| Definition 4 | Observed and literal play | M5 |
| Proposition 5 | Exposing an implementation | M12 |
| Proposition 6 | The encounter | M12 |
| Proposition 7 | Source inspection distinguishes equal plays | M7 |
| Proposition 8 | Literal retraction and specialization | M3 (`Q` on literal strings), M9, M21d (`val ∘ name = id` in PA), M22a (specialization in PA) |
| Definition 9 | Certificate for a goal | M9 |
| Lemma 10 | Change of source and budget | M9 |
| Proposition 11 | Leaf support | M7 |
| Proposition 12 | Soundness of the return-label wire | M7 |
| Proposition 13 | Conservative support as a monad morphism | M7 |
| Proposition 14 | Action adequacy | M8 |
| Proposition 15 | Protection as a map to the trace wire | M10, M10b, M25 |
| Lemma 16 | Positive branches | M22c |
| Lemma 17 | Closed half-budget lifting | M14, M20e, M21c |
| Theorem 18 | Logarithmic certificates | M14, M23 |
| Corollary 19 | Lengths of the first accepted words | M14, M23 |
| Corollary 20 | Common first choice | M14, M22d, M23 |
| Theorem 21 | Effective finite support | M11, M23 |
| Theorem 22 | Sharp order of quantifiers | M11, M23 |
| Corollary 23 | Computing the least cutoff | M11, M23 |
| Proposition 24 | Lower bound for printed combs | M11 |
| Lemma 25 | Uniform access to the two local calls | M22b |
| Lemma 26 | Conservative elaboration | M10, M15, M21c |
| Theorem 27 | One contextual cutoff | M15, M23 |
| Corollary 28 | Trace sections in HA | M25 |
| Proposition 29 | Comparison at a fixed endpoint | M15, M23 |
| Definition 30 | Designer game | M12 |
| Proposition 31 | Two designer incentives | M12, M23 |
| Proposition 32 | Erasure to ordinary arithmetic | M10, M19, M20c |
| Proposition 33 | Uniform bounded quotation | M13, M20e |
| Lemma 34 | Half-budget closure, compared calculus | M16 |
| Proposition 35 | Trace adequacy | M8 |

### Unnumbered claims

| Location | Claim | Milestone(s) |
|---|---|---|
| Section 1.2 | Zero-budget convention | M2 |
| Section 3 | Proof transformations and their grade maps; closed evidence `Γ ×_Sent Pr_n` | M9 |
| Section 4.1 | Range identity (4) with the budget free | M22a (`opponentRange_pa`) |
| Section 7 | Benchmark table (three rows) | M23 ([`benchmark_table`](PriorityGames/Install/Benchmarks.lean)) |
| Section 8 | Proportion bound; failing template at any budget | M11 |
| Section 9.3 | Contextual sections; no uniform closed section | M15 |
| Section 10 | Weak equilibrium; row best response at the defective profile | M12, M23 |
| Appendix A | First-return trace (13) and its step-count witness (design B). Return equation (14) for the three modes. | M5, M21c |
| Appendix B | Checker rules, payload format, example byte vectors | M4, M6 |
| Appendix B | Translation (15); verifier fixed point (16) | M17b, M20c |
| Appendix B.2 | Length recursion (17); thresholds `T_h` | M13 |
| Appendix C | Padded checker counterexample | M16, M20c |
| Appendix C | Protection provable at each fixed budget | M24 ([`fixedProtection_provable`](PriorityGames/Install/FixedProtection.lean)) |
| Appendix C | Protection at every budget implies consistency, and is unprovable | M24, for the consistency sentence of the installed calculus `S_*` ([`protectionConsistency`, `protectionUnprovable`](PriorityGames/Install/ProtectionConsistency.lean)); M24b (optional) for Foundation's sentence |
| Appendix D | Equations (18), (19), (20) | M3, M5 |
| Appendix D | Budget-one outcomes | M6, M23 ([`budget_one`](PriorityGames/Install/BudgetOne.lean)) |
| Appendix F.1 | Category of arithmetic maps | M17b |
| Appendix F.2 | Compiler, run formula, termination in PA | M26, M27a–c (optional) |
| Appendix F.3 | Linking, byte counts, numerical lower bound | M28 (optional) |
| Appendix F.4 | Quantitative rules; dovetailing printer | M14, M16 |
| Appendices G, H | Fixtures and reference implementation | M6, M26 |

---

## 8. Risks

| # | Risk | Mitigation |
|---|---|---|
| R1 | Volume of reasoning inside PA (the M22 group). | Keep it behind the M13 interface. Prove lemmas over an arbitrary model of PA. Settle automation in M17a before starting. |
| R2 | Foundation lacks a needed piece (parameterized diagonal lemma for a custom coding, HA with the A-translation, abstract second incompleteness, provable recursion equations), or no Foundation commit matches a usable Mathlib. | M0 audit and toolchain check before any dependent milestone is sized. Contribute upstream where the piece is general. M0 found: a usable commit exists; HA, the A-translation, Π2-conservativity and definitional extensions are absent; the rest exists for Foundation's own coding (section 5, M0 results). |
| R3 | Formula size. `R_D` is about 2 × 10¹² bytes in the literal installation. | Never unfold `V` or `R_D`; mark them irreducible and reason through (14) and (16). Represent literal formulas as shared descriptions with a verified length function. |
| R4 | Two provability predicates (payload calculus and Foundation's) must be related inside PA for M24. | Choose the route in M0 (decision 6). If costly, state the consequence of the second incompleteness theorem for the payload predicate directly. |
| R5 | Compiler verification (M27a–c) dominates the tail of the project. | Phase 6 is optional (decision 1). |
| R6 | Upstream churn in Mathlib and Foundation. | Pin commits; bump on a schedule, never mid-milestone. |
| R7 | Formalization uncovers statement errors. | Record every statement change in section 10; re-freeze after each change by regenerating `scripts/frozen.sha256` (section "How to update this file"). |
| R8 | The accompanying source archive is not available. | Obtain it in M0. Without it, M6 can only use the fixtures printed in Appendices G and H, and M26 and M28 cannot be checked against the published formula archive. Resolved in M0: the archive is in `manuscript/`, its data regenerated and checked against the manuscript's numbers. If the original archive turns up, compare its `link-receipt.json`. |
| R9 | Interface hypotheses in Phase 3 drift from what Phase 5 can provide, or quietly assume conclusions. | D5 (shared formula syntax), the M13 instantiation check, and freezing the Phase 3 statements only once the interface is checked (decision 9). |

---

## 9. Open decisions

| # | Decision | Recommendation | Status |
|---|---|---|---|
| 1 | Keep Phase 6 (literal compiler-generated formulas and the Appendix F.3 numbers)? | Make it optional and treat G3 as complete. If dropped, the manuscript should say the F.3 numbers are computed by the reference implementation, not formally verified. | Proposed; adopted provisionally in this plan |
| 2 | Automation for arithmetization: generic compiler from a small first-order language, a metaprogram over Lean definitions, or hand-written Σ1 definitions. | M17a trial: a hybrid. Functions are programs of a small first-order language whose generic compiler gives their Σ₁ graphs and definability. Named model functions with equation lemmas, as in hand-written definitions, carry the reasoning inside PA. A transfer layer at ℕ relates them to the executable definitions. The metaprogram is rejected (section 5, M17a results). | Adopted 2026-12-07 (M17a) |
| 3 | Depth of the categorical layer (M12): full Mathlib `CategoryTheory` objects, or plain structures with the same universal properties. | Plain structures first; upgrade only if needed. | Adopted in M6: the frozen statements use plain structures (`Claims/Games.lean`) |
| 4 | Reuse of existing developments: whether the Duclaux et al. code and Foundation's internal proof predicate can replace parts of M18 to M21. | M0 audit: neither replaces M18 to M21. The Duclaux et al. code has no licence and different pins, and its bounded Löb theorem is specific to the Prisoner's Dilemma: use it as a reference only. Foundation's internal proof predicate is a different calculus and coding with no length accounting: use it as a template. Reuse Foundation's coding-independent toolkit in M17b and M18. | Adopted 2026-12-05 (proposed in M0) |
| 5 | Scope of M25: soundness-based extraction only, or also the Friedman-and-realizability route and the effective-topos bridge. | Soundness-based extraction is already in M10; treat the rest as optional. | Open |
| 6 | Route for M24: derivability conditions for the payload predicate, or PA-provable equivalence with Foundation's predicate. | M0 audit: neither. Prove, in an arbitrary model of PA, that Foundation-provability of ⊥ gives a payload proof of 0=1. Then PA proves that payload consistency implies Foundation's `Con`, and Foundation's `consistent_unprovable` finishes the argument. This avoids D3 for the payload calculus, which is its largest cost. Its core is the converse half of M19 proved internally. M19 proved the converse externally, and the internal converse moved to M24 (owner decision, 2026-12-07). Revised 2026-12-11 with the owner (decision 11): M24 states `Con` for the installed calculus and proves its unprovability from Lemma 17, and the route through Foundation's sentence is the optional M24b. | Adopted 2026-12-05 (proposed in M0); revised 2026-12-07 (M19); revised 2026-12-11 (M24) |
| 7 | Formula language of the `Lob` package. | Foundation syntax (D5). | Adopted |
| 8 | Lean module system (`module`, `public import`) for project files. Mathlib and Foundation use it; plain files can import module files. | Plain files for now; revisit if build times or the API surface call for it. Mathlib's files declare themselves for the module system, so `lakefile.toml` sets `allowNonModules = true`; without it Lake warns on every plain file importing Mathlib, and `--wfail` fails. | Adopted in M1 |
| 9 | Where the Phase 3 statements are frozen. Their hypotheses are PA-internal laws of the certificate calculus, which M13 designs against M18 and M20. | Freeze each statement at the first point where its form is fixed, and before work on its proof starts: the Phase 2 statements at G1, the Phase 3 statements at M13 together with the interface (M6 hands over drafts parametric in `Laws : LobData → Prop`), the Phase 5 statements at M17a. Lemmas 16 and 25 enter through their premise displays. Revised 2026-12-06 with the owner: the laws of Lemma 34's compared calculus are written and frozen in M16, against the proof that uses them (`Claims/Compared.lean`); the other Phase 3 statements were frozen at M13. `Claims/Compared.lean` and the G2 statement `Claims/Main.lean` were frozen on 2026-12-07 with the owner's approval. Revised 2026-12-07 with the owner: M17a freezes the graph-provider laws, (15), the concrete installation and Theorem 2 over PA (`Claims/Phase5.lean`). The statements of M22a, M22d, M24 and M25 depend on the internal syntax of M18 and are frozen when each milestone starts. | Adopted 2026-12-05 (plan revised); revised 2026-12-06; M16 freeze 2026-12-07; revised and M17a freeze 2026-12-07 |
| 10 | The design of M21 (design review of 2026-12-09, five reports). (a) Split M21? (b) How is a return witnessed? (c) How do `dec` and `rdec` enter programs? (d) How are goal codes built? (e) How do the constants `⌜V⌝`, `gsCode gs` and the menu code enter `R`? (f) What is frozen: the definitions behind the frozen statements, and the new PA results? (g) Which milestone proves Proposition 8 (b) inside PA? (h) Option: move determinism in PA to M24. | (a) Four parts, M21a–M21d, each L, with the contingency M21a2. (b) Design B: a step count `n` with `(step I m x)^[n] .init = .halt a`; `halt` is absorbing, and `returns_iff_iterate` bridges to the list witness of (13). Determinism then follows in about 150 lines. (c) Two new compiler constructors, `Fn.dec` and `Fn.rdec`. (d) The instance machine of M18 with a closed-term filler (`instTP`), not the ℕ-only `finstP`/`fmanyP`, whose model theory does not exist. (e) Formula-level numerals, so that each mode has one closed program; never bake `⌜V⌝`. (f) Add `Statements/Interpreter/*`, `Statements/Guest/*`, `Statements/Surface/*`, `Statements/Bytes.lean`, `Words.lean` and `Menu.lean` to `scripts/frozen.sha256`; state the new PA results as unfrozen `@[headline]` theorems in `Arith`, as `verifier_paThm` and `uniform_paThm` are. (g) M22a, whose cover already includes budget substitution. (h) No recommendation. | Adopted 2026-12-09, on the owner's standing instruction of that night to proceed with the review's recommendations without waiting for answers, unless destructive; not chosen item by item by the owner. (a), (b), (d), (e), (f) and (g) follow the recommendation. (c) departs from it: `dec` and `rdec` are compiler programs (`Arith/DecProg.lean`), identified with the hand-written functions in every model of IΣ₁, so that `Compiler.lean` and the Arith files built on it are unchanged and need no rebuild on the 8 GB machine; the owner may still ask for the constructors. (h) is not taken: determinism stays in M21d. |
| 11 | The design of M24 (design review of 2026-12-11). (a) Which consistency sentence does `Prot_D → Con` use: that of the installed calculus, or Foundation's `𝗣𝗔.consistent` as decision 6 planned? (b) Split M24, at an estimated 4,500 to 6,000 lines without the Foundation link? (c) When are the statements frozen? | (a) The installed calculus. `certConsistency` says that no certificate of `⊥` exists in `S_*`, and `payloadConsistency` says the same of the payload calculus; PA proves the first implies the second. Unprovability follows from Lemma 17 at `F := ⊥`. The link to Foundation's sentence, with the internal converse of M19, becomes the optional M24b. (b) No split: one milestone, with one commit at the end. (c) The owner approved the statements as drafted in `Install/ProtectionStatement.lean`; the file is frozen once `ProtectionTrue` is proved against it, and returns to the owner only if that proof forces a definition to change. It did not. | Adopted 2026-12-11 with the owner (M24) |

---

## 10. Manuscript notes

Statement changes and errors found during formalization. Each entry: date, manuscript location, issue, resolution, Lean declaration.

- **2026-12-07, proof of Proposition 33 (Appendix B), the five-constructor version.** *Issue:* the manuscript remarks that the checker without exact quotation also works, with its own `V` and `R_D` closed in the same order, and that it has the same gameplay and length theorems with its own cutoffs. The frozen checker (`Surface/Checker.lean`) always has exact quotation, and no frozen statement mentions the variant. Formalizing it would need a second checker and a second pass through Phases 2 and 3. *Resolution:* not formalized, by decision of the project owner (2026-12-07). The main theorem uses the six-constructor checker and does not depend on the remark. No statement changed. *Lean:* none.
- **2026-12-07, Appendix B, translation (15); the graph-provider laws.** *Issue:* as first frozen in M17a, `GraphProvider` asked for graphs correct in ℕ, without template arguments, and total and single-valued in PA. Under these laws (15) is false. Take `G(x, y) := (Con(PA) ∧ y = f(x)) ∨ (¬Con(PA) ∧ y = f(x) + 1)` for a provably total `f`: it is correct in ℕ and PA proves it total, but in a model of `PA + ¬Con(PA)` it takes the value `f(n) + 1` at a numeral `n̄`. *Resolution:* the laws `numerals` (PA proves every true closed instance of each graph) and `ordinary` (each graph lowers to an ordinary formula of its arity) were added. The manuscript is unaffected: it states (15) for its own compiler-generated graphs, not for an arbitrary provider. Reviewed and approved by the project owner on 2026-12-07; `Claims/Phase5.lean` re-frozen and `scripts/frozen.sha256` regenerated. *Lean:* `PriorityGames.Claims.GraphProvider`, `PriorityGames.Claims.Translation15`.
- **2026-12-07, Appendix F.4 (quantitative rules), the literal-bound lifting proof in `S_*`.** *Issue:* the manuscript states that the literal-bound proof of Lemma 17 in `S_*` costs `2m + O((1 + ℓ(k))²)`. The direct proof, with the quotient instruction, costs `2m + a + b ℓ(k)`. *Resolution:* this cost is not formalized, by decision of the project owner (2026-12-07). Lemma 17 is proved by the direct construction (M14). The literal-bound route is proved in the compared calculus (Lemma 34). Its two parts in `S_*` are proved separately: the literal division proof (`DivisionPrinter`) and literal quotation on a genuine template (`LiteralExpansion`). No statement changed. *Lean:* `PriorityGames.Lob.lemma17`, `PriorityGames.Lob.lemma34`, `PriorityGames.Lob.divisionPrinter`, `PriorityGames.Lob.literalExpansion`.
- **2026-12-06, Proposition 6 (Section 3), the encounter.** *Issue:* the first clause, values in `Part(A)`, fails on a menu that is not installed: two distinct labels can share an action identifier (for example `C` and `act_1` both have identifier `1`), so a single return puts both labels in `e(x)`. The frozen statement had no menu hypothesis and was false (counterexample: menu `[C, act_1]`, a printed leaf returning `act_1`). *Resolution:* the hypothesis `Installed.menugood m = true` is added to the first clause only; the other two clauses are unchanged. Reviewed and approved by the project owner on 2026-12-06; `Claims/Phase2.lean` re-frozen and `scripts/frozen.sha256` regenerated. *Lean:* `PriorityGames.Claims.Encounter`.

---

## 11. Progress log

Newest first. One line per change of status, gate, or decision.

- **2026-12-11** M24 passes CI on commit [`ea5d917`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ea5d917): [run 48880674849](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48880674849). Every step ran, including the build with `--wfail`, the tests and the axiom audit.
- **2026-12-11** M24 done. The six frozen statements of `Install/ProtectionStatement.lean` are proved and tagged `@[headline]`: `protectionTrue`, `fixedProtection_provable`, `protectionConsistency`, `certPayloadConsistency`, `certConsistencyUnprovable` and `protectionUnprovable` (section 5, M24 results). The frozen file did not change. M24b, the link to Foundation's consistency sentence, stays optional.
- **2026-12-11** M24 started. Decision 11 adopted with the owner: `Con` is the consistency sentence of the installed calculus, the link to Foundation's sentence is the optional M24b (decision 6 revised), and M24 is not split. `protectionTrue` proves the protection sentence in ℕ for both principal checkers ([`Install/ProtectionTrue.lean`](PriorityGames/Install/ProtectionTrue.lean)), and the statements in `Install/ProtectionStatement.lean` are frozen.
- **2026-12-11** M23 passes CI on commit [`e195095`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/e195095): [run 48848446379](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48848446379). Every step ran, including the build with `--wfail`, the tests and the axiom audit.
- **2026-12-11** Clean-up before M24. The run on [`35a4018`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/35a4018) stopped at the hygiene step ([run 48805844004](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48805844004)), before the Lean build: `Install/TraceSectionStatement.lean`, an unfrozen statement draft for M25, was in the library folder but not in its root. It moved to `drafts/m25/`, beside the M24 drafts in `drafts/m24/`; no library builds the files under `drafts/`. The committed `Install/BudgetOne.lean` was rebuilt locally with `--wfail`. No frozen statement changed.
- **2026-12-11** M21a to M22d pass CI on commit [`a1794e0`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a1794e0): [run 48707961196](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48707961196).
- **2026-12-11** Gate G3 reached. The concrete installation supplies the hypotheses of the conditional main theorem and Lean proves the frozen `Theorem2PA`.
- **2026-12-11** M23 done. The concrete companion results include paired-ladder certificate lengths, the finite least-cutoff search, fixed-endpoint comparison, the Section 7 benchmark table, the designer incentives, and the Appendix D outcomes in both modes.
- **2026-12-11** M23 started, assembling the unconditional results from the concrete PA installation and the two scan lemmas proved in M22.
- **2026-12-11** M22b done. The strict target build checked `lemma25_dC` and `concreteExists`, completing M22.
- **2026-12-11** M22c done. The strict target build checked `lemma16_dC`, which proves the frozen premise (8) for the concrete closed installation.
- **2026-12-11** M22d done. Lean checked the parser opacity, whole-menu range, and bounded conjunction-exchange theorems against the frozen statements.
- **2026-12-11** M22d started. The PA statements were frozen in `Arith/LadderPairStatement.lean`.
- **2026-12-11** M22a done. The target builds checked the PA range, name, and value theorems at a free budget.
- **2026-12-11** M22c started. The projection and conjunction-exchange certificate schemes passed their target build.
- **2026-12-11** M22b started. Internal stack lengths, suffix tests and the model ladder reader passed their target builds.
- **2026-12-10** M22a started. The PA statements for the free-budget range and ladder specialization are frozen in `Arith/TemplateStatement.lean`.
- **2026-12-10** M21d done locally, completing M21. The naming retraction and return determinism hold in PA (section 5, M21d).
- **2026-12-10** M21c done locally. The count check gives the three return equations and the concrete PA installation (section 5, M21c).
- **2026-12-10** M21b done locally. The literal parser uses M21a’s positional parser over classified lines, and the source-level programs have their correctness theorems in ℕ (section 5, M21b).
- **2026-12-10** M21a done locally. The text, menu, canonical-parser and ladder programs give the last two ground graphs. The registry `gsC` satisfies `GraphProvider` and `ConcreteOps` (section 5, M21a).

- **2026-12-09** Definition files added to the frozen list (decision 10 (f)): `Statements/Interpreter/*`, `Statements/Guest/*`, `Statements/Surface/*`, `Statements/Bytes.lean`, `Words.lean` and `Menu.lean`. A change to `step`, `good`, `name`, `treeview` or `ladread` would silently change what the frozen statements mean. No file changed; only hashes were added.
- **2026-12-09** M21 started and split into M21a–M21d (decision 10). A design review put M21 at about 10.5k lines, past one L. Decision 10 was adopted on the owner's standing instruction to follow the review's recommendations overnight; the one departure is that `dec` and `rdec` are programs, not compiler constructors. Proposition 8 (b) inside PA goes to M22a. The critical path becomes M21a → M21b → M21c and M22a → M22c → M23.
- **2026-12-08** M20e passes CI on commit [`a47b073`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/a47b073): [run 48187216856](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48187216856).
- **2026-12-08** M20e done. PA proves uniform acceptance of certificate schemes (Proposition 33, PA-uniform form) for the verifier `V` over a graph provider with concrete ground symbols (`uniform_paThm`), and so the field `uniform` of `CertLaws` (`certLaws_uniform`), whose type was checked against the frozen field. About 1,460 lines in five new Arith files and `Lob/Schemes.lean`. `ConcreteOps` is handed to the registry of M21. No frozen statement changed.
- **2026-12-08** M20d passes CI on commit [`acd9e50`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/acd9e50): [run 48176525751](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48176525751).
- **2026-12-08** M20d done. In every model of IΣ₁ the instance machine of M18 runs on words that contain the code of a nonstandard numeral. Printed templates are accepted, closed and instantiated as in ℕ, and the table entry of every node a scheme prints is computed from its fields and from the entries of its children (section 5, M20d results). No frozen statement changed.
- **2026-12-08** M20e started. A design review sized it at about 1,450 lines in six files, so it stays one L milestone with no split.
- **2026-12-08** M20d started. The owner chose to finish M20d and M20e before M21. A review found that M21 needs neither of them, and that M22c and M22d need M20e: Lemma 16 and the conjunction exchange of Corollary 20 use uniform bounded quotation inside PA. Both entries now say so.
- **2026-12-08** M20b passes CI on commit [`7fbfa7f`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/7fbfa7f): [run 48127094297](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48127094297).
- **2026-12-08** M20b done. Words, numerals, tables and the wire fields hold in every model of IΣ₁. In every model of PA the verifier holds exactly when the checker program accepts, and `ConcreteOps` fixes `len`, `quot` and `inst`. The checker change runs every test on a word that may contain the budget numeral through the instance machine of M18: it changes `V`, but no statement of M20c. Inside every model, the entry of a modus ponens node moves into a larger word (section 5, M20b results). No frozen statement changed.
- **2026-12-08** M20b split with the owner into M20b (checker foundations in PA), M20d (checker engine in PA) and M20e (uniform bounded quotation in PA). Three reviews put Proposition 33 inside PA at about 7–11k lines. The coverage of Proposition 33 and Lemma 17 moves to M20e. The owner also approved a checker change in M20b: every test on a word that may contain the budget numeral goes through the instance machine of M18. It changes the verifier `V` of M20c, but not its statements.
- **2026-12-08** M20b started.
- **2026-12-08** M20c passes CI on commit [`bab78ec`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/bab78ec): [run 48091476396](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/48091476396).
- **2026-12-08** M20c done. The payload calculus and the certificate checker are compiler programs, correct in ℕ, for both values of the padding flag. The verifiers `V` and `V†` satisfy the verifier fixed point (16) in ℕ and in PA. Erasure (Proposition 32) discharges `CertLaws.erasure` and the verifier part of `CertLaws.wf` (section 5, M20c results). No frozen statement changed.
- **2026-12-08** M20c started.
- **2026-12-08** M20a passes CI on commit [`ff7ac04`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ff7ac04): [run 47973234567](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47973234567).
- **2026-12-08** M20a done. Every syntax function of the checker is a compiler program, correct in ℕ on word codes: the wire fields, `decodeWord`, `numer`, the readers with payload declarations and template arguments, the substitution family by one scanner, `scope`, `frees`, `ordinary`, `lower` and `tr gs` for every registry (section 5, M20a results). No frozen statement changed.
- **2026-12-07** M20a started. Decided with the owner: M20a is split into M20a, the syntax layer of the checker as programs, and the new M20c, which installs the checker, the verifier fixed point (16) and erasure (section 5, M20a). The critical path gains M20c. The five-constructor variant is not formalized (section 10).
- **2026-12-07** M19 passes CI on commit [`ce1fcce`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ce1fcce): [run 47940137175](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47940137175).
- **2026-12-07** M19 done. Payloads and PA agree on the ordinary sentences, by soundness and completeness of the payload calculus (`payload_iff_paThm`, tagged `@[headline]`). This gives the field `base` of `CertLaws` for every installation over PA, and the logic fields `mp`, `allMp`, `taut`, `spec`, `ltMono`, `groundEq` and `groundLt` for every installation over PA whose registry is a graph provider (section 5, M19 results). Decided with the owner: `Arith` may import `Lob` (section 3, `scripts/check_hygiene.py`). No frozen statement changed.
- **2026-12-07** M19 started. Decided with the owner: the scope is the external bridge (section 5, M19). The internal converse of decision 6 moves to M24, which goes back from M to L.

- **2026-12-07** M18 passes CI on commit [`6ab56c4`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/6ab56c4): [run 47904745582](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47904745582).
- **2026-12-07** M18 done. Entries `4` (`d`) and `5` (`inst`) meet every provider law. The parameterized diagonal lemma is proved for PA over every graph provider and tagged `@[headline]`; it gives the field `diag` of `CertLaws`. In every model of IΣ₁, numeral codes satisfy Horner's rule and `inst` satisfies the instance equation (section 5, M18 results). No frozen statement changed.
- **2026-12-07** M18 started. Decided with the owner: the scope is the core plus the internal equations (section 5, M18), and `Arith` may import `Abstract` (section 3, `scripts/check_hygiene.py`).
- **2026-12-07** M17b passes CI on commit [`ea770db`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/ea770db): [run 47877181314](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47877181314).
- **2026-12-07** M17b done. `ValueGraphUnique` and `Translation15` (`Claims/Phase5.lean`) are proved for every graph provider, through completeness of PA, and tagged `@[headline]`. The graphs of `cat`, `dec`, `len` and `quot` are correct in ℕ and meet every provider law (section 5, M17b results). No frozen statement changed.
- **2026-12-07** M17a passes CI on commit [`0dd2a85`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/0dd2a85): [run 47829945334](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47829945334).
- **2026-12-07** M17a done. Decision 2 adopted with the project owner: a hybrid of a generic compiler from a small first-order language and named model functions with equation lemmas, with a transfer layer at ℕ (trial in `Arith/Trial/`; section 5, M17a results). M17b to M22d re-sized with the owner: the ground graphs move to M17b, M18 and M21, and M20 is split into M20a and M20b. Decision 9 revised: the statements of M22a, M22d, M24 and M25 are frozen when each starts.
- **2026-12-07** Phase 5 statements frozen (`Claims/Phase5.lean`, decision 9), after review by the project owner: the graph-provider laws, `ValueGraphUnique`, `Translation15`, `ConcreteInstallation`, `ConcreteExists` and `Theorem2PA`. They were corrected and re-frozen the same day with the owner's approval: `GraphProvider` gained the laws `numerals` and `ordinary`, without which (15) is false (section 10). `scripts/check_hygiene.py` lets this one file of `Statements` import the module that defines `𝗣𝗔` (section 3).
- **2026-12-07** M16 passes CI on commit [`f406d9b`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/f406d9b): [run 47808620638](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47808620638).
- **2026-12-07** M16 done; gate G2 reached. The eight statements of M16 are proved and tagged `@[headline]`: Lemma 34, the literal division proof, the polynomial tail estimate, the compared cutoffs, the padded checker (Appendix C), the two remarks of Appendix F.4, and Theorem 2 for an arbitrary installation with Lemmas 16 and 25 as named hypotheses. Blueprint: `\leanok` on Lemma 34; Theorem 2 waits for M23 and gets its `\lean` names only. No frozen statement changed after the M16 freeze.
- **2026-12-07** M16 started. The project owner reviewed and approved the compared-calculus laws (`Claims/Compared.lean`) and the G2 statement of Theorem 2 (`Claims/Main.lean`). Both were then frozen before their proofs (decision 9; `scripts/frozen.sha256`). Decided with the owner: the Appendix F.4 scope is `LiteralExpansion`, `DummySlot`, `DivisionPrinter` and `PaddedChecker`, and the literal-bound lifting cost in `S_*` is recorded as not formalized (section 10).
- **2026-12-06** M13, M14 and M15 pass CI on commit [`aad4328`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/aad4328): [run 47699641135](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47699641135).
- **2026-12-06** M13, M14 and M15 done. The fifteen Phase 3 statements of M13–M15 are proved over `CertLaws` and tagged `@[headline]`: the length recursion, the numeral bounds, the thresholds, Proposition 33 (external parts), the dovetailing printer, Lemma 17, Theorem 18, Corollaries 19 and 20, Theorem 2(2), Lemma 26 (interface level), Theorem 27, Theorem 2(4), Section 9.3 and Proposition 29. Blueprint: `\leanok` on Proposition 29; the other items wait for M20, M21 or M23 and get their `\lean` names only. No frozen statement changed after the M13 freeze.
- **2026-12-06** M13 to M15 started. Phase 3 statements frozen at M13 with the interface `CertLaws`, reviewed and approved by the project owner (`Claims/Lob.lean`, `Claims/Calculus.lean`, `Claims/Phase3.lean`; `scripts/frozen.sha256`). Decided with the owner: `Lob` may import `Abstract` (section 3); Lemma 34's compared-calculus laws move to M16 (decision 9, revised); the three M6 review points are settled as recommended (section 5, M13 results).
- **2026-12-06** M10, M11 and M12 pass CI on commit [`89c9cee`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/89c9cee): [run 47683940341](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47683940341).
- **2026-12-06** M10, M11 and M12 done. The thirteen Phase 2 statements of M10–M12 are proved and tagged `@[headline]`: soundness of both checkers in ℕ, Theorem 2(1), Theorem 21, Theorem 22, Corollary 23, Proposition 24, the Section 8 counts, Theorem 2(3), Definition 3, Propositions 5 and 6, Definition 30 and Proposition 31. Proposition 15's traces are proved (`traces_of_joint`); its `Nat.Partrec` half is M10b. Blueprint: `\leanok` on Propositions 5, 6 and 24 and Theorem 21; the other items wait for M10b, M14, M15, M19, M20, M23 or M25 and get their `\lean` names only. No frozen statement changed beyond the Proposition 6 correction.
- **2026-12-06** M10 to M12 started. Proposition 6 (`Encounter`) corrected and `Claims/Phase2.lean` re-frozen with the owner's approval (section 10). Decided with the owner: the `Nat.Partrec` half of Proposition 15 (`Protection`) moves to a new milestone M10b, off the critical path; its frozen statement is unchanged.
- **2026-12-06** M7, M8 and M9 pass CI on commit [`2404e77`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/2404e77): [run 47650448489](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47650448489).
- **2026-12-06** M7, M8 and M9 done. The eleven Phase 2 statements of M7–M9 are proved in `PriorityGames/Abstract/` and tagged `@[headline]`; their blueprint items are marked `\leanok`, except Proposition 8, which waits for M21. No frozen statement changed.
- **2026-12-05** The completion audit passes CI on commit [`14343f7`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/14343f7): [run 47581490797](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47581490797).
- **2026-12-05** Sizes recalibrated after M6: M8 from S to M, M10 from M to L; the other Phase 2 and 3 milestones keep their sizes (section 5, M6 results).
- **2026-12-05** Decisions 3, 4 and 6 adopted, with the project owner's approval for M0 to M6: plain structures for the categorical layer (already used by the frozen statements), Duclaux et al. and Foundation's proof predicate as references and templates only, and the one-way route for M24.
- **2026-12-05** M0 to M6 completion audit; Phase 2 statements re-frozen. Added `ProofTransformations` and `ClosedEvidence` (Section 3, covered by M9), fixed an equation number in a docstring, added the 774 quotient-step endpoints of Appendix F.4 to `PriorityGamesTest/Checker.lean`, and linked the seven unnumbered M6 statements from the blueprint. `scripts/frozen.sha256` regenerated for `Claims/Phase2.lean` and `Claims/Support.lean`.
- **2026-12-05** The G1 freeze passes CI on commit [`2ff86f1`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/2ff86f1): [run 47578672387](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47578672387), including the new step "Frozen statements are unchanged". The plan revision passed on [`6f0dde4`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/6f0dde4): [run 47578238671](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47578238671).
- **2026-12-05** M6 done; gate G1 reached. The project owner reviewed and approved the Phase 2 statements (`PriorityGames/Statements/Claims/Phase2.lean`), including `Nat.Partrec` on codes for Proposition 15 and the short-word hypothesis of Propositions 14 and 35. They are frozen: `scripts/frozen.sha256` holds the hashes of `Claims/Phase2.lean`, `Claims/Support.lean` and `Claims/Games.lean`, and a new CI step fails if one of them changes. Phase 3 statements are frozen at M13 and Phase 5 statements at M17a (decision 9).
- **2026-12-05** Plan revised; decision 9 adopted. The Phase 3 statements depend on the certificate-calculus interface that M13 designs, so they are frozen at M13 instead of G1; G1 now freezes the Phase 1 and 2 statements. M6 hands over the Phase 3 drafts, and M13 takes over the review points about them (the contextual premise of Theorem 27, the literal-bound case of Proposition 33, the laws of Lemma 34's compared calculus, the computability of Phase 3 cutoffs and generators). `Claims.lean` is split into `Claims/Phase2.lean` and `Claims/Phase3.lean`; the declaration names are unchanged.
- **2026-12-05** M4, M5 and the M6 tests pass CI on commit [`d8827c8`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/d8827c8): [run 47576431117](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47576431117) (build with `--wfail`, tests including the `Reference`, `Checker` and `Play` guards, `axiom-audit`, `checkdecls`, blueprint PDF and web).
- **2026-12-05** M6 in progress: conformance tests complete (`PriorityGamesTest/Play.lean`, generated; with `Reference.lean` and `Checker.lean`); statements of Phases 2 and 3 drafted in `PriorityGames/Statements/Claims.lean`, awaiting review. Decision 9 proposed (Phase 3 conclusions frozen at G1, interface laws at M13). Blueprint items link their statements.
- **2026-12-05** M5 done. The interpreter in `PriorityGames/Statements/Interpreter/`: configurations and query maps, installations, the transition (20), traces (13) with `trace_unique` and `firstReturn_frame_injective`, the scan (6), the ladder map (5), and (14), (16) as predicates. Definition 4 is linked in the blueprint.
- **2026-12-05** M4 done. Surface formulas and the wire encoding, the reader with declarations, the payload calculus, the certificate checker `C(v, w, F)` and the contextual elaborator (11), parametric in the registry and the verifier formula; both Appendix B vectors are accepted and the rejection cases rejected (`PriorityGamesTest/Checker.lean`).

- **2026-12-05** M2 and M3 pass CI on commit [`58201e5`](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/commit/58201e5): [run 47566338130](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47566338130) (build with `--wfail`, tests including the reference `#guard`s, `axiom-audit`, `checkdecls`, blueprint PDF and web).
- **2026-12-05** M3 done. Guest language in `PriorityGames/Statements/Guest/` and `Surface/`: canonical printer and parser with parse-after-print (18), the compiler `C_o` with the address lemma (19), the literal-variant scanner, `treeview` and `Ret`, the `RM:` syntax, the ladder with `lad`, `head` and `β`, the recognizer (10), the combs with pairwise distinct texts, and the naming fold (1) with its inverse. `PriorityGamesTest/Reference.lean` (generated by `scripts/gen_reference_tests.py`, checked in CI) compares them with the Python reference. Proposition 8's literal part is formalized and linked in the blueprint.
- **2026-12-05** M2 done. Menus with immutable identifiers and default last, sources as byte strings, and the shortlex rank-to-word bijection with `N_b(k)` nonempty words of length at most `k` (`card_nonemptyWord`). Since `W_k` contains the empty word, `|W_k| = 1 + N_b(k)` (`card_word`); see section 5, M2. Definition 1 is linked in the blueprint. `lakefile.toml` now sets `allowNonModules = true` (decision 8).
- **2026-12-05** M0 done. The Foundation audit marks (a) available, (b) (c) (d) adapt, (e) build, and (f) adapt for recursion and sequences but build for definitional extensions (section 5, M0 results). The pinned set builds: this repository's CI builds against it, and Foundation's own CI ran `lake build Foundation --wfail` successfully at commit `175a8c13`, whose toolchain and Mathlib revision (`fc4f59e5`, `v4.36.0`) are the ones pinned here. The source archive is in `manuscript/`: the author's `manuscript.tex`, the ten Appendix H files extracted verbatim, and `cde-names.json.gz` and `link-receipt.json` regenerated by `install.py`, with lengths equal to the Appendix F.3 table; `check.py` passes. Re-sized M19 (M to L), M24 (L to M) and M25 (M–L to L); M17b and M18 stay L. Decisions 4 and 6 proposed, awaiting confirmation.

- **2026-12-05** M1 done. The repository is public at https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch. The first push passed every step of "Lean Action CI" (source checks, `lake build --wfail`, tests, `axiom-audit`, the headline axiom printout, the blueprint PDF and web build): [run 47555507166](https://github.com/uzum4ke/PrioritizedCooperationUnderBoundedProofSearch/actions/runs/47555507166). Before the push, a local stand-in for `axiom-audit` with the same selection rule (declarations defined in modules under `PriorityGames`) passed on all 12 declarations.
- **2026-12-05** CI clean-up after the first push. Removed the template's `create-release.yml` (it failed with a git error and would tag by Lean version; M29 produces the release) and `docs.yml` (no GitHub Pages site for now; the blueprint is attached to every CI run as an artifact). Its `checkdecls` check moved into the main CI: `scripts/check_blueprint.py --lean-decls` writes the blueprint's `\lean{...}` names and `lake exe checkdecls` checks them after the build. Untracked `scripts/__pycache__/`.

- **2026-12-05** Repository moved out of its template subfolder `Untitled/`: the repo root is now `PrioritizedCooperationUnderBoundedProofSearch/`, which is also the GitHub repository name. The Lean package keeps the name `PriorityGames`. `.DS_Store` untracked.
- **2026-12-05** M1 in progress. Built the scaffold: one Lake library per package of section 3, plus `Meta` (axiom audit tooling), an umbrella `PriorityGames`, `Audit` (`#audit_headlines` over every `@[headline]` declaration), and tests. Also added source checks (`scripts/check_hygiene.py`, `scripts/check_blueprint.py`), CI (`--wfail`, tests, `axiom-audit`, axioms printed in the job summary, blueprint build) and a blueprint with all 35 numbered items and 79 dependency edges. Locally, the build, tests, audits, source checks and blueprint PDF and web all pass. Decision 8 (plain files, no module system) adopted.
- **2026-12-05** M0 in progress. Toolchain settled: Lean and Mathlib `v4.36.0` with Foundation `175a8c13` (Foundation `master`, which pins Mathlib `v4.36.0`). The repo moved from `v4.37.0-rc2`. Template files `Untitled*` removed; package renamed `PriorityGames`.
- **2026-12-05** Plan revised after review: M0 and M1 swapped (audit and toolchain before scaffold); source archive added to M0; Phase 6 made optional; G2 stated as conditional on Lemmas 16 and 25; Phase 5 statements frozen at M17a instead of M6; M17, M22 and M27 split; decision 7 (D5) adopted.
- **2026-12-05** Manuscript PDF added to the repo.

---

## 12. Sources

- Foundation library: https://github.com/FormalizedFormalLogic/Foundation
- Saitou and Noguchi, Mechanizing Gödel's Incompleteness Theorems and Provability Logic (describes Foundation): https://arxiv.org/abs/2609.13780
- Duclaux et al., Formalization, Transparency, and Collusion in Open-Source Game Theory: https://arxiv.org/abs/2611.33193. Code (no licence): https://github.com/ColombanD/open-source-game-theory
- Ghani, Hedges, Winschel, Zahn, Compositional game theory: https://arxiv.org/abs/1603.04641
- van Oosten, Gödel's Incompleteness Theorems (lecture notes): https://webspace.science.uu.nl/~ooste110/syllabi/godelmoeder.pdf

import PriorityGames.Statements
import Foundation.FirstOrder.Arithmetic.Basic

/-!
# Arith

The arithmetization toolkit: definable functions with provable equations, internal syntax for
the surface coding, the diagonal lemma, and the bridge to Foundation's provability predicate.

**Allowed imports.** `PriorityGames.Meta`, `PriorityGames.Statements`, `PriorityGames.Abstract`
(owner decision, 2026-12-07, for the reader lemmas and the standard semantics), Mathlib and all of
Foundation. `scripts/check_hygiene.py` enforces this.

**Milestones.** M17a, M17b, M18, M19.

**Contents so far.**

* `Trial/` (M17a): the trial that settled decision 2. `Trial/HandWritten.lean` defines the word
  layer by hand-written Σ₁ formulas and `Trial/Compiler.lean` compiles programs of a small
  first-order language to Σ₁ graphs. The word layer of `HandWritten.lean` is also the production
  one: `Ground.lean` builds on it.
* The definitional extension of Appendix B (M17b), proved semantically through completeness of
  PA:
  * `Syntax.lean`: ordinary syntax and free slots of translated formulas;
  * `Semantics.lean`: surface formulas in an arbitrary model, soundness and completeness;
  * `Graph.lean`: value graphs and the graph translation in a model;
  * `Extension.lean`: `valueGraphUnique` and `translation15`, the frozen statements
    `ValueGraphUnique` and `Translation15` of `Claims/Phase5.lean`;
  * `OfFoundation.lean`: registry entries from Foundation's Σ₁ definitions, and the provider laws
    for such an entry (`entryLaws_graphOf`);
  * `Ground.lean`: registry entries `0` to `3`, the graphs of `cat`, `dec`, `len` and `quot`,
    correct in ℕ and with every provider law.
* Numeral instantiation and the diagonal lemma (M18):
  * `WireExact.lean`: a word that reads as a formula is that formula's encoding;
  * `Machine.lean`, `MachineComplete.lean`: a one-pass reading machine for `inst`, sound and
    complete (`instcode_eq`);
  * `Inst.lean`: the machine, Horner numerals, `inst` and `d` as compiler programs, correct in ℕ;
  * `InstModel.lean`: Horner's rule (`numcodeM_horner`) and the instance equation
    (`instM_formula`) in every model of IΣ₁; registry entries `4` and `5`, the graphs of `d` and
    `inst`, with every provider law;
  * `Diag.lean`: the parameterized diagonal lemma for PA over every graph provider (`diagonal`)
    and the field `diag` of `CertLaws` (`certLaws_diag`).

The import of `Foundation.FirstOrder.Arithmetic.Basic` above dates from the M1 scaffold: it checks
that Foundation's arithmetic builds with the pinned Mathlib.
-/

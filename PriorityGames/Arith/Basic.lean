import PriorityGames.Statements
import Foundation.FirstOrder.Arithmetic.Basic

/-!
# Arith

The arithmetization toolkit: definable functions with provable equations, internal syntax for
the surface coding, the diagonal lemma, and the bridge to Foundation's provability predicate.

**Allowed imports.** `PriorityGames.Meta`, `PriorityGames.Statements`, Mathlib and all of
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

The import of `Foundation.FirstOrder.Arithmetic.Basic` above dates from the M1 scaffold: it checks
that Foundation's arithmetic builds with the pinned Mathlib.
-/

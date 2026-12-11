import PriorityGames.Abstract
import PriorityGames.Categorical
import PriorityGames.Lob
import PriorityGames.Arith

/-!
# Install

The concrete installation: the closed checker and the return predicate installed in PA, the
range identity, Lemmas 16 and 25, and the unconditional theorems.

**Allowed imports.** Every package above it and all of Mathlib and Foundation.
`scripts/check_hygiene.py` enforces this.

**Milestones.** M20 to M25; gate G3 is reached at M23.

`Concrete.lean` assembles the verifier, registry and return formulas for a menu. It proves the
certificate-calculus laws and the standard-model equations for the three modes.
`OpponentReturn.lean` and `ContextualReturn.lean` supply the two scan lemmas for
`concreteExists`. `LadderExchange.lean` verifies the corresponding premise for paired ladders.
`Theorems.lean` and `LadderBounds.lean` specialize the abstract results to the concrete
installation. `Benchmarks.lean` proves the benchmark table and designer incentives, and
`BudgetOne.lean` proves the small-budget outcomes. `Comparison.lean` verifies the algorithm
for translating contextual certificates at a fixed frame.
-/

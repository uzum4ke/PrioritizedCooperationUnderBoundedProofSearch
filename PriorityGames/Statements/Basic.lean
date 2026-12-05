import PriorityGames.Meta
import Foundation.FirstOrder.Syntax

/-!
# Statements

The audit surface of the formalization: the definitions of the manuscript and the statements of
its results, with no proofs beyond what the statements need.

**Allowed imports.** `PriorityGames.Meta`, Lean core, a minimal part of Mathlib, and Foundation's
syntax (`Foundation.Vorspiel`, `Foundation.Logic`, `Foundation.Syntax`,
`Foundation.FirstOrder.Syntax`). `scripts/check_hygiene.py` enforces this.

**Milestones.** M2 to M6 fill this package; statements for Phase 5 are frozen at M17a.

The import of `Foundation.FirstOrder.Syntax` above is a placeholder for the M1 scaffold: it
checks that the pinned Foundation builds with the pinned Mathlib.
-/

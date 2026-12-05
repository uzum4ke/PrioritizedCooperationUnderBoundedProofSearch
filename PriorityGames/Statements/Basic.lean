import PriorityGames.Meta
import Foundation.FirstOrder.Syntax

/-!
# Statements

The audit surface of the formalization: the executable definitions of the manuscript, their
syntactic lemmas, and the statements of its results. Syntactic lemmas (parse-after-print, the
address lemma, the rank bijection, ...) are proved here, next to the definitions they are about;
the semantic results are proved in the later packages (`Abstract`, `Arith`, `Install`, ...).

**Allowed imports.** `PriorityGames.Meta`, Lean core, a minimal part of Mathlib, and Foundation's
syntax (`Foundation.Vorspiel`, `Foundation.Logic`, `Foundation.Syntax`,
`Foundation.FirstOrder.Syntax`). `scripts/check_hygiene.py` enforces this.

**Milestones.** M2 to M6 fill this package; statements for Phase 5 are frozen at M17a. M2 added
`Bytes`, `Words` and `Menu`; M3 added `Guest` (the guest language: tree printer and parser, flat
code, literal scanner, `Ret`, combs, the recognizer) and `Surface` (terms and the naming fold).

The import of `Foundation.FirstOrder.Syntax` above is a placeholder for the M1 scaffold: it
checks that the pinned Foundation builds with the pinned Mathlib.
-/

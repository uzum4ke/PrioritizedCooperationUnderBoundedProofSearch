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
M4 added the rest of `Surface`: formulas and the wire encoding, the reader with declarations, the
payload calculus, the certificate checker `C(v, w, F)`, ground evaluation and the contextual
elaborator. M5 added `Interpreter`: configurations, query maps, installations, the transition
(20), first-return traces (13) with their uniqueness, the scan (6), the ladder map (5) and the
specifications (14), (16). M6 added `Claims` (the statements of Phases 2 and 3) and `Claims/`
(the definitions those statements need).

The import of `Foundation.FirstOrder.Syntax` above is a placeholder for the M1 scaffold: it
checks that the pinned Foundation builds with the pinned Mathlib.
-/

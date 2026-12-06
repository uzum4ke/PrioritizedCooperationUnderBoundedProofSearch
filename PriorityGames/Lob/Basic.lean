import PriorityGames.Statements

/-!
# Lob

Bounded Löb over an abstract certificate calculus: the certificate-calculus interface, the
length calculus, half-budget lifting, logarithmic certificates, the contextual installation and
the compared calculus. Provability enters as a parameter of the interface, never as an import.

**Allowed imports.** `PriorityGames.Meta`, `PriorityGames.Statements`, `PriorityGames.Abstract`
(owner decision of 2026-12-06), Mathlib and Foundation's syntax (`Foundation.Vorspiel`,
`Foundation.Logic`, `Foundation.Syntax`, `Foundation.FirstOrder.Syntax`), as decision D5 of
`MILESTONES.md` fixes.
`scripts/check_hygiene.py` enforces this.

**Milestones.** M13 to M16.
-/

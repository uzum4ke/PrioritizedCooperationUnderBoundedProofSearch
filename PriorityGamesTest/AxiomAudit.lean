import PriorityGames.Meta

/-!
# Tests for the axiom audit commands

This file deliberately contains `sorry` and an `axiom`, to check that `#audit_axioms` and
`#audit_headlines` reject them. Every message is captured by `#guard_msgs`, so the file builds
without warnings. Its declarations live outside the `PriorityGames` namespace and outside the
`PriorityGames` library, so neither CI's `axiom-audit` nor `PriorityGames.Audit` sees them.
-/

namespace PriorityGamesTest.AxiomAudit

theorem usesNoAxioms : True := trivial

theorem usesChoice (p : Prop) : p ∨ ¬p := Classical.em p

#guard_msgs (drop warning) in
theorem usesSorry : (1 : Nat) = 2 := sorry

axiom fakeAxiom : (1 : Nat) = 2

theorem usesFakeAxiom : (1 : Nat) = 2 := fakeAxiom

/-- info: 'PriorityGamesTest.AxiomAudit.usesNoAxioms' does not depend on any axioms -/
#guard_msgs in
#audit_axioms usesNoAxioms

/-- info: 'PriorityGamesTest.AxiomAudit.usesChoice' depends on axioms: [Classical.choice, Quot.sound, propext] -/
#guard_msgs in
#audit_axioms usesChoice

/--
error: 'PriorityGamesTest.AxiomAudit.usesSorry' depends on axioms: [sorryAx]
non-standard axioms: [sorryAx]
-/
#guard_msgs in
#audit_axioms usesSorry

/--
error: 'PriorityGamesTest.AxiomAudit.usesFakeAxiom' depends on axioms: [PriorityGamesTest.AxiomAudit.fakeAxiom]
non-standard axioms: [PriorityGamesTest.AxiomAudit.fakeAxiom]
-/
#guard_msgs in
#audit_axioms usesFakeAxiom

/--
info: 'PriorityGamesTest.AxiomAudit.usesNoAxioms' does not depend on any axioms
---
info: 'PriorityGamesTest.AxiomAudit.usesChoice' depends on axioms: [Classical.choice, Quot.sound, propext]
-/
#guard_msgs in
#audit_axioms usesNoAxioms usesChoice

/-- info: no declaration is tagged @[headline] yet -/
#guard_msgs in
#audit_headlines

@[headline] theorem headlineGood (p : Prop) : p ∨ ¬p := Classical.em p

@[headline] theorem headlineBad : (1 : Nat) = 2 := fakeAxiom

/--
info: 2 headline declaration(s):
'PriorityGamesTest.AxiomAudit.headlineBad' depends on axioms: [PriorityGamesTest.AxiomAudit.fakeAxiom]
'PriorityGamesTest.AxiomAudit.headlineGood' depends on axioms: [Classical.choice, Quot.sound, propext]
---
error: 'PriorityGamesTest.AxiomAudit.headlineBad' depends on non-standard axioms: [PriorityGamesTest.AxiomAudit.fakeAxiom]
-/
#guard_msgs in
#audit_headlines

end PriorityGamesTest.AxiomAudit

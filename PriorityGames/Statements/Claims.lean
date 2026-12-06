import PriorityGames.Statements.Claims.Phase2
import PriorityGames.Statements.Claims.Phase3
import PriorityGames.Statements.Claims.Compared

/-!
# Statements of Phases 2 and 3

The results of Phases 2 and 3 of `MILESTONES.md`, stated as propositions (`def … : Prop`) in
the namespace `PriorityGames.Claims`; the milestone that proves an item states
`theorem … : Claims.X`. Each statement is frozen at the first point where its form is fixed, and
before work on its proof starts:

* `Claims/Phase2.lean` (M7–M12) uses only the definitions of M2–M5 and is frozen at gate G1;
* `Claims/Phase3.lean` (M13–M16) assumes the certificate-calculus interface `CertLaws` of
  `Claims/Calculus.lean` and is frozen at M13, except Lemma 34 (`Claims/Compared.lean`), which
  M16 freezes before its proof;
* the Phase 5 statements (PA-internal forms, Lemmas 16 and 25 themselves, Corollary 28) are
  frozen at M17a.

The definitions the statements need are in `Claims/Support.lean`, `Claims/Games.lean`,
`Claims/Lob.lean` and `Claims/Calculus.lean`.
-/

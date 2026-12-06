import PriorityGames.Statements.Claims.Lob

/-!
# Lemma 34: the compared calculus (M16, not yet frozen)

Lemma 34 compares the closed checker with Critch's internalized proof operations in the linear
case. Its hypotheses are laws of an abstract compared calculus, which only M16's proof uses. By the
owner's decision of 2026-12-06 (decision 9, revised), M16 writes those laws against its own proof
and freezes this file before proving Lemma 34; every other Phase 3 statement is frozen at M13 in
`Claims/Phase3.lean`. Until then `ComparedCalculus` and `Lemma34` are drafts from M6.
-/

namespace PriorityGames.Claims

open Surface

/-- A compared calculus in the sense of Critch's internalized proof operations with linear
expansion `E(m) = e m` (Appendix C): bounded provability `prf m F` (a proof of at most `m`
characters), with the parameterized rule as a field. The full field list is part of M16. -/
structure ComparedCalculus where
  prf : ℕ → Formula → Prop
  e : ℕ
  mono : ∀ {m m' F}, m ≤ m' → prf m F → prf m' F

/-- **Lemma 34** (half-budget closure in the compared calculus), for a calculus `S` satisfying the
laws `SLaws` (Critch's Properties 1–4 in the linear case, fixed in M16): from the display (8) read
in `S` for `P`, a cutoff `K` and an `S`-proof of `∀k > K P(k)`. -/
def Lemma34 (SLaws : ComparedCalculus → Prop) (box : ComparedCalculus → Formula → Formula) :
    Prop :=
  ∀ S, SLaws S → ∀ (P : Formula) (K₀ : ℕ), P.scope ≤ 1 →
    (∃ n, S.prf n (tailForm K₀ (.imp (box S P) P))) → ∃ K n, S.prf n (tailForm K P)

end PriorityGames.Claims

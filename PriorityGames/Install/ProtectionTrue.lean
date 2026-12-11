import PriorityGames.Abstract.Protection
import PriorityGames.Arith.JointTemplate
import PriorityGames.Install.ProtectionStatement

/-!
# Protection holds in ℕ (M24, Appendix C)

The protection sentence `Prot_D` of both principal checkers is true in the standard model. The
formula reads the ladder source through the ladder name with the budget in slot zero, so its
truth at a budget and a partner code is the semantic protection of Theorem 2(1) at that budget
and partner.
-/

namespace PriorityGames.Install

open PriorityGames.Abstract PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims
open PriorityGames.Guest PriorityGames.Interpreter PriorityGames.Surface

/-- The ladder name reads its budget from slot zero. -/
theorem ladderName_value_nat (m : List Bytes) (ρ : ℕ → ℕ) :
    (ladderName m).value ρ = wordnum (ladder (ρ 0) m) := by
  have h := congrArg (Term.value fun i => ρ (i + 1)) (ladderName_subst m (ρ 0))
  rw [value_name, Term.subst, value_bind _ _ _ (fun _ => rfl)] at h
  rw [← h]
  congr 1
  funext i
  rcases i with _ | i
  · simp [Formula.substVar]
  · simp [Formula.substVar, Term.value]

/-- Truth of a conjunction folded over a list. -/
theorem holds_foldr_and {α : Type} (ρ : ℕ → ℕ) (g : α → Formula) (l : List α) :
    (l.foldr (fun a F => Formula.and (g a) F) (Formula.eq .zero .zero)).Holds ρ ↔
      ∀ a ∈ l, (g a).Holds ρ := by
  induction l with
  | nil => simp [Formula.Holds]
  | cons a l ih => simp [Formula.Holds, ih]

/-- **Protection is true.** For both principal checkers of an installed menu the sentence
`Prot_D` holds in the standard model. -/
@[headline] theorem protectionTrue : ProtectionTrue := by
  intro m hm R hR
  obtain ⟨I, hI, hs, rfl⟩ : ∃ I : Installation, I ∈ principal (dC m).vf (dC m).gs R ∧
      StandardModel m false (dC m).vf (dC m).gs I ∧ I.ret = R := by
    simp only [principalReturns, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact ⟨_, List.mem_cons_self, standardModel_closed hm, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, standardModel_contextual hm, rfl⟩
  intro t k _
  rw [holds_foldr_and]
  intro a ha
  change (I.ret.many [ladderName m, .var 1, Term.num (Installed.aid a)]).Holds _ →
    (I.ret.many [.var 1, ladderName m, Term.num (Installed.aid a)]).Holds _
  rw [holds_many_env _ _ _ hs.ret.1, holds_many_env _ _ _ hs.ret.1]
  simp only [List.map, ladderName_value_nat, Term.value, value_num, Abstract.cons_zero,
    Abstract.cons_succ]
  rw [hs.ret.2, hs.ret.2]
  rintro ⟨sb, tb, hsb, htb, hr⟩
  rw [decodeWord_wordnum] at hsb
  cases hsb
  exact ⟨tb, ladder k m, htb, decodeWord_wordnum _,
    (theorem2_1 m _ _ _ I hI hs k tb a ha ⟨List.mem_of_mem_dropLast ha, hr⟩).2⟩

end PriorityGames.Install

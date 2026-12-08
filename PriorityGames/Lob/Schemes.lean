import PriorityGames.Lob.HalfBudget

/-!
# Certificate schemes in ℕ (M20b)

Two syntactic facts about the certificate schemes of Proposition 33, used by the proof of
`CertLaws.uniform` inside PA:

* `typed_wf`: the end of a scheme has no template arguments and at most one free slot, the budget
  slot;
* `spec_end`: **the end of a specialization node.** The child of `spec S` decodes to the instance
  `(∀H)(k̄) = ∀H'` of its end, and `H'(k̄)` is `(H(x/x))(k̄)`, the instance of the end the scheme
  printer writes for `spec S`.
-/

namespace PriorityGames.Lob

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Surface.Wire PriorityGames.Claims
  PriorityGames.Abstract

/-! ## Moving the depth of a substitution -/

/-- A substitution started at depth `n + k` is the substitution with the depths moved by `k`,
started at depth `n`. -/
theorem Formula.bind_add_depth (σ πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula) (k : ℕ) :
    ∀ (f : Formula) (n : ℕ), f.bind σ πt πf (n + k) =
      f.bind (fun m => σ (m + k)) (fun m => πt (m + k)) (fun m => πf (m + k)) n := by
  intro f
  induction f with
  | eq a b => intro n; rfl
  | lt a b => intro n; rfl
  | falsum => intro n; rfl
  | imp p q ihp ihq => intro n; simp only [Formula.bind, ihp n, ihq n]
  | and p q ihp ihq => intro n; simp only [Formula.bind, ihp n, ihq n]
  | or p q ihp ihq => intro n; simp only [Formula.bind, ihp n, ihq n]
  | all p ih => intro n; simp only [Formula.bind, Nat.add_right_comm n k 1, ih (n + 1)]
  | ex p ih => intro n; simp only [Formula.bind, Nat.add_right_comm n k 1, ih (n + 1)]
  | param j => intro n; rfl

/-! ## The end of a specialization node -/

/-- The body of the instance `(∀H)(t)`. -/
def specBody (H : Formula) (t : Term) : Formula :=
  H.bind (Formula.substVar 0 t 1) (fun _ j => .param j) (fun _ j => .param j) 1

/-- **The end of a specialization node**: `(∀H)(t) = ∀H'` with `H'(t) = (H(x/x))(t)`, for a
closed `t` and a body `H` with at most two free slots. -/
theorem spec_end {H : Formula} (hH : H.scope ≤ 2) {t : Term} (ht : t.scope = 0) :
    (Formula.all H).instantiate t = .all (specBody H t) ∧
      (specBody H t).instantiate t = (H.instantiate (.var 0)).instantiate t := by
  refine ⟨rfl, ?_⟩
  unfold specBody Formula.instantiate Formula.subst
  rw [Formula.bind_bind, Formula.bind_bind, show (1 : ℕ) = 0 + 1 from rfl,
    Formula.bind_add_depth]
  refine Formula.bind_congr H 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  have hi2 : i < m + 2 := by omega
  simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
  rcases Nat.lt_trichotomy i m with h | rfl | h
  · simp [Formula.substVar, Term.bind, h, Nat.lt_succ_of_lt h]
  · simp [Formula.substVar, Term.bind, Term.shift]
  · obtain rfl : i = m + 1 := by omega
    simp [Formula.substVar, Term.bind, Term.shift_closed ht, Term.bind_closed ht]

/-! ## Well-formed ends -/

/-- **The end of a scheme** has no template arguments and at most one free slot. -/
theorem typed_wf {vf : Formula} {gs : List Formula} {φ : Formula} {D : ℕ}
    (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2) (hφ : φ.noParam = true) (hφs : φ.scope ≤ 1) :
    ∀ (S : Scheme) {χ : Formula}, S.typed vf gs φ D = some χ → χ.noParam = true ∧ χ.scope ≤ 1
  | .word e, χ, h => by
    have := end_of_decode (show decode e vf gs false = some χ from h)
    exact ⟨this.1, by omega⟩
  | .hole, χ, h => by
    simp only [Scheme.typed, Option.some.injEq] at h
    exact h ▸ ⟨hφ, hφs⟩
  | .qhole, χ, h => by
    simp only [Scheme.typed, Option.some.injEq] at h
    exact h ▸ ⟨boxDiv_noParam hvf _ _, boxDiv_scope hvs _ _⟩
  | .cmp j, χ, h => by
    simp only [Scheme.typed, Option.some.injEq] at h
    exact h ▸ ⟨noParam_lt_var j, by rw [scope_lt_var]⟩
  | .mp S T, χ, h => by
    unfold Scheme.typed at h
    split at h
    · rename_i H F H' hS _
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst h
      have := typed_wf hvf hvs hφ hφs S hS
      simp only [Formula.noParam, Bool.and_eq_true, Formula.scope] at this
      exact ⟨this.1.2, by omega⟩
    · exact absurd h (by simp)
  | .spec S, χ, h => by
    unfold Scheme.typed at h
    split at h
    · rename_i H hS
      simp only [Option.some.injEq] at h
      subst h
      have := typed_wf hvf hvs hφ hφs S hS
      simp only [Formula.noParam, Formula.scope] at this
      refine ⟨Formula.noParam_instantiate this.1 rfl, ?_⟩
      unfold Formula.instantiate Formula.subst
      refine Formula.scope_bind_le H 0 1 (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
        (fun _ _ => by simp [Formula.scope])
      simp only [Nat.zero_add, Formula.substVar]
      split_ifs <;> simp_all [Term.scope, Term.shift, Term.bind] <;> omega
    · exact absurd h (by simp)

end PriorityGames.Lob

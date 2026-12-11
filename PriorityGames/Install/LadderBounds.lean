import PriorityGames.Install.LadderExchange

/-!
# Certificate lengths for common-first-choice ladders (M23)

The installed exchange premise applies in both orders. Its two joint certificates bound the
first words tried successfully on the two sides, and each end contains the name of a ladder.
-/

namespace PriorityGames.Install

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Guest PriorityGames.Interpreter
  PriorityGames.Claims PriorityGames.Abstract

/-- **Theorem 18** for common-first-choice ladder pairs. Both generators print words that fit
their scans, with one logarithmic length bound. -/
@[headline] theorem theorem18_ladder_pair_dC {m m₁ m₂ : List Bytes} {a : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    (h₁ : m₁.Perm m) (h₂ : m₂.Perm m) (ha₁ : m₁.head? = some a) (ha₂ : m₂.head? = some a) :
    ∃ K A B : ℕ, ∃ gen : ℕ → Bytes × Bytes, ∀ k, K < k →
      let x : Frame := (ladder k m₁, ladder k m₂)
      (dC m).closedI.decode x (gen k).1 = some (queryJ (dC m).ret x (Installed.aid a)) ∧
      (dC m).closedI.decode x.swap (gen k).2 = some (queryJ (dC m).ret x.swap (Installed.aid a)) ∧
      (gen k).1.length ≤ A + B * ell k ∧ (gen k).2.length ≤ A + B * ell k ∧
      (gen k).1 ∈ searchWords k ∧ (gen k).2 ∈ searchWords k := by
  have hP := ladderExchange_dC hm hm2
  have hd := certLaws_dC m
  obtain ⟨K₁, A₁, B₁, gen₁, g₁⟩ := Lob.premise_words hd (hP m₁ m₂ a h₁ h₂ ha₁ ha₂)
  obtain ⟨K₂, A₂, B₂, gen₂, g₂⟩ := Lob.premise_words hd (hP m₂ m₁ a h₂ h₁ ha₂ ha₁)
  refine ⟨max K₁ K₂, A₁ + A₂, B₁ + B₂, fun k => ((gen₁ k).1, (gen₂ k).1), fun k hk => ?_⟩
  obtain ⟨hd₁, -, hl₁, -, hs₁, -⟩ := g₁ k (lt_of_le_of_lt (le_max_left _ _) hk)
  obtain ⟨hd₂, -, hl₂, -, hs₂, -⟩ := g₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
  refine ⟨hd₁, hd₂, ?_, ?_, hs₁, hs₂⟩
  · change (gen₁ k).1.length ≤ _
    rw [Nat.add_mul]
    omega
  · change (gen₂ k).1.length ≤ _
    rw [Nat.add_mul]
    omega

private theorem first_joint_word {m l : List Bytes} {a t u : Bytes} {k A B : ℕ}
    (hk : 0 < k) (hu : u ∈ searchWords k)
    (hd : (dC m).closedI.decode (ladder k l, t) u =
      some (queryJ (dC m).ret (ladder k l, t) (Installed.aid a)))
    (hl : u.length ≤ A + B * ell k) :
    ∃ w, search (dC m).closedI (ladder k l, t) k
        (queryJ (dC m).ret (ladder k l, t) (Installed.aid a)) = some w ∧
      ell k ≤ w.length ∧ w.length ≤ (A + B) * ell k := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (search_of_mem hu hd)
  have hw₁ := Lob.search_length_le hk hw hu hd
  have hw₂ := length_of_decode (search_spec hw)
  obtain ⟨-, -, -, -, -, -, hr, -⟩ := (certLaws_dC m).wf
  have hq := Lob.name_le_queryX hr (ladder k l, t) (Installed.aid a)
  change (name (ladder k l)).encode.length ≤
    (queryX (dC m).ret (ladder k l, t) (Installed.aid a)).encode.length at hq
  have hn := Lob.ell_lt_name_ladder k l
  have hA : A ≤ A * ell k := Nat.le_mul_of_pos_right A (two_pow_ell_le hk).2
  refine ⟨w, hw, ?_, ?_⟩
  · simp only [queryJ, Formula.encode, List.length_append, List.length_cons, List.length_nil] at hw₂
    exact by omega
  · rw [Nat.add_mul]
    omega

/-- **Corollary 19** for common-first-choice ladder pairs. The first two accepted joint words
have length `Θ(ℓ(k))` on the tail. -/
@[headline] theorem corollary19_ladder_pair_dC {m m₁ m₂ : List Bytes} {a : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    (h₁ : m₁.Perm m) (h₂ : m₂.Perm m) (ha₁ : m₁.head? = some a) (ha₂ : m₂.head? = some a) :
    ∃ K C : ℕ, ∀ k, K < k →
      let x : Frame := (ladder k m₁, ladder k m₂)
      ∃ w₁ w₂,
        search (dC m).closedI x k (queryJ (dC m).ret x (Installed.aid a)) = some w₁ ∧
        search (dC m).closedI x.swap k (queryJ (dC m).ret x.swap (Installed.aid a)) = some w₂ ∧
        ell k ≤ w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ w₂.length ∧ w₂.length ≤ C * ell k := by
  obtain ⟨K, A, B, gen, hg⟩ := theorem18_ladder_pair_dC hm hm2 h₁ h₂ ha₁ ha₂
  refine ⟨K, A + B, fun k hk => ?_⟩
  obtain ⟨hd₁, hd₂, hl₁, hl₂, hs₁, hs₂⟩ := hg k hk
  have hk₀ : 0 < k := Nat.zero_lt_of_lt hk
  obtain ⟨w₁, hw₁, h₁lo, h₁hi⟩ := first_joint_word hk₀ hs₁ hd₁ hl₁
  obtain ⟨w₂, hw₂, h₂lo, h₂hi⟩ := first_joint_word hk₀ hs₂ hd₂ hl₂
  exact ⟨w₁, w₂, hw₁, hw₂, h₁lo, h₁hi, h₂lo, h₂hi⟩

end PriorityGames.Install

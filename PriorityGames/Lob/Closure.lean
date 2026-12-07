import PriorityGames.Lob.HalfBudget
import PriorityGames.Statements.Claims.Compared

/-!
# Half-budget closure in the compared calculus (M16)

**Lemma 34** over the interface `ComparedLaws` (Appendix C). The proof is Lemma 17's, with
Critch's operations in place of the certificate printers. Set `D = 2e + 3`. From
`S ⊢ ∀k > K₀ (□^S_{⌊k/2⌋} P(k) → P(k))`:

1. `diag` gives `ψ(x)` with `S ⊢ ∀x (ψ(x) ↔ (□^S_{⌊x/D⌋} ψ(x) → P(x)))` (`cdiagG`);
2. the scheme `MP(MP(spec(δ→), w), MP(MP(spec²(conv), division), nec))` uses its input `w : ψ(k̄)`
   at grade `m = ⌊k/D⌋` and its inner box `C_ψ(m̄, k̄)` (Property 4). Equality substitution
   (`conv`) and the literal division proof of `m̄ = quot(k̄, D̄)` turn the inner box into
   `□^S_{⌊k/D⌋} ψ(k)`. The cost has `n = 1 + e` and `2n < D`, so `uniform` at `D' = 2` gives
   `S ⊢ ∀k > K₁ (□^S_{⌊k/D⌋} ψ(k) → □^S_{⌊k/2⌋} P(k))`;
3. with the premise and the fixed point, `S ⊢ ∀k > K' ψ(k)` (`tautA`);
4. the scheme `MP(spec(π), compare(K̄', k̄))` has no input, so `uniform` gives
   `S ⊢ ∀k > K₂ □^S_{⌊k/D⌋} ψ(k)`;
5. with the fixed point, `S ⊢ ∀k > K P(k)` (`tautB`).
-/

namespace PriorityGames.Lob

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Surface.Wire PriorityGames.Claims

/-! ## The compared boxes -/

theorem cboxDiv_eq (bew φ : Formula) (D : ℕ) :
    cboxDiv bew φ D = .ex (bew.many [.var 0, .inst (Term.num (wordnum φ.encode)) (.var 1),
      .quot (.var 1) (Term.num D)]) := by
  simp [cboxDiv, cbox, Term.shift, Term.bind]

theorem cbox_var_eq (bew φ : Formula) :
    cbox bew φ (.var 1) (.var 0) =
      .ex (bew.many [.var 0, .inst (Term.num (wordnum φ.encode)) (.var 1), .var 2]) := by
  simp [cbox]

theorem ex_many_scope {bew : Formula} (hs : bew.scope ≤ 3) {args : List Term}
    (hl : 3 ≤ args.length) {B : ℕ} (ha : ∀ t ∈ args, t.scope ≤ B + 1) :
    (Formula.ex (bew.many args)).scope ≤ B := by
  have := Formula.scope_many_le (f := bew) (args := args) (B := B + 1) (by omega) ha
  simp only [Formula.scope]
  omega

theorem cboxDiv_scope {bew : Formula} (hs : bew.scope ≤ 3) (φ : Formula) (D : ℕ) :
    (cboxDiv bew φ D).scope ≤ 1 := by
  rw [cboxDiv_eq]
  exact ex_many_scope hs (by simp) (by simp [Term.scope])

theorem cboxDiv_noParam {bew : Formula} (hp : bew.noParam = true) (φ : Formula) (D : ℕ) :
    (cboxDiv bew φ D).noParam = true := by
  have := Formula.noParam_many (f := bew)
    (args := [.var 0, .inst (Term.num (wordnum φ.encode)) (.var 1), .quot (.var 1) (Term.num D)])
    hp (by simp [Term.noParam])
  rw [cboxDiv_eq]
  simp [Formula.noParam, this]

theorem cbox_var_scope {bew : Formula} (hs : bew.scope ≤ 3) (φ : Formula) :
    (cbox bew φ (.var 1) (.var 0)).scope ≤ 2 := by
  rw [cbox_var_eq]
  exact ex_many_scope hs (by simp) (by simp [Term.scope])

theorem cbox_var_noParam {bew : Formula} (hp : bew.noParam = true) (φ : Formula) :
    (cbox bew φ (.var 1) (.var 0)).noParam = true := by
  have := Formula.noParam_many (f := bew)
    (args := [.var 0, .inst (Term.num (wordnum φ.encode)) (.var 1), .var 2]) hp
    (by simp [Term.noParam])
  rw [cbox_var_eq]
  simp [Formula.noParam, this]

/-- The conversion target: the inner box `C_φ(y, x)` at `y = ⌊x/D⌋` is `□^S_{⌊x/D⌋} φ(x)`. -/
theorem cbox_var_many {bew : Formula} (hs : bew.scope ≤ 3) (φ : Formula) (D : ℕ) :
    (cbox bew φ (.var 1) (.var 0)).many [.var 0, .quot (.var 0) (Term.num D)] =
      cboxDiv bew φ D := by
  rw [cbox_var_eq, cboxDiv_eq]
  change Formula.bind _ _ _ 0 (Formula.ex _) = _
  simp only [Formula.bind, Nat.zero_add]
  congr 1
  refine many_bind_eq (vf := bew) (args := [.var 0, .inst (Term.num (wordnum φ.encode)) (.var 1),
    .var 2]) (args' := [.var 0, .inst (Term.num (wordnum φ.encode)) (.var 1),
    .quot (.var 1) (Term.num D)]) (by simpa using hs) rfl (fun m i hi => ?_) (fun m j hj => ?_)
  · simp [Formula.manyVar, show i < m + 1 by omega]
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl
    · simp [Term.bind, Formula.manyVar]
    · simp [Term.bind, Formula.manyVar, Term.shift, Nat.add_comm 1 m]
    · simp [Term.bind, Formula.manyVar, Term.shift, Nat.add_comm 1 m, Nat.add_comm 2 m]

/-! ## The diagonal template -/

/-- The diagonal template `G(u, x) = (∃z Bew_S(z, inst(u, x), ⌊x/D⌋)) → P(x)`, with the code `u`
in slot `0` and the budget `x` in slot `1`. -/
def cdiagG (bew P : Formula) (D : ℕ) : Formula :=
  .imp (.ex (bew.many [.var 0, .inst (.var 1) (.var 2), .quot (.var 2) (Term.num D)]))
    (P.shift 1 0)

theorem cdiagG_scope {bew P : Formula} (hs : bew.scope ≤ 3) (hP : P.scope ≤ 1) (D : ℕ) :
    (cdiagG bew P D).scope ≤ 2 := by
  have h1 : (Formula.ex (bew.many [.var 0, .inst (.var 1) (.var 2),
      .quot (.var 2) (Term.num D)])).scope ≤ 2 :=
    ex_many_scope hs (by simp) (by simp [Term.scope])
  have h2 := Formula.scope_shift_one (f := P)
  simp only [cdiagG, Formula.scope] at h1 ⊢
  omega

theorem cdiagG_noParam {bew P : Formula} (hp : bew.noParam = true) (hP : P.noParam = true)
    (D : ℕ) : (cdiagG bew P D).noParam = true := by
  have := Formula.noParam_many (f := bew)
    (args := [.var 0, .inst (.var 1) (.var 2), .quot (.var 2) (Term.num D)]) hp
    (by simp [Term.noParam])
  simp [cdiagG, Formula.noParam, this, Formula.noParam_shift hP]

theorem cdiagG_instantiate {bew : Formula} (hs : bew.scope ≤ 3) (P ψ : Formula) (D : ℕ) :
    (cdiagG bew P D).instantiate (Term.num (wordnum ψ.encode)) =
      .imp (cboxDiv bew ψ D) P := by
  have hm : (bew.many [.var 0, .inst (.var 1) (.var 2), .quot (.var 2) (Term.num D)]).bind
      (Formula.substVar 0 (Term.num (wordnum ψ.encode)) 1) (fun _ j => .param j)
      (fun _ j => .param j) 1 = bew.many [.var 0, .inst (Term.num (wordnum ψ.encode)) (.var 1),
        .quot (.var 1) (Term.num D)] := by
    refine many_bind_eq (vf := bew) (args := [.var 0, .inst (.var 1) (.var 2),
      .quot (.var 2) (Term.num D)]) (args' := [.var 0, .inst (Term.num (wordnum ψ.encode)) (.var 1),
      .quot (.var 1) (Term.num D)]) (by simpa using hs) rfl (fun m i hi => ?_) (fun m j hj => ?_)
    · simp [Formula.substVar, show i < m + 1 by omega]
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl
      · simp [Term.bind, Formula.substVar]
      · simp [Term.bind, Formula.substVar, Term.shift, Nat.add_comm 1 m,
          show 2 + m ≠ m + 1 by omega, show m + 1 < 2 + m by omega]
      · simp [Term.bind, Formula.substVar, Term.shift, Nat.add_comm 1 m,
          show 2 + m ≠ m + 1 by omega, show m + 1 < 2 + m by omega]
  have hsh := Formula.shift_instantiate P (Term.num (wordnum ψ.encode))
  rw [cboxDiv_eq]
  unfold cdiagG
  simp only [Formula.instantiate, Formula.subst, Formula.bind, Nat.zero_add] at hsh ⊢
  rw [hm, hsh]

/-! ## Laws used twice -/

/-- A tautology with five universally closed premises. -/
theorem cthm_of_taut5 {S : ComparedCalculus} (hS : ComparedLaws S)
    {C₁ C₂ C₃ C₄ C₅ G : Formula}
    (hs : (Formula.imp C₁ (.imp C₂ (.imp C₃ (.imp C₄ (.imp C₅ G))))).scope ≤ 1)
    (hp : (Formula.imp C₁ (.imp C₂ (.imp C₃ (.imp C₄ (.imp C₅ G))))).noParam = true)
    (ht : PropTaut (.imp C₁ (.imp C₂ (.imp C₃ (.imp C₄ (.imp C₅ G))))))
    (h₁ : S.Thm (.all C₁)) (h₂ : S.Thm (.all C₂)) (h₃ : S.Thm (.all C₃))
    (h₄ : S.Thm (.all C₄)) (h₅ : S.Thm (.all C₅)) : S.Thm (.all G) :=
  hS.allMp (hS.allMp (hS.allMp (hS.allMp (hS.allMp (hS.taut hs hp ht) h₁) h₂) h₃) h₄) h₅

/-- Finitely many theorems have proofs within one common length. -/
theorem compared_common {S : ComparedCalculus} (hS : ComparedLaws S) :
    ∀ L : List Formula, (∀ F ∈ L, S.Thm F) → ∃ N, ∀ F ∈ L, S.prf N F
  | [], _ => ⟨0, by simp⟩
  | F :: L, h => by
    obtain ⟨n, hn⟩ := h F (by simp)
    obtain ⟨N, hN⟩ := compared_common hS L fun G hG => h G (by simp [hG])
    refine ⟨max n N, fun G hG => ?_⟩
    rcases List.mem_cons.1 hG with rfl | hG
    · exact hS.mono (le_max_left _ _) hn
    · exact hS.mono (le_max_right _ _) (hN G hG)

/-! ## Lemma 34 -/

/-- **Lemma 34**, the tail theorem in the compared calculus. -/
theorem compared_tail {S : ComparedCalculus} (hS : ComparedLaws S) {P : Formula} {K₀ : ℕ}
    (hP : P.scope ≤ 1) (hPp : P.noParam = true)
    (hprem : S.Thm (tailForm K₀ (.imp (cboxDiv S.bew P 2) P))) : ∃ K, S.Thm (tailForm K P) := by
  obtain ⟨hbp, hbs⟩ := hS.wf
  have hD1 : 1 ≤ 2 * S.e + 3 := by omega
  -- 1. the fixed point
  obtain ⟨ψ, hψ, hψp, hfix⟩ := hS.diag (cdiagG S.bew P (2 * S.e + 3)) (cdiagG_scope hbs hP _)
    (cdiagG_noParam hbp hPp _)
  rw [cdiagG_instantiate hbs] at hfix
  have hbψ := cboxDiv_scope hbs ψ (2 * S.e + 3)
  have hbψp := cboxDiv_noParam hbp ψ (2 * S.e + 3)
  have hbP := cboxDiv_scope hbs P 2
  have hbPp := cboxDiv_noParam hbp P 2
  have hA := cbox_var_scope hbs ψ
  have hAp := cbox_var_noParam hbp ψ
  -- the direction `ψ → (□_D ψ → P)`
  obtain ⟨N₁, hN₁⟩ : S.Thm (.all (.imp ψ (.imp (cboxDiv S.bew ψ (2 * S.e + 3)) P))) :=
    hS.allMp (hS.taut (by simp [Formula.scope, iff]; omega)
      (by simp [Formula.noParam, iff, hψp, hbψp, hPp]) (taut_iff_mp _ _)) hfix
  -- the conversion `y = ⌊x/D⌋ → (C_ψ(y, x) → □_D ψ(x))`
  have hconv := hS.eqSub (A := cbox S.bew ψ (.var 1) (.var 0))
    (t := .quot (.var 0) (Term.num (2 * S.e + 3))) hA hAp (by simp [Term.scope])
    (by simp [Term.noParam])
  rw [cbox_var_many hbs] at hconv
  obtain ⟨N₂, hN₂⟩ := hconv
  -- the rules of the division proof
  obtain ⟨N₃, hN₃⟩ := compared_common hS (divRules (2 * S.e + 3)) (hS.rules _ 0 hD1).1
  -- 2. the first scheme, with input
  have hs₁ : (Formula.all (.imp ψ (.imp (cboxDiv S.bew ψ (2 * S.e + 3)) P))).scope = 0 := by
    simp [Formula.scope]; omega
  have hs₂ : (Formula.all (.all (.imp (.eq (.var 1) (.quot (.var 0) (Term.num (2 * S.e + 3))))
      (.imp (cbox S.bew ψ (.var 1) (.var 0)) (cboxDiv S.bew ψ (2 * S.e + 3)))))).scope = 0 := by
    simp [Formula.scope, Term.scope]; omega
  let T₁ : CScheme :=
    .mp (.mp (.spec (.all (.imp ψ (.imp (cboxDiv S.bew ψ (2 * S.e + 3)) P))) N₁) .hole)
      (.mp (.mp (.spec2 (.all (.all (.imp (.eq (.var 1) (.quot (.var 0)
        (Term.num (2 * S.e + 3)))) (.imp (cbox S.bew ψ (.var 1) (.var 0))
          (cboxDiv S.bew ψ (2 * S.e + 3)))))) N₂) (.division N₃)) .nec)
  have hty₁ : T₁.typed S.bew ψ (2 * S.e + 3) = some P := by
    simp [T₁, CScheme.typed, hs₁, hs₂]
  have hval₁ : T₁.valid S (2 * S.e + 3) := ⟨⟨hN₁, trivial⟩, ⟨hN₂, hN₃⟩, trivial⟩
  have hn₁ : (T₁.cost S).n = S.e + 1 := by
    simp [T₁, CScheme.cost, CCost.add]; omega
  have hU₁ := hS.uniform (D := 2 * S.e + 3) (D' := 2) T₁ hψ hψp hD1 (by norm_num) hval₁
    (by rw [hn₁]; omega) hty₁ hP
  simp only [CScheme.internal, hn₁, Nat.add_one_ne_zero, ↓reduceIte] at hU₁
  -- 3. the tail of the fixed point
  have hπ : S.Thm (tailForm (max K₀ (T₁.cutoff S (2 * S.e + 3) 2)) ψ) :=
    cthm_of_taut5 hS (by simp [Formula.scope, Term.scope, iff]; omega)
      (by simp [Formula.noParam, Term.noParam, iff, hψp, hbψp, hbPp, hPp])
      (tautA _ _ _ (cboxDiv S.bew P 2) P _ ψ) (hS.ltMono (le_max_left _ _))
      (hS.ltMono (le_max_right _ _)) hprem hU₁ hfix
  -- 4. the second scheme, without input
  set K' := max K₀ (T₁.cutoff S (2 * S.e + 3) 2)
  obtain ⟨N₄, hN₄⟩ := id hπ
  obtain ⟨N₅, hN₅⟩ := compared_common hS (cmpRules K') (hS.rules 1 K' le_rfl).2
  have hs₃ : (Formula.all (.imp (.lt (Term.num K') (.var 0)) ψ)).scope = 0 :=
    tailForm_scope hψ K'
  let T₂ : CScheme := .mp (.spec (tailForm K' ψ) N₄) (.compare K' N₅)
  have hty₂ : T₂.typed S.bew ψ 1 = some ψ := by
    simp [T₂, CScheme.typed, tailForm, hs₃]
  have hval₂ : T₂.valid S 1 := ⟨hN₄, hN₅⟩
  have hn₂ : (T₂.cost S).n = 0 := by simp [T₂, CScheme.cost, CCost.add]
  have hU₂ := hS.uniform (D := 1) (D' := 2 * S.e + 3) T₂ hψ hψp le_rfl hD1 hval₂
    (by rw [hn₂]; omega) hty₂ hψ
  simp only [CScheme.internal, hn₂, ↓reduceIte] at hU₂
  -- 5. the tail of `P`
  exact ⟨max K' (T₂.cutoff S 1 (2 * S.e + 3)),
    cthm_of_taut5 hS (by simp [Formula.scope, Term.scope, iff]; omega)
      (by simp [Formula.noParam, Term.noParam, iff, hψp, hbψp, hPp])
      (tautB _ _ _ P _ ψ) (hS.ltMono (le_max_left _ _)) (hS.ltMono (le_max_right _ _)) hπ hU₂
      hfix⟩

/-- **Lemma 34** (half-budget closure in the compared calculus). -/
@[headline] theorem lemma34 : Lemma34 :=
  fun _ hS _ _ hP hPp hprem => compared_tail hS hP hPp hprem

end PriorityGames.Lob

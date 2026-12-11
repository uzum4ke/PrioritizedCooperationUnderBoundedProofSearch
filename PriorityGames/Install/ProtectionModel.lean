import PriorityGames.Arith.GoodModel
import PriorityGames.Arith.TemplatePA
import PriorityGames.Install.ProtectionStatement

/-!
# The protection formulas in a model of PA (M24, Appendix C)

The syntactic shape of the frozen formulas of `ProtectionStatement`, and their reading in a
model of PA. The source test holds exactly at the word codes of the model. A return formula at a
frame holds exactly when some step count of the model passes the trace check (`ReturnsM`). The
protection matrix at a budget `k` and a partner code `t` therefore says: if `t` is a word, then
for each nondefault action a counted return of the ladder `L_k` against `t` gives a counted
return of `t` against `L_k`.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialC (IsWord)
open CertProg (checkCP)
open RunProg (trCP)
open LadderProg (ladderP)
open MenuProg (wordsCode)
open StepProg (Mode)
open TrialA (Fn)
open Verifier (verifier verifier_noParam verifier_scope)

/-! ## Shape -/

/-- The two principal return formulas are the return predicates of the closed and of the
contextual mode. -/
theorem principalReturns_mode {m : List Bytes} {R : Formula} (h : R ∈ principalReturns m) :
    ∃ mode : Mode, mode ≠ .padded ∧ R = retFormula mode (verifier false gsC) gsC m := by
  simp only [principalReturns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨.closed, by decide, rfl⟩
  · exact ⟨.contextual, by decide, rfl⟩

/-- A folded conjunction has the shape of its conjuncts. -/
theorem foldr_and_shape {α : Type} (g : α → Formula) (B : ℕ) (l : List α)
    (h : ∀ a ∈ l, (g a).noParam = true ∧ (g a).scope ≤ B) :
    (l.foldr (fun a F => Formula.and (g a) F) (Formula.eq .zero .zero)).noParam = true ∧
      (l.foldr (fun a F => Formula.and (g a) F) (Formula.eq .zero .zero)).scope ≤ B := by
  induction l with
  | nil => simp [Formula.noParam, Formula.scope, Term.noParam, Term.scope]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h a List.mem_cons_self
    obtain ⟨h3, h4⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨by simp [Formula.noParam, h1, h3],
      by simp only [List.foldr_cons, Formula.scope]; exact Nat.max_le.mpr ⟨h2, h4⟩⟩

section Shape

variable {R : Formula}

theorem protectionAt_shape (hRp : R.noParam = true) (hRs : R.scope ≤ 3) (m : List Bytes)
    (a : Bytes) : (protectionAt R m a).noParam = true ∧ (protectionAt R m a).scope ≤ 2 := by
  have hL := ladderName_shape m
  have hp : ∀ t ∈ [ladderName m, Term.var 1, Term.num (Installed.aid a)],
      t.noParam = true ∧ t.scope ≤ 2 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨hL.1, hL.2.trans (by decide)⟩
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨Lob.Term.noParam_num _, (Lob.Term.scope_num _).le.trans (by decide)⟩
  have hq : ∀ t ∈ [Term.var 1, ladderName m, Term.num (Installed.aid a)],
      t.noParam = true ∧ t.scope ≤ 2 := fun t ht => hp t (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    tauto)
  refine ⟨?_, ?_⟩
  · simp only [protectionAt, Formula.noParam, Bool.and_eq_true]
    exact ⟨Lob.Formula.noParam_many hRp fun t ht => (hp t ht).1,
      Lob.Formula.noParam_many hRp fun t ht => (hq t ht).1⟩
  · simp only [protectionAt, Formula.scope]
    exact Nat.max_le.mpr ⟨Lob.Formula.scope_many_le hRs fun t ht => (hp t ht).2,
      Lob.Formula.scope_many_le hRs fun t ht => (hq t ht).2⟩

theorem protectionMatrix_shape (hRp : R.noParam = true) (hRs : R.scope ≤ 3) (m : List Bytes) :
    (protectionMatrix R m).noParam = true ∧ (protectionMatrix R m).scope ≤ 2 := by
  obtain ⟨h1, h2⟩ := foldr_and_shape (protectionAt R m) 2 m.dropLast
    fun a _ => protectionAt_shape hRp hRs m a
  refine ⟨?_, ?_⟩
  · simp only [protectionMatrix, Formula.noParam, Bool.and_eq_true]
    exact ⟨by simp [srcTest, Formula.noParam, Term.noParam], h1⟩
  · simp only [protectionMatrix, Formula.scope]
    exact Nat.max_le.mpr ⟨by simp [srcTest, Formula.scope, Term.scope], h2⟩

theorem uniformProtection_shape (hRp : R.noParam = true) (hRs : R.scope ≤ 3) (m : List Bytes) :
    (uniformProtection R m).noParam = true ∧ (uniformProtection R m).scope = 0 := by
  obtain ⟨h1, h2⟩ := protectionMatrix_shape hRp hRs m
  exact ⟨by rw [uniformProtection, Formula.noParam_foralln, h1],
    by rw [uniformProtection, Formula.scope_foralln]; exact Nat.sub_eq_zero_of_le h2⟩

theorem fixedProtection_shape (hRp : R.noParam = true) (hRs : R.scope ≤ 3) (m : List Bytes)
    (j : ℕ) : (fixedProtection R m j).noParam = true ∧ (fixedProtection R m j).scope = 0 := by
  obtain ⟨h1, h2⟩ := protectionMatrix_shape hRp hRs m
  have hp : ∀ t ∈ [Term.num j, Term.var 0], t.noParam = true ∧ t.scope ≤ 1 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨Lob.Term.noParam_num _, (Lob.Term.scope_num _).le.trans (by decide)⟩
    · exact ⟨rfl, le_rfl⟩
  refine ⟨?_, ?_⟩
  · simp only [fixedProtection, Formula.noParam]
    exact Lob.Formula.noParam_many h1 fun t ht => (hp t ht).1
  · simp only [fixedProtection, Formula.scope]
    exact Nat.sub_eq_zero_of_le (Lob.Formula.scope_many_le h2 fun t ht => (hp t ht).2)

end Shape

/-- The shape of `∃x F → ⊥`, for a formula `F` with one free slot. -/
private theorem imp_ex_shape {X : Formula} (h1 : X.noParam = true) (h2 : X.scope ≤ 1) :
    (Formula.imp (.ex X) .falsum).noParam = true ∧ (Formula.imp (.ex X) .falsum).scope = 0 := by
  have h : X.scope - 1 = 0 := Nat.sub_eq_zero_of_le h2
  exact ⟨by simp [Formula.noParam, h1], by simp [Formula.scope, h]⟩

/-- The consistency sentence is closed and has no template arguments. The verifier formula is
passed to the generic shape lemma by unification, so that its code is never computed. -/
theorem certConsistency_shape : certConsistency.noParam = true ∧ certConsistency.scope = 0 := by
  have hp : ∀ t ∈ [Term.var 0, Term.num (wordnum Formula.falsum.encode)],
      t.noParam = true ∧ t.scope ≤ 1 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨Lob.Term.noParam_num _, (Lob.Term.scope_num _).le.trans (by decide)⟩
  exact imp_ex_shape
    (Lob.Formula.noParam_many (verifier_noParam false gsC) fun t ht => (hp t ht).1)
    (Lob.Formula.scope_many_le (verifier_scope false gsC) fun t ht => (hp t ht).2)

/-! ## Truth in a model of PA -/

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The ladder source of the menu at a budget of the model. -/
noncomputable abbrev ladM (m : List Bytes) (k : M) : M :=
  ladderP.eval ![k, (wordsCode m : M)]

/-- **A counted return in the model**: some step count of the model passes the trace check of
the installed checker of the mode, at the frame `(u, v)` and the action identifier `a`. -/
def ReturnsM (mode : Mode) (m : List Bytes) (u v a : M) : Prop :=
  ∃ n, (trCP mode).eval ![returnDataM (verifier false gsC) gsC m
    (wordnum (retFormula mode (verifier false gsC) gsC m).encode : M) u v, n, a] = 1

/-- Truth of a folded conjunction. -/
theorem sat_foldr_and {α : Type} (ρ : ℕ → M) (g : α → Formula) (l : List α) :
    sat (provOps M gsC) ρ (l.foldr (fun a F => Formula.and (g a) F) (Formula.eq .zero .zero)) ↔
      ∀ a ∈ l, sat (provOps M gsC) ρ (g a) := by
  induction l with
  | nil => simp [sat]
  | cons a l ih => simp [sat, ih]

/-- The source test holds exactly at the word codes of the model. -/
theorem sat_srcTest (ρ : ℕ → M) :
    sat (provOps M gsC) ρ (srcTest (.var 1)) ↔ IsWord (ρ 1) := by
  have h := GoodProg.wordTestP_model (ρ 1)
  simp only [InstProg.wordTestP, Fn.eval_cat, Fn.eval_var, Fn.eval_one,
    Matrix.cons_val_zero] at h
  simp only [srcTest, sat, tval, tval_num, Nat.cast_one, provOps_gsC_cat]
  constructor
  · rintro ⟨hpos, he⟩
    by_contra hw
    rw [h, ite_eq_right hw] at he
    exact hpos.ne he
  · intro hw
    exact ⟨lt_of_lt_of_le one_pos (TrialC.one_le_of_isWord hw), by rw [h, ite_eq_left hw]⟩

/-- A return formula at three terms is a counted return at their values. -/
theorem sat_ret_many (mode : Mode) (m : List Bytes) (ρ : ℕ → M) (u v : Term) (a : ℕ) :
    sat (provOps M gsC) ρ
        ((retFormula mode (verifier false gsC) gsC m).many [u, v, Term.num a]) ↔
      ReturnsM mode m (tval (provOps M gsC) ρ u) (tval (provOps M gsC) ρ v) (a : M) := by
  have hs : (retFormula mode (verifier false gsC) gsC m).scope ≤ [u, v, Term.num a].length :=
    retFormula_scope mode _ gsC m
  rw [sat_many_env _ _ _ _ hs, (retIff graphProvider_gsC M mode _ m).iff_]
  simp only [List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
    tval_num]
  rfl

/-- **The protection matrix in a model**, at the budget in slot zero and the partner code in
slot one. -/
theorem sat_protectionMatrix (mode : Mode) (m : List Bytes) (ρ : ℕ → M) :
    sat (provOps M gsC) ρ (protectionMatrix (retFormula mode (verifier false gsC) gsC m) m) ↔
      (IsWord (ρ 1) → ∀ a ∈ m.dropLast,
        ReturnsM mode m (ladM m (ρ 0)) (ρ 1) (Installed.aid a : M) →
          ReturnsM mode m (ρ 1) (ladM m (ρ 0)) (Installed.aid a : M)) := by
  simp only [protectionMatrix, sat]
  rw [sat_srcTest, sat_foldr_and]
  refine imp_congr Iff.rfl (forall₂_congr fun a _ => ?_)
  simp only [protectionAt, sat, sat_ret_many, ladderName_value, tval]

/-- Protection at every budget, in a model. -/
theorem sat_uniformProtection (mode : Mode) (m : List Bytes) (ρ : ℕ → M) :
    sat (provOps M gsC) ρ (uniformProtection (retFormula mode (verifier false gsC) gsC m) m) ↔
      ∀ t k : M, IsWord t → ∀ a ∈ m.dropLast,
        ReturnsM mode m (ladM m k) t (Installed.aid a : M) →
          ReturnsM mode m t (ladM m k) (Installed.aid a : M) := by
  change (∀ t k : M, sat (provOps M gsC) (cons k (cons t ρ)) (protectionMatrix _ m)) ↔ _
  simp only [sat_protectionMatrix, cons_zero, cons_succ]

/-- Protection at a fixed budget, in a model. -/
theorem sat_fixedProtection (mode : Mode) (m : List Bytes) (j : ℕ) (ρ : ℕ → M) :
    sat (provOps M gsC) ρ (fixedProtection (retFormula mode (verifier false gsC) gsC m) m j) ↔
      ∀ t : M, IsWord t → ∀ a ∈ m.dropLast,
        ReturnsM mode m (ladM m (j : M)) t (Installed.aid a : M) →
          ReturnsM mode m t (ladM m (j : M)) (Installed.aid a : M) := by
  have hs : (protectionMatrix (retFormula mode (verifier false gsC) gsC m) m).scope ≤
      [Term.num j, Term.var 0].length :=
    (protectionMatrix_shape (retFormula_noParam mode _ gsC m) (retFormula_scope mode _ gsC m)
      m).2
  simp only [fixedProtection, sat]
  refine forall_congr' fun t => ?_
  rw [sat_many_env _ _ _ _ hs, sat_protectionMatrix]
  simp only [List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
    tval_num, tval, cons_zero]

/-- For a formula with the checker's truth condition, `∃z vf(z, c̄) → ⊥` says that the checker
accepts no word with the end `c`. Stated for a generic formula, so that the code of the verifier
is never computed. -/
private theorem sat_noCert {vf : Formula} (hV : Verifier.VerifierIff M gsC vf) (c : ℕ)
    (ρ : ℕ → M) :
    sat (provOps M gsC) ρ (.imp (.ex (vf.many [.var 0, Term.num c])) .falsum) ↔
      ¬ ∃ z : M, (checkCP false (TrProg.gsCode gsC)).eval
        ![((wordnum vf.encode : ℕ) : M), z, (c : M)] = 1 := by
  have hs : vf.scope ≤ [Term.var 0, Term.num c].length := hV.scope
  simp only [sat, sat_many_env _ _ _ _ hs, hV.iff, List.map_cons, List.map_nil, envM,
    List.getD_cons_zero, List.getD_cons_succ, tval, tval_num, cons_zero, imp_false]

/-- Consistency of the installed calculus, in a model: the checker accepts no word with the
end `⊥`. -/
theorem sat_certConsistency (ρ : ℕ → M) :
    sat (provOps M gsC) ρ certConsistency ↔
      ¬ ∃ z : M, (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), z,
          (wordnum Formula.falsum.encode : M)] = 1 :=
  sat_noCert (Verifier.verifierIff graphProvider_gsC M) _ ρ

end Model

end PriorityGames.Install

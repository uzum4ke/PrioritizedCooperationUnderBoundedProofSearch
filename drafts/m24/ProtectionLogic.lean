import PriorityGames.Install.ProtectionStatement
import PriorityGames.Arith.TemplatePA

/-!
# The arithmetical protection sentence (M24)

The formula has the intended interpretation in an arbitrary model of PA.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open StepProg (Mode)
open TrialC (IsWord)

private theorem protectionReturn_shape (mode : Mode) (m : List Bytes) :
    (protectionReturn mode m).noParam = true ∧ (protectionReturn mode m).scope ≤ 3 :=
  ⟨retFormula_noParam mode _ _ m, retFormula_scope mode _ _ m⟩

private theorem actionProtection_shape (mode : Mode) (m : List Bytes) (a : Bytes) :
    (actionProtection mode m a).noParam = true ∧ (actionProtection mode m a).scope ≤ 2 := by
  have hR := protectionReturn_shape mode m
  have hL := ladderName_shape m
  have hA : (Term.num (Installed.aid a)).noParam = true ∧
      (Term.num (Installed.aid a)).scope ≤ 2 :=
    ⟨Term.noParam_of_ordinary (Term.ordinary_num _), by simp [Term.scope_num]⟩
  have hs₁ (t : Term) (h : t ∈ [ladderName m, .var 1, Term.num (Installed.aid a)]) :
      t.noParam = true ∧ t.scope ≤ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨hL.1, hL.2.trans (by decide)⟩
    · exact ⟨rfl, le_rfl⟩
    · exact hA
  have hs₂ (t : Term) (h : t ∈ [Term.var 1, ladderName m, Term.num (Installed.aid a)]) :
      t.noParam = true ∧ t.scope ≤ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨hL.1, hL.2.trans (by decide)⟩
    · exact hA
  have h₁ := Formula.noParam_many hR.1 (fun t h => (hs₁ t h).1)
  have h₂ := Formula.noParam_many hR.1 (fun t h => (hs₂ t h).1)
  have h₃ := Formula.scope_many_le (hR.2.trans_eq (by rfl)) (fun t h => (hs₁ t h).2)
  have h₄ := Formula.scope_many_le (hR.2.trans_eq (by rfl)) (fun t h => (hs₂ t h).2)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, Nat.max_le.mpr ⟨h₃, h₄⟩⟩

private theorem sourceCodeTest_shape : sourceCodeTest.noParam = true ∧ sourceCodeTest.scope ≤ 2 := by
  have h := graphOf_props InstProg.wordTestP.graph
  have hs : (graphOf InstProg.wordTestP.graph).scope ≤ [Term.var 1, Term.var 1].length := h.2.2
  constructor
  · exact Bool.and_eq_true_iff.mpr ⟨rfl, Formula.noParam_many h.2.1 (by simp [Term.noParam])⟩
  · exact Nat.max_le.mpr ⟨le_rfl, Formula.scope_many_le hs (by simp [Term.scope])⟩

theorem protectionMatrix_shape (mode : Mode) (m : List Bytes) :
    (protectionMatrix mode m).noParam = true ∧ (protectionMatrix mode m).scope ≤ 2 := by
  have hl (l : List Bytes) :
      (l.foldr (fun a F => Formula.and (actionProtection mode m a) F) (.eq .zero .zero)).noParam =
        true ∧
      (l.foldr (fun a F => Formula.and (actionProtection mode m a) F) (.eq .zero .zero)).scope ≤ 2 := by
    induction l with
    | nil => exact ⟨rfl, by decide⟩
    | cons a l ih =>
      exact ⟨Bool.and_eq_true_iff.mpr ⟨(actionProtection_shape mode m a).1, ih.1⟩,
        Nat.max_le.mpr ⟨(actionProtection_shape mode m a).2, ih.2⟩⟩
  exact ⟨Bool.and_eq_true_iff.mpr ⟨sourceCodeTest_shape.1, (hl _).1⟩,
    Nat.max_le.mpr ⟨sourceCodeTest_shape.2, (hl _).2⟩⟩

theorem uniformProtection_shape (mode : Mode) (m : List Bytes) :
    (uniformProtection mode m).noParam = true ∧ (uniformProtection mode m).scope = 0 := by
  have h := protectionMatrix_shape mode m
  exact ⟨h.1, Nat.sub_eq_zero_of_le h.2⟩

theorem fixedProtection_shape (mode : Mode) (m : List Bytes) (j : ℕ) :
    (fixedProtection mode m j).noParam = true ∧ (fixedProtection mode m j).scope = 0 := by
  have h := protectionMatrix_shape mode m
  have hp (t : Term) (ht : t ∈ [Term.num j, Term.var 0]) : t.noParam = true ∧ t.scope ≤ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨Term.noParam_of_ordinary (Term.ordinary_num _), by simp [Term.scope_num]⟩
    · exact ⟨rfl, le_rfl⟩
  exact ⟨Formula.noParam_many h.1 (fun t ht => (hp t ht).1),
    Nat.sub_eq_zero_of_le (Formula.scope_many_le h.2 (fun t ht => (hp t ht).2))⟩

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The return predicate at numeric model values for its three free slots. -/
def ModelReturns (mode : Mode) (m : List Bytes) (s t a : M) : Prop :=
  sat (provOps M gsC) (envM [s, t, a]) (protectionReturn mode m)

/-- The source test accepts exactly the model's byte strings. -/
theorem sat_sourceCodeTest (ρ : ℕ → M) :
    sat (provOps M gsC) ρ sourceCodeTest ↔ IsWord (ρ 1) := by
  change (0 < ρ 1 ∧ sat (provOps M gsC) ρ
    ((graphOf InstProg.wordTestP.graph).many [.var 1, .var 1])) ↔ _
  rw [show [Term.var 1, Term.var 1] = List.ofFn (fun _ : Fin 1 => Term.var 1) ++
    [Term.var 1] from rfl, sat_programGraph]
  change (0 < ρ 1 ∧ ρ 1 = TrialC.wcat (ρ 1) 1) ↔ _
  constructor
  · rintro ⟨hp, he⟩
    by_contra! hn
    have hz : TrialC.wcat (ρ 1) 1 = 0 := by simp [TrialC.wcat, hn]
    exact hp.ne' (he.trans hz)
  · intro hw
    exact ⟨one_pos.trans_le (TrialC.one_le_of_isWord hw), (TrialC.wcat_one_right hw).symm⟩

/-- The protection matrix compares the two model returns at the actual ladder print. -/
theorem sat_protectionMatrix (mode : Mode) (m : List Bytes) (ρ : ℕ → M) :
    sat (provOps M gsC) ρ (protectionMatrix mode m) ↔ IsWord (ρ 1) →
      ∀ a ∈ m.dropLast,
        ModelReturns mode m (LadderProg.ladderP.eval ![ρ 0, (MenuProg.wordsCode m : M)])
          (ρ 1) (Installed.aid a : M) →
        ModelReturns mode m (ρ 1) (LadderProg.ladderP.eval ![ρ 0, (MenuProg.wordsCode m : M)])
          (Installed.aid a : M) := by
  let s := LadderProg.ladderP.eval ![ρ 0, (MenuProg.wordsCode m : M)]
  have ha (a : Bytes) : sat (provOps M gsC) ρ (actionProtection mode m a) ↔
      ModelReturns mode m s (ρ 1) (Installed.aid a : M) →
        ModelReturns mode m (ρ 1) s (Installed.aid a : M) := by
    have hs := (protectionReturn_shape mode m).2
    simp only [actionProtection, sat, sat_many_env _ _ _ _ hs, List.map_cons, List.map_nil,
      tval, tval_num, ladderName_value, ← s, ModelReturns]
  change (sat (provOps M gsC) ρ sourceCodeTest → sat (provOps M gsC) ρ
    (m.dropLast.foldr (fun a F => .and (actionProtection mode m a) F) (.eq .zero .zero))) ↔ _
  rw [sat_sourceCodeTest]
  have hl (l : List Bytes) :
      sat (provOps M gsC) ρ (l.foldr (fun a F => .and (actionProtection mode m a) F)
        (.eq .zero .zero)) ↔
      ∀ a ∈ l, ModelReturns mode m s (ρ 1) (Installed.aid a : M) →
        ModelReturns mode m (ρ 1) s (Installed.aid a : M) := by
    induction l with
    | nil => simp [sat]
    | cons a l ih => simp only [List.foldr_cons, sat, ha, ih, List.forall_mem_cons]
  rw [hl]

/-- The universal sentence protects every source code and budget in the model. -/
theorem sat_uniformProtection (mode : Mode) (m : List Bytes) :
    sat (provOps M gsC) (fun _ => 0) (uniformProtection mode m) ↔
      ∀ k t : M, IsWord t → ∀ a ∈ m.dropLast,
        ModelReturns mode m (LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : M)])
          t (Installed.aid a : M) →
        ModelReturns mode m t (LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : M)])
          (Installed.aid a : M) := by
  rw [uniformProtection, sat_foralln]
  constructor
  · intro h k t
    let ρ := envM [k,t]
    have hp : ∀ i, 2 ≤ i → ρ i = (0 : M) := by
      intro i hi
      simp [ρ, envM, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
    simpa only [ρ, envM, List.getD_cons_zero, List.getD_cons_succ] using
      (sat_protectionMatrix mode m ρ).mp (h ρ hp)
  · intro h ρ _
    exact (sat_protectionMatrix mode m ρ).mpr (h (ρ 0) (ρ 1))

end Model

end PriorityGames.Install

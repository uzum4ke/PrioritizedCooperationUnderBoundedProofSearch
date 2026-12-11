import PriorityGames.Arith.BaseNodeModel
import PriorityGames.Install.ProtectionModel

/-!
# Certificate consistency implies payload consistency (M24, Appendix C)

The consistency sentence of M24 is stated for the installed calculus `S_*`: no closed certificate
has the end `⊥`. The Hilbert calculus of Appendix B is the payload calculus of the base nodes of
`S_*`. This file proves in PA that consistency of `S_*` implies consistency of the payload
calculus.

The proof works in an arbitrary model of PA. A payload of the model that derives `⊥` is wrapped
into a base node word with the end `⊥` (`CertProg.baseWordM`). The checker program accepts this
word (`CertProg.accept_base`), so the word is a closed certificate of `⊥`.

* `payloadConsistency_shape`, `sat_payloadConsistency`: the shape and the truth condition of the
  payload consistency sentence.
* `certPayloadConsistency`: the claim `CertPayloadConsistency`.

The verifier formula only meets generic lemmas, by unification, so that its code is never
computed.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (checkCP)
open TrialA (Fn)
open Verifier (verifier verifier_noParam verifier_scope)

/-- The shape of `∃x F → ⊥`, for a formula `F` with one free slot. -/
private theorem imp_ex_shape {X : Formula} (h1 : X.noParam = true) (h2 : X.scope ≤ 1) :
    (Formula.imp (.ex X) .falsum).noParam = true ∧ (Formula.imp (.ex X) .falsum).scope = 0 := by
  have h : X.scope - 1 = 0 := Nat.sub_eq_zero_of_le h2
  exact ⟨by simp [Formula.noParam, h1], by simp [Formula.scope, h]⟩

/-- The shape of an implication between closed formulas, for generic formulas. -/
private theorem imp_closed_shape {A B : Formula} (hAp : A.noParam = true) (hAs : A.scope = 0)
    (hBp : B.noParam = true) (hBs : B.scope = 0) :
    (Formula.imp A B).noParam = true ∧ (Formula.imp A B).scope = 0 := by
  simp [Formula.scope, Formula.noParam, hAp, hAs, hBp, hBs]

/-- The payload consistency sentence is closed and has no template arguments. -/
theorem payloadConsistency_shape :
    payloadConsistency.noParam = true ∧ payloadConsistency.scope = 0 := by
  have hp : ∀ t ∈ [Term.var 0, Term.num (wordnum Formula.falsum.encode), Term.num 1],
      t.noParam = true ∧ t.scope ≤ 1 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨Lob.Term.noParam_num _, (Lob.Term.scope_num _).le.trans (by decide)⟩
    · exact ⟨Lob.Term.noParam_num _, (Lob.Term.scope_num _).le.trans (by decide)⟩
  exact imp_ex_shape
    (Lob.Formula.noParam_many (graphOf_props PayloadProg.payloadP.graph).2.1
      fun t ht => (hp t ht).1)
    (Lob.Formula.scope_many_le (graphOf_props PayloadProg.payloadP.graph).2.2
      fun t ht => (hp t ht).2)

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Truth of an implication, for generic formulas. -/
private theorem sat_imp_iff (ρ : ℕ → M) (A B : Formula) :
    sat (provOps M gsC) ρ (.imp A B) ↔
      (sat (provOps M gsC) ρ A → sat (provOps M gsC) ρ B) := Iff.rfl

/-- Truth of the graph of a program with two inputs, at three terms. -/
private theorem sat_graph₂ (o : Ops M) (ρ : ℕ → M) (p : Fn 2) (a b c : Term) :
    sat o ρ ((graphOf p.graph).many [a, b, c]) ↔
      tval o ρ c = p.eval ![tval o ρ a, tval o ρ b] := by
  rw [sat_many_env _ _ _ _ (graphOf_props p.graph).2.2, sat_graphOf, Fn.graph_iff]
  let arg := envM (List.map (tval o ρ) [a, b, c])
  have hArg : (fun i : Fin 2 => arg i) = ![tval o ρ a, tval o ρ b] := by
    funext i
    fin_cases i <;> rfl
  change tval o ρ c = p.eval (fun i : Fin 2 => arg i) ↔ _
  rw [hArg]

/-- Consistency of the payload calculus, in a model: the payload program accepts no payload
for `⊥`. -/
theorem sat_payloadConsistency (ρ : ℕ → M) :
    sat (provOps M gsC) ρ payloadConsistency ↔
      ¬ ∃ x : M, PayloadProg.payloadP.eval
        ![x, ((wordnum Formula.falsum.encode : ℕ) : M)] = 1 := by
  have key (x : M) : sat (provOps M gsC) (cons x ρ)
      ((graphOf PayloadProg.payloadP.graph).many
        [.var 0, Term.num (wordnum Formula.falsum.encode), Term.num 1]) ↔
      PayloadProg.payloadP.eval ![x, ((wordnum Formula.falsum.encode : ℕ) : M)] = 1 := by
    rw [sat_graph₂]
    simp only [tval, tval_num, cons_zero, Nat.cast_one]
    exact eq_comm
  simp only [payloadConsistency, sat, key, imp_false]

/-- The end `⊥` is its own translation and its own lowering, also for the programs in a model. -/
private theorem lower_tr_falsum :
    AttrProg.lowerP.eval ![TrProg.trP.eval ![((wordnum Formula.falsum.encode : ℕ) : M),
      ((TrProg.gsCode gsC : ℕ) : M)]] = ((wordnum Formula.falsum.encode : ℕ) : M) := by
  rw [← InstProg.eval_cast₂, TrProg.trP_nat, ← InstProg.eval_cast₁, AttrProg.lowerP_nat]
  rfl

end Model

/-- **Certificate consistency implies payload consistency** (Appendix C): PA proves that
consistency of the installed calculus `S_*` implies consistency of the Hilbert calculus of
Appendix B. A payload for `⊥` is the payload of a base node with the end `⊥`. -/
@[headline] theorem certPayloadConsistency : CertPayloadConsistency := by
  unfold CertPayloadConsistency
  obtain ⟨hp, hs⟩ := imp_closed_shape certConsistency_shape.1 certConsistency_shape.2
    payloadConsistency_shape.1 payloadConsistency_shape.2
  refine paThm_tr_of_sat graphProvider_gsC hp hs fun M _ _ => ?_
  rw [sat_imp_iff, sat_certConsistency, sat_payloadConsistency]
  rintro hcon ⟨x, hx⟩
  refine hcon ⟨CertProg.baseWordM ((wordnum Formula.falsum.encode : ℕ) : M) x, ?_⟩
  exact CertProg.accept_base (gsC := TrProg.gsCode gsC) (vf := verifier false gsC)
    (G := .falsum) (verifier_noParam false gsC) (verifier_scope false gsC) rfl rfl
    (by rw [lower_tr_falsum, hx]; exact _root_.one_ne_zero)

end PriorityGames.Install

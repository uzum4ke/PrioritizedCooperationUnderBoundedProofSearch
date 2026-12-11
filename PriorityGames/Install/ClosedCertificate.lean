import PriorityGames.Install.Concrete
import PriorityGames.Lob.BoundedTransform

/-!
# Transforming an accepted closed word in the concrete installation (M22c and M22d)

The fixed logical implication yields the same specialization and modus ponens scheme for
every input certificate. The model form of uniform acceptance supplies the word and its bound.
-/

namespace PriorityGames.Install

open PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open PriorityGames.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (checkCP atM)
open Verifier (verifier verifier_noParam verifier_scope)
open TrialC (wlen)

/-- In a model of PA, the half-budget bound implies the full-budget bound. -/
theorem model_half_le {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : M) :
    k / 2 ≤ k := calc
  k / 2 = 1 * (k / 2) := (one_mul _).symm
  _ ≤ 2 * (k / 2) := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  _ ≤ k := Arithmetic.mul_div_le k 2

/-- A fixed logical implication sends a half-budget input to an accepted full-budget word
beyond the cutoff of its scheme. -/
theorem closed_transform_model (m : List Bytes) {P Q : Formula}
    (hs : (Formula.imp P Q).scope ≤ 1) (hn : (Formula.imp P Q).noParam = true)
    (ht : PropTaut (.imp P Q)) :
    ∃ K : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w : M,
      (K : M) < k → wlen w ≤ k / 2 →
      (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w, atM P k] = 1 →
      ∃ w' : M, wlen w' ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w', atM Q k] = 1 := by
  let d := dC m
  obtain ⟨p, hp, hm⟩ := Lob.implication_scheme (certLaws_dC m) hs hn ht
  let S := Scheme.mp (.spec (.word (baseWord (.all (.imp P Q)) p))) .hole
  have hS : S.typed d.vf d.gs P 2 = some Q := hp
  have hcount : (S.printer d.vf d.gs P 2).lam.m = 1 := hm
  have hmult : (S.printer d.vf d.gs P 2).lam.m * 1 < 2 := by rw [hcount]; decide
  have hP : P.noParam = true := (Bool.and_eq_true_iff.mp hn).1
  have hscope : P.scope ≤ 1 := (Nat.max_le.mp hs).1
  refine ⟨S.cutoff d.vf d.gs P 2 1, fun M _ _ k w hK hlen hcheck => ?_⟩
  obtain ⟨hw, hentry⟩ := CertProg.input_leaf hcheck
  obtain ⟨hl, hc⟩ := CertProg.scheme_accept (D := 2) (D' := 1)
    (verifier_noParam false gsC) (verifier_scope false gsC) hP hscope (by decide) le_rfl
    S hmult hS hw hK (fun _ => ⟨hentry, hlen⟩)
  exact ⟨_, by simpa using hl, hc⟩

end PriorityGames.Install

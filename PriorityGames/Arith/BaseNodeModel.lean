import PriorityGames.Arith.EntryModel
import PriorityGames.Arith.PayloadProg

/-!
# Base nodes inside a model (M24, Appendix C)

A base node of a certificate carries its end and a payload of the Hilbert calculus of
Appendix B. In a model of `IΣ₁` the payload may be a nonstandard word. This file prints the base
node word from an end and a payload of the model and computes its entry in the checker table:
the node is accepted exactly as in the standard model, by the payload program on the decoded
payload.

* `PayloadProg.payloadP_wlen_zero`: the payload program rejects a code of length zero. A code
  of the model that is not a word has length zero, so an accepted payload is a word.
* `CertProg.baseWordM`, `CertProg.entry_base`: the base node word and its entry.
* `CertProg.accept_base`: the checker program accepts the base node word of an accepted payload.
-/

namespace PriorityGames.Arith

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open TrProg (gsCode)

namespace PayloadProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- **The payload program rejects a code of length zero**: the records loop makes no step, and
the empty state holds no line. -/
theorem payloadP_wlen_zero {x L : V} (h : wlen x = 0) : payloadP.eval ![x, L] = 0 := by
  simp [payloadP, linesG, newSt, h]

/-- An accepted payload is a word of the model. -/
theorem isWord_of_payloadP {x L : V} (h : payloadP.eval ![x, L] ≠ 0) : IsWord x := by
  by_contra hx
  exact h (payloadP_wlen_zero (by simp [wlen, hx]))

end PayloadProg

namespace CertProg

open WireProg HexProg SubstProg TableProg InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The word of a base node: tag `0`, the end field, then the payload field. -/
noncomputable def baseWordM (F pl : V) : V :=
  wcat ((wordnum b!"0" : ℕ) : V) (wcat (xfieldM F) (xfieldM pl))

/-- The base node word is a word, whatever its two fields hold. -/
theorem baseWordM_word (F pl : V) : IsWord (baseWordM F pl) ∧
    wlen (baseWordM F pl) = 1 + (2 * wlen F + 1) + (2 * wlen pl + 1) := by
  have h1 : IsWord ((wordnum [48] : ℕ) : V) ∧ wlen ((wordnum [48] : ℕ) : V) = 1 := by
    simpa using isWord_cast (V := V) [48]
  have hX := xfieldM_word F
  have hP := xfieldM_word pl
  have e1 := hX.1.wcat hP.1
  have e2 := h1.1.wcat e1.1
  refine ⟨e2.1, ?_⟩
  rw [baseWordM, e2.2, e1.2, h1.2, hX.2, hP.2]
  ring

theorem dispM_48 (x T y : V) : dispM x T ⟪48, y⟫ = b48P.eval ![x, T, y] := by
  simp [dispM, dispP]

/-- **A base node** on its payload field: the payload program accepts the decoded payload at the
lowered translation of the end. -/
theorem b48P_fwd {W v g T F p q pl : V} (hH1 : hexFieldM W p = ⟪q, pl⟫ + 1)
    (hpay : PayloadProg.payloadP.eval
      ![pl, AttrProg.lowerP.eval ![TrProg.trP.eval ![F, g]]] ≠ 0) :
    b48P.eval ![⟪W, ⟪v, g⟫⟫, T, ⟪F, p⟫] = ⟪q, F⟫ + 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → V, u = ![⟪W, ⟪v, g⟫⟫, T, ⟪F, p⟫] := ⟨_, rfl⟩
  rw [← hu]
  have hW : π₁ (u 0) = W := by subst hu; exact pi₁_pair _ _
  have hF : bF.eval u = F := by subst hu; exact pi₁_pair _ _
  have hp : π₂ (u 2) = p := by subst hu; exact pi₂_pair _ _
  have hG : bGS.eval u = g := by
    subst hu
    simp [bGS]
  have e1 : bH1.eval u = ⟪q, pl⟫ + 1 := by rw [ev_bH1, hW, hp, hH1]
  have eR : (resC (.fst (.sub bH1 .one)) bF : Fn 3).eval u = ⟪q, F⟫ + 1 := by
    rw [resC, Fn.eval_add, Fn.eval_pr, ev_fst_pred bH1 e1, hF, Fn.eval_one]
  have ePay : (Fn.call₂ PayloadProg.payloadP (.snd (.sub bH1 .one))
      (.call₁ AttrProg.lowerP (.call₂ TrProg.trP bF bGS)) : Fn 3).eval u ≠ 0 := by
    rw [Fn.eval_call₂, ev_snd_pred bH1 e1, Fn.eval_call₁, Fn.eval_call₂, hF, hG]
    exact hpay
  simp only [b48P, Fn.eval_ite, e1, eR, ePay, succ_ne_zero_model, ↓reduceIte]

/-- **The base node**: from the end field and the payload field. -/
theorem base_node {W v g f e t q pl c : V} (htag : byteM W e = 48)
    (hend : hexFieldM W (e + 1) = ⟪t, c⟫ + 1) (hacc : acceptM c ≠ 0) (hcl : instM c 0 = c)
    (hpl : hexFieldM W t = ⟪q, pl⟫ + 1)
    (hpay : PayloadProg.payloadP.eval
      ![pl, AttrProg.lowerP.eval ![TrProg.trP.eval ![c, g]]] ≠ 0) :
    nthM e (tabM (f + 1) ⟪W, ⟪v, g⟫⟫) = ⟪q, c⟫ + 1 := by
  rw [nthM_tabM_succ_node hend (by rw [htag]) (by rw [htag]; norm_num) hacc hcl, htag, dispM_48]
  exact b48P_fwd hpl hpay

/-- **The entry of a base node word.** It has no children, so it needs no fuel. -/
theorem entry_base {W v g f a pl c : V} (hc : IsWord c) (hpl : IsWord pl)
    (hacc : acceptM c ≠ 0) (hcl : instM c 0 = c)
    (hpay : PayloadProg.payloadP.eval
      ![pl, AttrProg.lowerP.eval ![TrProg.trP.eval ![c, g]]] ≠ 0)
    (hW : HasAt W (baseWordM c pl) a) :
    nthM a (tabM (f + 1) ⟪W, ⟪v, g⟫⟫) = ⟪a + wlen (baseWordM c pl), c⟫ + 1 := by
  have hP := xfieldM_word pl
  have hL := (baseWordM_word c pl).2
  rw [baseWordM] at hW
  obtain ⟨htag, hW1⟩ := hasAt_tag hW (isWord_wcat (xfieldM_word c).1 hP.1)
  obtain ⟨hend, hW2⟩ := hasAt_field hW1 hc hP.1
  have hfield := hexFieldM_hasAt hpl hW2
  have hq : a + 1 + (2 * wlen c + 1) + (2 * wlen pl + 1) = a + wlen (baseWordM c pl) := by
    rw [hL]
    ring
  rw [← hq]
  exact base_node (by rw [htag]; simp) hend hacc hcl hfield hpay

/-- **Acceptance of a base node word.** For a verifier code without template arguments and a
standard closed end `G`, the checker program accepts the base node word of every payload that
the payload program accepts at the lowered translation of `G`. -/
theorem accept_base {gsC : ℕ} {vf G : Formula} (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hG : G.noParam = true) (hGs : G.scope = 0) {pl : V}
    (hpay : PayloadProg.payloadP.eval ![pl, AttrProg.lowerP.eval
      ![TrProg.trP.eval ![((wordnum G.encode : ℕ) : V), (gsC : V)]]] ≠ 0) :
    (checkCP false gsC).eval ![((wordnum vf.encode : ℕ) : V),
      baseWordM ((wordnum G.encode : ℕ) : V) pl, ((wordnum G.encode : ℕ) : V)] = 1 := by
  have hpl := PayloadProg.isWord_of_payloadP hpay
  have hc := (isWord_cast (V := V) G.encode).1
  have hcl : instM ((wordnum G.encode : ℕ) : V) 0 = ((wordnum G.encode : ℕ) : V) := by
    have h := instM_atM_zero (V := V) hG (hGs.trans_le (Nat.zero_le 1)) 0
    rwa [atM_closed hGs] at h
  have hW := baseWordM_word ((wordnum G.encode : ℕ) : V) pl
  have h := entry_base (v := ((wordnum vf.encode : ℕ) : V))
    (f := wlen (baseWordM ((wordnum G.encode : ℕ) : V) pl)) hc hpl (acceptM_cast_ne hG) hcl hpay
    (hasAt_self (baseWordM ((wordnum G.encode : ℕ) : V) pl))
  rw [zero_add] at h
  exact accept_of_entry hvf hvs hW.1 hc h

end CertProg

end PriorityGames.Arith

import PriorityGames.Arith.DecodeSound
import PriorityGames.Arith.LadderRun
import PriorityGames.Arith.ReturnFunctional
import PriorityGames.Install.ProtectionModel

/-!
# Protection at a fixed budget is provable (M24, Appendix C)

For a good menu, either principal checker and each standard budget `j`, PA proves
`∀ t, Prot_{D,j}(t)`. The proof works in an arbitrary model of PA, with an arbitrary word `t` of
the model as the partner; `t` may be nonstandard.

Suppose the ladder `L_j` returns a nondefault action `a` against `t` in the model. The budget is
standard, so each scan of the ladder runs over finitely many standard words
(`RunProg.iterM_ladder_standard`). Either the run halts with the default action, which is not
`a`, or some standard word decodes at a nondefault stage `i` to the joint goal
`R(L_j, t, a_i) ∧ R(t, L_j, a_i)`, with the name of `t` in its slots. A decoded end is true in
the model (`soundEnd_decode`), and truth depends only on the code (`sat_of_code_eq`). Hence both
returns hold in the model. A run halts with one action only, so `a_i = a`, and `t` returns `a`
against `L_j`.

The argument is the same for the closed and for the contextual checker.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Interpreter
open PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC (IsWord wcat isWord_cast isWord_wcat)
open InstProg (fPrintM numcodeM isWord_fPrintM)
open ReadProg (ReadBlock)
open TextModel (wcat_suffix_inj)
open RunProg (trCP iterM)
open LadderProg (ladderP)
open MenuProg (wordsCode)
open StepProg (Mode)
open Verifier (verifier)

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A true end whose code is the print of a conjunction of two prints: both prints are true at
the values of their slots. The three slot lists may differ. -/
private theorem sat_of_conj_code {bs bs₁ bs₂ : List (M × M)} {e R₁ R₂ : Formula}
    (hbs : GoodSlots bs) (hbs₁ : GoodSlots bs₁) (hbs₂ : GoodSlots bs₂)
    (hn : e.noParam = true) (hn₁ : R₁.noParam = true) (hn₂ : R₂.noParam = true)
    (hs : e.scope ≤ bs.length) (hs₁ : R₁.scope ≤ bs₁.length) (hs₂ : R₂.scope ≤ bs₂.length)
    (hcode : fPrintM (slots bs) 0 e = wcat ((wordnum [52] : ℕ) : M)
      (wcat (fPrintM (slots bs₁) 0 R₁) (fPrintM (slots bs₂) 0 R₂)))
    (hsat : sat (provOps M gsC) (envM (vals bs)) e) :
    sat (provOps M gsC) (envM (vals bs₁)) R₁ ∧ sat (provOps M gsC) (envM (vals bs₂)) R₂ := by
  have hX := ReadProg.readBlock_fPrintM hbs₁.readSlots 0 R₁ hn₁
  have hY := isWord_fPrintM hbs₂.wordSlots 0 R₂
  have htag : (ftag e : M) = 52 := by
    rw [← byteM_fPrintM hbs.wordSlots 0 hn, hcode]
    simpa using byteM_tagged (52 : UInt8) (isWord_wcat hX.1 hY)
  have htag' : ftag e = 52 := by exact_mod_cast htag
  cases e with
  | and l r =>
    obtain ⟨hnl, hnr⟩ : l.noParam = true ∧ r.noParam = true := Bool.and_eq_true_iff.mp hn
    simp only [Formula.scope] at hs
    simp only [sat] at hsat
    simp only [fPrintM] at hcode
    have hP := ReadProg.readBlock_fPrintM hbs.readSlots 0 l hnl
    have hQ := isWord_fPrintM hbs.wordSlots 0 r
    have h1 := wcat_suffix_inj (isWord_cast _).1 (isWord_wcat hP.1 hQ) (isWord_wcat hX.1 hY)
      hcode
    obtain ⟨hl, hr⟩ := ReadBlock.prefix_unique hP hX hQ hY h1
    exact ⟨(sat_of_code_eq l hbs hbs₁ hnl hn₁ (le_of_max_le_left hs) hs₁ hl).mp hsat.1,
      (sat_of_code_eq r hbs hbs₂ hnr hn₂ (le_of_max_le_right hs) hs₂ hr).mp hsat.2⟩
  | _ => simp [ftag] at htag'

/-- **Protection at a standard budget, in a model.** If the ladder `L_j` returns a nondefault
action against a word `t` of the model, then `t` returns that action against `L_j`. The verifier
is a parameter: only erasure is used. -/
theorem ladder_protected_fixed {vf : Formula}
    (hvf : ∀ {w : Bytes} {e : Formula}, decode w vf gsC false = some e → paThm (tr gsC e))
    {mode : Mode} (hmode : mode ≠ .padded) {m : List Bytes}
    (hm : Installed.menugood m = true) (j : ℕ) {t : M} (ht : IsWord t) {a : Bytes}
    (ha : a ∈ m.dropLast)
    (hret : ∃ n, (trCP mode).eval ![returnDataM vf gsC m
      (wordnum (retFormula mode vf gsC m).encode : M)
      (ladderP.eval ![(j : M), (wordsCode m : M)]) t, n, (Installed.aid a : M)] = 1) :
    ∃ n, (trCP mode).eval ![returnDataM vf gsC m
      (wordnum (retFormula mode vf gsC m).encode : M) t
      (ladderP.eval ![(j : M), (wordsCode m : M)]), n, (Installed.aid a : M)] = 1 := by
  have hRn : (retFormula mode vf gsC m).noParam = true := retFormula_noParam mode vf gsC m
  have hRs : (retFormula mode vf gsC m).scope ≤ 3 := retFormula_scope mode vf gsC m
  have hs : IsWord (ladderP.eval ![(j : M), (wordsCode m : M)]) := by
    rw [ladderP_template]
    exact templatePrintP_word _ _
  have hne : m ≠ [] := by
    rintro rfl
    simp at ha
  have ham : a ∈ m := List.mem_of_mem_dropLast ha
  obtain ⟨n, hn⟩ := hret
  have hhalt := halt_of_count mode hn
  have hlad := RunProg.iterM_ladder_standard (V := M) mode vf (retFormula mode vf gsC m) gsC m
    hm hne j t
  rcases hlad with ⟨i, hi, w, -, hd⟩ | ⟨n', hn'⟩
  · -- A standard word decodes to the joint goal of the nondefault stage `i`.
    have hil : i < m.length := by omega
    have hgoal := GoalProg.eventgoalP_joint_ladder (V := M) (List.getElem_mem hil)
      (wordnum (retFormula mode vf gsC m).encode : M)
      (ladderP.eval ![(j : M), (wordsCode m : M)]) t
    have hsound := soundEnd_decode (M := M) hvf hmode w hs ht
    simp only [returnDataM, pi₁_pair, pi₂_pair] at hd
    rw [hgoal] at hd
    rw [hd, GoalProg.queryJP_model _ (InstProg.fNoParam_of_noParam hRn)] at hsound
    rcases hsound with h0 | ⟨bs, e, hbs, hen, hes, hcode, hsat⟩
    · exact absurd h0 (ne_of_gt (lt_of_lt_of_le one_pos le_add_self))
    have hb₁ : GoodSlots [(NameProg.nameM (ladderP.eval ![(j : M), (wordsCode m : M)]),
        ladderP.eval ![(j : M), (wordsCode m : M)]), (NameProg.nameM t, t),
        (numcodeM (Installed.aid m[i] : M), (Installed.aid m[i] : M))] :=
      ((goodSlots_nil.cons (goodBlock_numcodeM _)).cons (goodBlock_nameM ht)).cons
        (goodBlock_nameM hs)
    have hb₂ : GoodSlots [(NameProg.nameM t, t),
        (NameProg.nameM (ladderP.eval ![(j : M), (wordsCode m : M)]),
          ladderP.eval ![(j : M), (wordsCode m : M)]),
        (numcodeM (Installed.aid m[i] : M), (Installed.aid m[i] : M))] :=
      ((goodSlots_nil.cons (goodBlock_numcodeM _)).cons (goodBlock_nameM hs)).cons
        (goodBlock_nameM ht)
    obtain ⟨h₁, h₂⟩ := sat_of_conj_code hbs hb₁ hb₂ hen hRn hRn hes hRs hRs
      (add_right_cancel hcode).symm hsat
    have h₁' := ((retIff graphProvider_gsC M mode vf m).iff_ _).mp h₁
    have h₂' := ((retIff graphProvider_gsC M mode vf m).iff_ _).mp h₂
    change ∃ n, (trCP mode).eval ![returnDataM vf gsC m
      (wordnum (retFormula mode vf gsC m).encode : M)
      (ladderP.eval ![(j : M), (wordsCode m : M)]) t, n, (Installed.aid m[i] : M)] = 1 at h₁'
    change ∃ n, (trCP mode).eval ![returnDataM vf gsC m
      (wordnum (retFormula mode vf gsC m).encode : M) t
      (ladderP.eval ![(j : M), (wordsCode m : M)]), n, (Installed.aid m[i] : M)] = 1 at h₂'
    obtain ⟨n₁, hn₁⟩ := h₁'
    have hu : (Installed.aid a : M) = (Installed.aid m[i] : M) :=
      RunProg.halt_unique mode hhalt (halt_of_count mode hn₁)
    rw [hu]
    exact h₂'
  · -- The run halts with the default action, which is not `a`.
    exfalso
    have hcast : (Installed.aid a : M) = (Installed.aid (m.getLast hne) : M) :=
      RunProg.halt_unique mode hhalt hn'
    have haid : Installed.aid a = Installed.aid (m.getLast hne) := Nat.cast_injective hcast
    have hEq : a = m.getLast hne := Installed.aid_injOn hm ham (List.getLast_mem hne) haid
    have hnd : (m.dropLast ++ [m.getLast hne]).Nodup := by
      rw [List.dropLast_append_getLast hne]
      exact Installed.nodup_of_menugood hm
    exact (List.nodup_append.mp hnd).2.2 a ha _ (List.mem_singleton.mpr rfl) hEq

end Model

/-- **Protection at each fixed budget is provable in PA** (Appendix C), for the closed and the
contextual principal checker: for every good menu and every standard budget `j`, PA proves
`∀ t, Prot_{D,j}(t)`. -/
@[headline] theorem fixedProtection_provable : FixedProtection := by
  intro m hm R hR j
  obtain ⟨mode, hmode, rfl⟩ := principalReturns_mode hR
  obtain ⟨hp, hs⟩ := fixedProtection_shape (retFormula_noParam mode _ gsC m)
    (retFormula_scope mode _ gsC m) m j
  refine paThm_tr_of_sat graphProvider_gsC hp hs fun M _ _ => ?_
  rw [sat_fixedProtection]
  intro t ht a ha hret
  exact ladder_protected_fixed (vf := verifier false gsC)
    (fun h => Verifier.decode_paThm graphProvider_gsC h) hmode hm j ht ha hret

end PriorityGames.Install

import PriorityGames.Arith.ElabProg
import PriorityGames.Arith.StepProg
import PriorityGames.Arith.ValueSlots

/-!
# Decoded ends are true in a model of PA (M24, Appendix C)

A standard certificate word is decoded in a model of PA at a frame whose partner may be a
nonstandard word. The result is `0`, or one plus a code. This file proves that the code is then
the print of a standard formula over valued slots, and that the formula is true at the values
(`SoundEnd`).

* The closed decoder gives the code of a standard sentence, which PA proves (erasure), so it is
  true in the model.
* Each contextual instruction preserves the property: a specialization adds a slot (the name of
  the source, the name of the partner, or the numeral of the source's budget, each with its
  value); a discharge keeps the consequent only when the evaluator finds the atom true, and the
  evaluator computes the value of a printed term (`tevalM_tPrintM`); a projection keeps the first
  conjunct. Every other case returns `0`.

This is the manuscript's "elaboration commutes with standard evaluation", in the form that the
fixed-budget protection proof uses.
-/

namespace PriorityGames.Arith

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC (IsWord wlen wcat byteM isWord_cast isWord_wcat wlen_wcat wcat_assoc wcat_cast
  byteM_wcat_left byteM_wcat_right)
open InstProg (fPrintM tPrintM numcodeM WordSlots isWord_fPrintM isWord_tPrintM fPrintM_succ)
open ReadProg (ReadBlock optW)
open ValueProg (tevalM)
open StepProg (Mode)

/-! ## Bytes of a printed formula -/

section Words

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem wlen_tagged_pos (b : UInt8) {X : V} (hX : IsWord X) :
    0 < wlen (wcat ((wordnum [b] : ℕ) : V) X) := by
  have hl : wlen ((wordnum [b] : ℕ) : V) = 1 := by simpa using (isWord_cast (V := V) [b]).2
  rw [wlen_wcat (isWord_cast [b]).1 hX, hl]
  exact lt_of_lt_of_le one_pos le_self_add

/-- A printed formula is not the empty word. -/
theorem wlen_fPrintM_pos {L : List (Option V)} (hL : WordSlots L) (n : ℕ) {e : Formula}
    (he : e.noParam = true) : 0 < wlen (fPrintM L n e) := by
  cases e with
  | eq a b =>
    simpa [fPrintM] using
      wlen_tagged_pos 48 (isWord_wcat (isWord_tPrintM hL n a) (isWord_tPrintM hL n b))
  | lt a b =>
    simpa [fPrintM] using
      wlen_tagged_pos 49 (isWord_wcat (isWord_tPrintM hL n a) (isWord_tPrintM hL n b))
  | falsum =>
    have h : wlen (fPrintM L n .falsum) = ((1 : ℕ) : V) := (isWord_cast (V := V) [50]).2
    rw [h]
    simp
  | imp p q =>
    simpa [fPrintM] using
      wlen_tagged_pos 51 (isWord_wcat (isWord_fPrintM hL n p) (isWord_fPrintM hL n q))
  | and p q =>
    simpa [fPrintM] using
      wlen_tagged_pos 52 (isWord_wcat (isWord_fPrintM hL n p) (isWord_fPrintM hL n q))
  | or p q =>
    simpa [fPrintM] using
      wlen_tagged_pos 53 (isWord_wcat (isWord_fPrintM hL n p) (isWord_fPrintM hL n q))
  | all p => simpa [fPrintM] using wlen_tagged_pos 54 (isWord_fPrintM hL (n + 1) p)
  | ex p => simpa [fPrintM] using wlen_tagged_pos 55 (isWord_fPrintM hL (n + 1) p)
  | param j => simp [Formula.noParam] at he

/-- The first byte of a printed formula differs from every number that is not its tag. -/
theorem byteM_fPrintM_ne {L : List (Option V)} (hL : WordSlots L) (n : ℕ) {e : Formula}
    (he : e.noParam = true) {k : ℕ} (hk : ftag e ≠ k) : byteM (fPrintM L n e) 0 ≠ (k : V) := by
  rw [byteM_fPrintM hL n he]
  exact_mod_cast hk

/-- The second byte of a printed implication is the tag of its antecedent. -/
theorem byteM_imp_one {L : List (Option V)} (hL : WordSlots L) {p q : Formula}
    (hp : p.noParam = true) : byteM (fPrintM L 0 (.imp p q)) 1 = (ftag p : V) := by
  have h51 := isWord_cast (V := V) [51]
  have hl : wlen ((wordnum [51] : ℕ) : V) = 1 := by simpa using h51.2
  have hX := isWord_fPrintM hL 0 p
  have hQ := isWord_fPrintM hL 0 q
  have hpos := wlen_fPrintM_pos hL 0 hp
  have h1 := byteM_wcat_right h51.1 (isWord_wcat hX hQ) (i := 0)
    (by rw [wlen_wcat hX hQ]; exact lt_of_lt_of_le hpos le_self_add)
  rw [hl, add_zero] at h1
  simp only [fPrintM]
  rw [h1, byteM_wcat_left hX hQ hpos, byteM_fPrintM hL 0 hp]

/-- The second byte of a printed implication differs from every number that is not the tag of
its antecedent. -/
theorem byteM_imp_one_ne {L : List (Option V)} (hL : WordSlots L) {p q : Formula}
    (hp : p.noParam = true) {k : ℕ} (hk : ftag p ≠ k) :
    byteM (fPrintM L 0 (.imp p q)) 1 ≠ (k : V) := by
  rw [byteM_imp_one hL hp]
  exact_mod_cast hk

/-- The print of an implication with an atomic antecedent, with the two tags together. -/
private theorem imp_atom_code (j : UInt8) {A B Q : V} (hA : IsWord A) (hB : IsWord B)
    (hQ : IsWord Q) :
    wcat ((wordnum [51] : ℕ) : V) (wcat (wcat ((wordnum [j] : ℕ) : V) (wcat A B)) Q) =
      wcat ((wordnum [51, j] : ℕ) : V) (wcat A (wcat B Q)) := by
  have h51 := (isWord_cast (V := V) [51]).1
  have hj := (isWord_cast (V := V) [j]).1
  have hAB := isWord_wcat hA hB
  rw [wcat_assoc hj hAB hQ, ← wcat_assoc h51 hj (isWord_wcat hAB hQ), wcat_assoc hA hB hQ,
    wcat_cast, List.singleton_append]

end Words

/-! ## Sound ends -/

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- **A sound decoder result**: `0` (no end), or one plus the print of a standard formula over
valued slots that is true at the values of the slots. -/
def SoundEnd (f : M) : Prop :=
  f = 0 ∨ ∃ (bs : List (M × M)) (e : Formula), GoodSlots bs ∧ e.noParam = true ∧
    e.scope ≤ bs.length ∧ f = fPrintM (slots bs) 0 e + 1 ∧
    sat (provOps M gsC) (envM (vals bs)) e

/-- A specialization instruction keeps the end sound: on a universal end it adds a valued slot,
and on any other end it fails. -/
private theorem soundEnd_specialize {bs : List (M × M)} {e : Formula} (hbs : GoodSlots bs)
    (hn : e.noParam = true) (hsc : e.scope ≤ bs.length)
    (hsat : sat (provOps M gsC) (envM (vals bs)) e) {c a : M} (hc : GoodBlock c a) {r : M}
    (hall : ∀ body : M, IsWord body →
      fPrintM (slots bs) 0 e = wcat ((wordnum [54] : ℕ) : M) body →
      r = GoalProg.instTP.eval ![body, c] + 1)
    (hother : byteM (fPrintM (slots bs) 0 e) 0 ≠ ((54 : ℕ) : M) → r = 0) : SoundEnd r := by
  cases e with
  | all p =>
    have hn0 : p.noParam = true := hn
    have hr := hall (fPrintM (slots bs) 1 p) (isWord_fPrintM hbs.wordSlots 1 p)
      (by simp only [fPrintM, Nat.zero_add])
    rw [hr, fPrintM_succ, GoalProg.instTP_fPrintM hbs.blockSlots_open
      (InstProg.fNoParam_of_noParam hn0) hc.block.1]
    refine Or.inr ⟨(c, a) :: bs, p, hbs.cons hc, hn0, ?_, rfl, ?_⟩
    · simp only [Formula.scope] at hsc
      simp only [List.length_cons]
      omega
    · simp only [sat] at hsat
      simpa only [vals, List.map_cons, envM_cons] using hsat a
  | _ => exact Or.inl (hother (byteM_fPrintM_ne hbs.wordSlots 0 hn (by simp [ftag])))

/-- The discharge instruction keeps the end sound. -/
private theorem soundEnd_discharge {bs : List (M × M)} {e : Formula} (hbs : GoodSlots bs)
    (hn : e.noParam = true) (hsc : e.scope ≤ bs.length)
    (hsat : sat (provOps M gsC) (envM (vals bs)) e) (frame : M) :
    SoundEnd (ElabProg.elabStepP.eval ![frame, 100, fPrintM (slots bs) 0 e]) := by
  have hL := hbs.wordSlots
  cases e with
  | imp p q =>
    have hQ := isWord_fPrintM hL 0 q
    obtain ⟨hnp, hnq⟩ : p.noParam = true ∧ q.noParam = true := Bool.and_eq_true_iff.mp hn
    cases p with
    | eq a b =>
      simp only [Formula.noParam, Bool.and_eq_true] at hn
      simp only [Formula.scope] at hsc
      simp only [sat] at hsat
      have hsa : a.scope ≤ bs.length := le_of_max_le_left (le_of_max_le_left hsc)
      have hsb : b.scope ≤ bs.length := le_of_max_le_right (le_of_max_le_left hsc)
      have hA := ReadProg.readBlock_tPrintM hbs.readSlots 0 a hn.1.1
      have hB := ReadProg.readBlock_tPrintM hbs.readSlots 0 b hn.1.2
      have hcode : fPrintM (slots bs) 0 (.imp (.eq a b) q) =
          wcat ((wordnum [51, 48] : ℕ) : M) (wcat (tPrintM (slots bs) 0 a)
            (wcat (tPrintM (slots bs) 0 b) (fPrintM (slots bs) 0 q))) := by
        simp only [fPrintM]
        exact imp_atom_code 48 hA.1 hB.1 hQ
      have c48 : (((48 : UInt8).toNat : ℕ) : M) = 48 := by
        rw [show (48 : UInt8).toNat = 48 from rfl]
        exact Nat.cast_ofNat
      rw [hcode, ElabProg.elabStepP_discharge frame 48 hA hB hQ, ite_eq_left c48,
        tevalM_tPrintM hbs hn.1.1 hsa, tevalM_tPrintM hbs hn.1.2 hsb]
      by_cases hv : tval (provOps M gsC) (envM (vals bs)) a =
          tval (provOps M gsC) (envM (vals bs)) b
      · rw [ite_eq_left hv]
        exact Or.inr ⟨bs, q, hbs, hn.2, le_of_max_le_right hsc, rfl, hsat hv⟩
      · rw [ite_eq_right hv]
        exact Or.inl rfl
    | lt a b =>
      simp only [Formula.noParam, Bool.and_eq_true] at hn
      simp only [Formula.scope] at hsc
      simp only [sat] at hsat
      have hsa : a.scope ≤ bs.length := le_of_max_le_left (le_of_max_le_left hsc)
      have hsb : b.scope ≤ bs.length := le_of_max_le_right (le_of_max_le_left hsc)
      have hA := ReadProg.readBlock_tPrintM hbs.readSlots 0 a hn.1.1
      have hB := ReadProg.readBlock_tPrintM hbs.readSlots 0 b hn.1.2
      have hcode : fPrintM (slots bs) 0 (.imp (.lt a b) q) =
          wcat ((wordnum [51, 49] : ℕ) : M) (wcat (tPrintM (slots bs) 0 a)
            (wcat (tPrintM (slots bs) 0 b) (fPrintM (slots bs) 0 q))) := by
        simp only [fPrintM]
        exact imp_atom_code 49 hA.1 hB.1 hQ
      have c49 : (((49 : UInt8).toNat : ℕ) : M) = 49 := by
        rw [show (49 : UInt8).toNat = 49 from rfl]
        exact Nat.cast_ofNat
      have c48 : ¬ (((49 : UInt8).toNat : ℕ) : M) = 48 := by
        rw [c49]
        norm_num
      rw [hcode, ElabProg.elabStepP_discharge frame 49 hA hB hQ, ite_eq_right c48, ite_eq_left c49,
        tevalM_tPrintM hbs hn.1.1 hsa, tevalM_tPrintM hbs hn.1.2 hsb]
      by_cases hv : tval (provOps M gsC) (envM (vals bs)) a <
          tval (provOps M gsC) (envM (vals bs)) b
      · rw [ite_eq_left hv]
        exact Or.inr ⟨bs, q, hbs, hn.2, le_of_max_le_right hsc, rfl, hsat hv⟩
      · rw [ite_eq_right hv]
        exact Or.inl rfl
    | _ =>
      exact Or.inl (ElabProg.elabStepP_discharge_other frame (Or.inr
        ⟨by simpa using byteM_imp_one_ne hL (q := q) hnp (k := 48) (by simp [ftag]),
          by simpa using byteM_imp_one_ne hL (q := q) hnp (k := 49) (by simp [ftag])⟩))
  | _ =>
    exact Or.inl (ElabProg.elabStepP_discharge_other frame (Or.inl
      (by simpa using byteM_fPrintM_ne hL 0 hn (k := 51) (by simp [ftag]))))

/-- The projection instruction keeps the end sound. -/
private theorem soundEnd_project {bs : List (M × M)} {e : Formula} (hbs : GoodSlots bs)
    (hn : e.noParam = true) (hsc : e.scope ≤ bs.length)
    (hsat : sat (provOps M gsC) (envM (vals bs)) e) (frame : M) :
    SoundEnd (ElabProg.elabStepP.eval ![frame, 112, fPrintM (slots bs) 0 e]) := by
  cases e with
  | and l r =>
    simp only [Formula.noParam, Bool.and_eq_true] at hn
    simp only [Formula.scope] at hsc
    simp only [sat] at hsat
    have hcode : fPrintM (slots bs) 0 (.and l r) =
        wcat ((wordnum [52] : ℕ) : M) (wcat (fPrintM (slots bs) 0 l) (fPrintM (slots bs) 0 r)) := by
      simp only [fPrintM]
    rw [hcode, ElabProg.elabStepP_project frame
      (ReadProg.readBlock_fPrintM hbs.readSlots 0 l hn.1) (isWord_fPrintM hbs.wordSlots 0 r)]
    exact Or.inr ⟨bs, l, hbs, hn.1, le_of_max_le_left hsc, rfl, hsat.1⟩
  | _ =>
    exact Or.inl (ElabProg.elabStepP_project_other frame
      (by simpa using byteM_fPrintM_ne hbs.wordSlots 0 hn (k := 52) (by simp [ftag])))

/-- **Every standard instruction keeps the end sound**, at a frame of two words of the model. -/
theorem soundEnd_step {s t : M} (hs : IsWord s) (ht : IsWord t) (i : UInt8) (f : M)
    (h : SoundEnd (f + 1)) :
    SoundEnd (ElabProg.elabStepP.eval ![pair s t, (i.toNat : M), f]) := by
  rcases h with h | ⟨bs, e, hbs, hn, hsc, hf, hsat⟩
  · exact absurd h (ne_of_gt (lt_of_lt_of_le one_pos le_add_self))
  obtain rfl : f = fPrintM (slots bs) 0 e := add_right_cancel hf
  by_cases h115 : i.toNat = 115
  · have ei : ((i.toNat : ℕ) : M) = 115 := by rw [h115]; exact Nat.cast_ofNat
    rw [ei]
    exact soundEnd_specialize hbs hn hsc hsat (goodBlock_nameM hs)
      (fun body hb he => by rw [he]; exact (ElabProg.elabStepP_specialize_all s t hb).1)
      (fun h => (ElabProg.elabStepP_specialize_other _ (by simpa using h)).1)
  by_cases h97 : i.toNat = 97
  · have ei : ((i.toNat : ℕ) : M) = 97 := by rw [h97]; exact Nat.cast_ofNat
    rw [ei]
    exact soundEnd_specialize hbs hn hsc hsat (goodBlock_nameM ht)
      (fun body hb he => by rw [he]; exact (ElabProg.elabStepP_specialize_all s t hb).2.1)
      (fun h => (ElabProg.elabStepP_specialize_other _ (by simpa using h)).2.1)
  by_cases h98 : i.toNat = 98
  · have ei : ((i.toNat : ℕ) : M) = 98 := by rw [h98]; exact Nat.cast_ofNat
    rw [ei]
    exact soundEnd_specialize hbs hn hsc hsat (goodBlock_numcodeM (BetaProg.betaP.eval ![s]))
      (fun body hb he => by rw [he]; exact (ElabProg.elabStepP_specialize_all s t hb).2.2)
      (fun h => (ElabProg.elabStepP_specialize_other _ (by simpa using h)).2.2)
  by_cases h100 : i.toNat = 100
  · have ei : ((i.toNat : ℕ) : M) = 100 := by rw [h100]; exact Nat.cast_ofNat
    rw [ei]
    exact soundEnd_discharge hbs hn hsc hsat _
  by_cases h112 : i.toNat = 112
  · have ei : ((i.toNat : ℕ) : M) = 112 := by rw [h112]; exact Nat.cast_ofNat
    rw [ei]
    exact soundEnd_project hbs hn hsc hsat _
  exact Or.inl (ElabProg.elabStepP_no_instruction _ _ h115 h97 h98 h100 h112)

/-- **The closed decoder gives sound ends.** The verifier is a parameter: only erasure is used,
that the end of an accepted closed word is a theorem of PA through the registry. -/
theorem soundEnd_closed {vf : Formula}
    (hvf : ∀ {w : Bytes} {e : Formula}, decode w vf gsC false = some e → paThm (tr gsC e))
    (rest : Bytes) :
    SoundEnd ((ElabProg.closedP false).eval ![(wordnum rest : M),
      pair (wordnum vf.encode : M) (TrProg.gsCode gsC : M)]) := by
  have he : (ElabProg.closedP false).eval ![(wordnum rest : M),
      pair (wordnum vf.encode : M) (TrProg.gsCode gsC : M)] =
      ((optW Formula.encode (decode rest vf gsC false) : ℕ) : M) := by
    rw [← ElabProg.closedP_nat, InstProg.eval_cast₂, ElabProg.checkData, pair_model_cast]
  rw [he]
  cases h : decode rest vf gsC false with
  | none => exact Or.inl (by simp [optW])
  | some e =>
    obtain ⟨hfp, hs0⟩ := Verifier.cert_end (Abstract.cert_of_decode h)
    have hnp := Verifier.noParam_of_fNoParam hfp
    have hsat : sat (provOps M gsC) (envM (vals ([] : List (M × M)))) e :=
      (sat_tr (realizes graphProvider_gsC) e hnp _).mp
        (sat_of_paThm (hvf h) M (provOps M gsC) _)
    refine Or.inr ⟨[], e, goodSlots_nil, hnp, by rw [hs0]; exact Nat.zero_le _, ?_, hsat⟩
    simp only [optW, Nat.cast_add, Nat.cast_one]
    rw [show slots ([] : List (M × M)) = [] from rfl, InstProg.fPrintM_nil]

/-- **The installed decoders give sound ends** on standard words, in the closed and in the
contextual mode, at a frame of two words of the model. -/
theorem soundEnd_decode {vf : Formula}
    (hvf : ∀ {w : Bytes} {e : Formula}, decode w vf gsC false = some e → paThm (tr gsC e))
    {mode : Mode} (hmode : mode ≠ .padded) (w : Bytes) {s t : M} (hs : IsWord s)
    (ht : IsWord t) :
    SoundEnd (mode.decodeP.eval ![(wordnum w : M),
      pair (wordnum vf.encode : M) (TrProg.gsCode gsC : M), pair s t]) := by
  cases mode with
  | closed =>
    have he : Mode.closed.decodeP.eval ![(wordnum w : M),
        pair (wordnum vf.encode : M) (TrProg.gsCode gsC : M), pair s t] =
        (ElabProg.closedP false).eval ![(wordnum w : M),
          pair (wordnum vf.encode : M) (TrProg.gsCode gsC : M)] := by
      simp [Mode.decodeP]
    rw [he]
    exact soundEnd_closed hvf w
  | padded => exact absurd rfl hmode
  | contextual =>
    change SoundEnd (ElabProg.elaborateP.eval ![(wordnum w : M),
      pair (wordnum vf.encode : M) (TrProg.gsCode gsC : M), pair s t])
    exact ElabProg.elaborateP_standard_induction SoundEnd _ _ (Or.inl rfl)
      (soundEnd_closed hvf) (fun i f h => soundEnd_step hs ht i f h) w

end Model

end PriorityGames.Arith

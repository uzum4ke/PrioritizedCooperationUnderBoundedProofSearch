import PriorityGames.Arith.GoalModel
import PriorityGames.Arith.IdentifierModel
import PriorityGames.Arith.ReadEntryModel
import PriorityGames.Arith.Registry
import PriorityGames.Arith.VerifierModel

/-!
# Printed codes and truth in a model of PA (M24, Appendix C)

A code of the model may be the print of a standard formula `e` whose free slots hold closed
term blocks of the model, such as the name of a nonstandard source. The blocks carry values, and
so the code has a truth value: the truth of `e` at the values of its slots. This file proves
that the truth value depends only on the code.

* `tPrintM_value`: the ground evaluator of the model computes the value of a printed term from
  the values of its slots, for every term symbol. This is the manuscript's "evaluation commutes
  with closed substitution".
* `ReadBlock.prefix_unique`: a word starts with at most one readable block of a given sort,
  because the reader is a function of the word.
* `sat_of_code_eq`: two prints with the same code have the same truth value. The formulas and
  the slot lists may differ; the connectives agree by the tags, the atoms by the evaluator, and
  a quantifier is handled by instantiating both codes with the numeral of each element.

This replaces the partial satisfaction predicate of the manuscript: truth is read off a
standard formula outside the model, and the model only supplies the term values.
-/

namespace PriorityGames.Arith

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC (IsWord wlen wcat byteM isWord_cast isWord_wcat wlen_wcat byteM_cast byteM_wcat_left
  HasAt hasAt_wcat_left)
open InstProg (fPrintM tPrintM varM numcodeM BlockSlots WordSlots IsBlock fillFirst
  isWord_fPrintM isWord_tPrintM fPrintM_succ)
open ReadProg (ReadBlock ReadSlots readEntryM)
open ValueProg (IsValueBlock tevalM)
open TextModel (wcat_suffix_inj)

/-! ## Slots that carry values -/

section Slots

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- **A closed term block with its value**: the instance machine copies it, the reader passes
it, and the ground evaluator gives the value `a`. -/
structure GoodBlock (c a : V) : Prop where
  /-- The instance machine copies the block. -/
  block : IsBlock c
  /-- The subexpression reader passes the block as a term. -/
  read : ReadBlock 0 c
  /-- The ground evaluator gives the value. -/
  value : IsValueBlock c a

/-- The numeral of an element of the model, with that element as its value. -/
theorem goodBlock_numcodeM (x : V) : GoodBlock (numcodeM x) x :=
  ⟨InstProg.isBlock_numcodeM x, ReadProg.numcodeM_readBlock x, ValueProg.numcodeM_value x⟩

/-- The name of a word of the model, with that word as its value. -/
theorem goodBlock_nameM {w : V} (hw : IsWord w) : GoodBlock (NameProg.nameM w) w :=
  ⟨InstProg.nameM_block w, ReadProg.nameM_readBlock w, NameProg.nameM_value hw⟩

/-- The slot list of a list of blocks paired with values. -/
def slots (bs : List (V × V)) : List (Option V) := bs.map fun p => some p.1

/-- The values of a list of blocks paired with values. -/
def vals (bs : List (V × V)) : List V := bs.map fun p => p.2

/-- Every block of the list carries the value paired with it. -/
def GoodSlots (bs : List (V × V)) : Prop := ∀ p ∈ bs, GoodBlock p.1 p.2

theorem goodSlots_nil : GoodSlots ([] : List (V × V)) := fun _ h => absurd h List.not_mem_nil

theorem GoodSlots.cons {bs : List (V × V)} {c a : V} (h : GoodBlock c a) (hbs : GoodSlots bs) :
    GoodSlots ((c, a) :: bs) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact hbs p hp

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem slots_getD {bs : List (V × V)} {j : ℕ} {c : V}
    (h : (slots bs).getD j none = some c) : ∃ p ∈ bs, p.1 = c := by
  unfold slots at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  cases hj : bs[j]? with
  | none => simp [hj] at h
  | some p =>
    simp only [hj, Option.map_some, Option.getD_some, Option.some.injEq] at h
    exact ⟨p, List.mem_of_getElem? hj, h⟩

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem slots_getD_lt {bs : List (V × V)} {j : ℕ} (hj : j < bs.length) :
    (slots bs).getD j none = some bs[j].1 := by
  simp [slots, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem GoodSlots.blockSlots {bs : List (V × V)} (h : GoodSlots bs) : BlockSlots (slots bs) := by
  intro j c hc
  obtain ⟨p, hp, rfl⟩ := slots_getD hc
  exact (h p hp).block

theorem GoodSlots.readSlots {bs : List (V × V)} (h : GoodSlots bs) : ReadSlots (slots bs) := by
  intro j c hc
  obtain ⟨p, hp, rfl⟩ := slots_getD hc
  exact (h p hp).read

theorem GoodSlots.wordSlots {bs : List (V × V)} (h : GoodSlots bs) : WordSlots (slots bs) :=
  h.blockSlots.wordSlots

/-- The slots with one open slot in front, as under a quantifier. -/
theorem GoodSlots.blockSlots_open {bs : List (V × V)} (h : GoodSlots bs) :
    BlockSlots (none :: slots bs) := by
  intro j c hc
  cases j with
  | zero => simp at hc
  | succ j => exact h.blockSlots j c (by simpa using hc)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem envM_cons (x : V) (l : List V) : envM (x :: l) = cons x (envM l) := by
  funext i
  cases i <;> rfl

/-! ## Tags and unique reading -/

/-- The wire tag of a formula. -/
def ftag : Formula → ℕ
  | .eq _ _ => 48
  | .lt _ _ => 49
  | .falsum => 50
  | .imp _ _ => 51
  | .and _ _ => 52
  | .or _ _ => 53
  | .all _ => 54
  | .ex _ => 55
  | .param _ => 63

/-- The first byte of a tagged word. -/
theorem byteM_tagged (b : UInt8) {X : V} (hX : IsWord X) :
    byteM (wcat ((wordnum [b] : ℕ) : V) X) 0 = (b.toNat : V) := by
  rw [byteM_wcat_left (isWord_cast [b]).1 hX (by rw [(isWord_cast [b]).2]; simp)]
  simpa using byteM_cast (V := V) [b] (i := 0) (by simp)

/-- The first byte of a printed formula is its tag. -/
theorem byteM_fPrintM {L : List (Option V)} (hL : WordSlots L) (n : ℕ) {e : Formula}
    (he : e.noParam = true) : byteM (fPrintM L n e) 0 = (ftag e : V) := by
  cases e with
  | eq a b =>
    simpa [fPrintM, ftag] using
      byteM_tagged 48 (isWord_wcat (isWord_tPrintM hL n a) (isWord_tPrintM hL n b))
  | lt a b =>
    simpa [fPrintM, ftag] using
      byteM_tagged 49 (isWord_wcat (isWord_tPrintM hL n a) (isWord_tPrintM hL n b))
  | falsum => simpa [fPrintM, ftag] using byteM_cast (V := V) [50] (i := 0) (by simp)
  | imp p q =>
    simpa [fPrintM, ftag] using
      byteM_tagged 51 (isWord_wcat (isWord_fPrintM hL n p) (isWord_fPrintM hL n q))
  | and p q =>
    simpa [fPrintM, ftag] using
      byteM_tagged 52 (isWord_wcat (isWord_fPrintM hL n p) (isWord_fPrintM hL n q))
  | or p q =>
    simpa [fPrintM, ftag] using
      byteM_tagged 53 (isWord_wcat (isWord_fPrintM hL n p) (isWord_fPrintM hL n q))
  | all p => simpa [fPrintM, ftag] using byteM_tagged 54 (isWord_fPrintM hL (n + 1) p)
  | ex p => simpa [fPrintM, ftag] using byteM_tagged 55 (isWord_fPrintM hL (n + 1) p)
  | param j => simp [Formula.noParam] at he

/-- Two printed formulas with the same code have the same tag. -/
theorem ftag_of_code_eq {L L' : List (Option V)} (hL : WordSlots L) (hL' : WordSlots L')
    {e e' : Formula} (he : e.noParam = true) (he' : e'.noParam = true)
    (h : fPrintM L 0 e = fPrintM L' 0 e') : ftag e = ftag e' := by
  have ht : (ftag e : V) = (ftag e' : V) := by
    rw [← byteM_fPrintM hL 0 he, h, byteM_fPrintM hL' 0 he']
  exact_mod_cast ht

/-- **A word starts with at most one readable block of a given sort.** The reader is a function
of the word, the position and the sort, and it returns the block. -/
theorem ReadBlock.prefix_unique {s A A' B B' : V} (hA : ReadBlock s A) (hA' : ReadBlock s A')
    (hB : IsWord B) (hB' : IsWord B') (h : wcat A B = wcat A' B') : A = A' ∧ B = B' := by
  have hl : wlen A ≤ wlen (wcat A B) + 1 := by
    rw [wlen_wcat hA.1 hB]
    exact le_self_add.trans le_self_add
  have hl' : wlen A' ≤ wlen (wcat A' B') + 1 := by
    rw [wlen_wcat hA'.1 hB']
    exact le_self_add.trans le_self_add
  have h1 := hA.2.2 (wcat A B) 0 0 (wlen (wcat A B) + 1) (hasAt_wcat_left hA.1 hB) hl
    (by rw [zero_add])
  have h2 := hA'.2.2 (wcat A' B') 0 0 (wlen (wcat A' B') + 1) (hasAt_wcat_left hA'.1 hB') hl'
    (by rw [zero_add])
  rw [← h] at h2
  have he : pair (0 + wlen A) A = pair (0 + wlen A') A' := add_right_cancel (h1.symm.trans h2)
  obtain rfl : A = A' := (pair_ext_iff.mp he).2
  exact ⟨rfl, wcat_suffix_inj hA.1 hB hB' h⟩

end Slots

/-! ## Values of printed terms and truth of printed formulas -/

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- **The evaluator computes the value of a printed term** from the values of its slots. -/
theorem tPrintM_value {bs : List (M × M)} (hbs : GoodSlots bs) :
    ∀ t : Term, t.noParam = true → t.scope ≤ bs.length →
      IsValueBlock (tPrintM (slots bs) 0 t) (tval (provOps M gsC) (envM (vals bs)) t) := by
  intro t
  induction t with
  | var i =>
    intro _ hs
    have hi : i < bs.length := hs
    have hv : tPrintM (slots bs) 0 (.var i) = bs[i].1 := by
      simp only [tPrintM]
      exact InstProg.varM_some (Nat.zero_le i) (by simpa using slots_getD_lt hi)
    have he : tval (provOps M gsC) (envM (vals bs)) (.var i) = bs[i].2 := by
      simp [tval, envM, vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hv, he]
    exact (hbs _ (List.getElem_mem hi)).value
  | zero => exact fun _ _ => ValueProg.IsValueBlock.zero
  | succ t ih => exact fun hn hs => (ih hn hs).succ
  | add t u iht ihu =>
    intro hn hs
    simp only [Term.noParam, Bool.and_eq_true] at hn
    simp only [Term.scope] at hs
    exact (iht hn.1 (le_of_max_le_left hs)).add (ihu hn.2 (le_of_max_le_right hs))
  | mul t u iht ihu =>
    intro hn hs
    simp only [Term.noParam, Bool.and_eq_true] at hn
    simp only [Term.scope] at hs
    exact (iht hn.1 (le_of_max_le_left hs)).mul (ihu hn.2 (le_of_max_le_right hs))
  | cat t u iht ihu =>
    intro hn hs
    simp only [Term.noParam, Bool.and_eq_true] at hn
    simp only [Term.scope] at hs
    have h := (iht hn.1 (le_of_max_le_left hs)).cat (ihu hn.2 (le_of_max_le_right hs))
    simp only [tval, provOps_gsC_cat]
    exact h
  | dec t ih =>
    intro hn hs
    have h := (ih hn hs).dec
    simp only [tval, provOps_gsC_dec]
    exact h
  | len t ih =>
    intro hn hs
    have h := (ih hn hs).len
    simp only [tval, Verifier.provOps_len graphProvider_gsC concreteOps_gsC]
    exact h
  | quot t u iht ihu =>
    intro hn hs
    simp only [Term.noParam, Bool.and_eq_true] at hn
    simp only [Term.scope] at hs
    have h := (iht hn.1 (le_of_max_le_left hs)).quot (ihu hn.2 (le_of_max_le_right hs))
    simp only [tval, Verifier.provOps_quot graphProvider_gsC concreteOps_gsC]
    exact h
  | d t ih =>
    intro hn hs
    have h := (ih hn hs).d
    simp only [tval, provOps_gsC_d]
    exact h
  | inst t u iht ihu =>
    intro hn hs
    simp only [Term.noParam, Bool.and_eq_true] at hn
    simp only [Term.scope] at hs
    have h := (iht hn.1 (le_of_max_le_left hs)).inst (ihu hn.2 (le_of_max_le_right hs))
    simp only [tval, Verifier.provOps_inst graphProvider_gsC concreteOps_gsC,
      InstProg.instM]
    exact h
  | beta t ih =>
    intro hn hs
    have h := (ih hn hs).beta
    simp only [tval, provOps_gsC_beta]
    exact h
  | good t u v w iht ihu ihv ihw =>
    intro hn hs
    simp only [Term.noParam, Bool.and_eq_true] at hn
    simp only [Term.scope] at hs
    have hs1 := le_of_max_le_left hs
    have hs2 := le_of_max_le_right hs
    have h := ValueProg.IsValueBlock.good
      (iht hn.1.1.1 (le_of_max_le_left hs1)) (ihu hn.1.1.2 (le_of_max_le_right hs1))
      (ihv hn.1.2 (le_of_max_le_left hs2)) (ihw hn.2 (le_of_max_le_right hs2))
    simp only [tval, provOps_gsC_good]
    exact h
  | param j => exact fun hn _ => by simp [Term.noParam] at hn

/-- The value of a printed term, from the evaluator. -/
theorem tevalM_tPrintM {bs : List (M × M)} (hbs : GoodSlots bs) {t : Term}
    (hn : t.noParam = true) (hs : t.scope ≤ bs.length) :
    tevalM (tPrintM (slots bs) 0 t) = tval (provOps M gsC) (envM (vals bs)) t :=
  (tPrintM_value hbs t hn hs).teval

/-- Two printed pairs of terms with the same code have the same values. -/
private theorem atom_args {bs bs' : List (M × M)} (hbs : GoodSlots bs) (hbs' : GoodSlots bs')
    {a b a' b' : Term} (hna : a.noParam = true) (hnb : b.noParam = true)
    (hna' : a'.noParam = true) (hnb' : b'.noParam = true)
    (hsa : a.scope ≤ bs.length) (hsb : b.scope ≤ bs.length)
    (hsa' : a'.scope ≤ bs'.length) (hsb' : b'.scope ≤ bs'.length) {T : M} (hT : IsWord T)
    (h : wcat T (wcat (tPrintM (slots bs) 0 a) (tPrintM (slots bs) 0 b)) =
      wcat T (wcat (tPrintM (slots bs') 0 a') (tPrintM (slots bs') 0 b'))) :
    tval (provOps M gsC) (envM (vals bs)) a = tval (provOps M gsC) (envM (vals bs')) a' ∧
      tval (provOps M gsC) (envM (vals bs)) b = tval (provOps M gsC) (envM (vals bs')) b' := by
  have hA := ReadProg.readBlock_tPrintM hbs.readSlots 0 a hna
  have hB := ReadProg.readBlock_tPrintM hbs.readSlots 0 b hnb
  have hA' := ReadProg.readBlock_tPrintM hbs'.readSlots 0 a' hna'
  have hB' := ReadProg.readBlock_tPrintM hbs'.readSlots 0 b' hnb'
  have h1 := wcat_suffix_inj hT (isWord_wcat hA.1 hB.1) (isWord_wcat hA'.1 hB'.1) h
  obtain ⟨hAA, hBB⟩ := ReadBlock.prefix_unique hA hA' hB.1 hB'.1 h1
  rw [← tevalM_tPrintM hbs hna hsa, ← tevalM_tPrintM hbs hnb hsb,
    ← tevalM_tPrintM hbs' hna' hsa', ← tevalM_tPrintM hbs' hnb' hsb', hAA, hBB]
  exact ⟨rfl, rfl⟩

/-- Two printed pairs of formulas with the same code have the same component codes. -/
private theorem conn_args {bs bs' : List (M × M)} (hbs : GoodSlots bs) (hbs' : GoodSlots bs')
    {p q p' q' : Formula} (hp : p.noParam = true) (hp' : p'.noParam = true) {T : M}
    (hT : IsWord T)
    (h : wcat T (wcat (fPrintM (slots bs) 0 p) (fPrintM (slots bs) 0 q)) =
      wcat T (wcat (fPrintM (slots bs') 0 p') (fPrintM (slots bs') 0 q'))) :
    fPrintM (slots bs) 0 p = fPrintM (slots bs') 0 p' ∧
      fPrintM (slots bs) 0 q = fPrintM (slots bs') 0 q' := by
  have hP := ReadProg.readBlock_fPrintM hbs.readSlots 0 p hp
  have hP' := ReadProg.readBlock_fPrintM hbs'.readSlots 0 p' hp'
  have hQ := isWord_fPrintM hbs.wordSlots 0 q
  have hQ' := isWord_fPrintM hbs'.wordSlots 0 q'
  have h1 := wcat_suffix_inj hT (isWord_wcat hP.1 hQ) (isWord_wcat hP'.1 hQ') h
  exact ReadBlock.prefix_unique hP hP' hQ hQ' h1

/-- Two printed quantifier bodies with the same code have the same code after the bound
variable receives the numeral of an element. -/
private theorem quant_body {bs bs' : List (M × M)} (hbs : GoodSlots bs) (hbs' : GoodSlots bs')
    {p p' : Formula} (hp : p.noParam = true) (hp' : p'.noParam = true) {T : M} (hT : IsWord T)
    (h : wcat T (fPrintM (slots bs) 1 p) = wcat T (fPrintM (slots bs') 1 p')) (x : M) :
    fPrintM (slots ((numcodeM x, x) :: bs)) 0 p =
      fPrintM (slots ((numcodeM x, x) :: bs')) 0 p' := by
  have h1 := wcat_suffix_inj hT (isWord_fPrintM hbs.wordSlots 1 p)
    (isWord_fPrintM hbs'.wordSlots 1 p') h
  rw [fPrintM_succ, fPrintM_succ] at h1
  have h2 : GoalProg.instTP.eval ![fPrintM (none :: slots bs) 0 p, numcodeM x] =
      GoalProg.instTP.eval ![fPrintM (none :: slots bs') 0 p', numcodeM x] := by rw [h1]
  rw [GoalProg.instTP_fPrintM hbs.blockSlots_open (InstProg.fNoParam_of_noParam hp)
      (InstProg.isWord_numcodeM x),
    GoalProg.instTP_fPrintM hbs'.blockSlots_open (InstProg.fNoParam_of_noParam hp')
      (InstProg.isWord_numcodeM x)] at h2
  exact h2

/-- **Truth depends only on the code.** Two standard formulas, printed with slot lists of valued
blocks, that give the same code of the model have the same truth value at the values of their
slots. -/
theorem sat_of_code_eq : ∀ (e : Formula) {bs bs' : List (M × M)} {e' : Formula},
    GoodSlots bs → GoodSlots bs' → e.noParam = true → e'.noParam = true →
    e.scope ≤ bs.length → e'.scope ≤ bs'.length →
    fPrintM (slots bs) 0 e = fPrintM (slots bs') 0 e' →
    (sat (provOps M gsC) (envM (vals bs)) e ↔ sat (provOps M gsC) (envM (vals bs')) e') := by
  intro e
  induction e with
  | eq a b =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | eq a' b' =>
      simp only [Formula.noParam, Bool.and_eq_true] at hn hn'
      simp only [Formula.scope] at hs hs'
      simp only [fPrintM] at hcode
      obtain ⟨ha, hb⟩ := atom_args hbs hbs' hn.1 hn.2 hn'.1 hn'.2 (le_of_max_le_left hs)
        (le_of_max_le_right hs) (le_of_max_le_left hs') (le_of_max_le_right hs')
        (isWord_cast _).1 hcode
      simp only [sat, ha, hb]
    | _ => simp [ftag] at ht
  | lt a b =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | lt a' b' =>
      simp only [Formula.noParam, Bool.and_eq_true] at hn hn'
      simp only [Formula.scope] at hs hs'
      simp only [fPrintM] at hcode
      obtain ⟨ha, hb⟩ := atom_args hbs hbs' hn.1 hn.2 hn'.1 hn'.2 (le_of_max_le_left hs)
        (le_of_max_le_right hs) (le_of_max_le_left hs') (le_of_max_le_right hs')
        (isWord_cast _).1 hcode
      simp only [sat, ha, hb]
    | _ => simp [ftag] at ht
  | falsum =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | falsum => exact Iff.rfl
    | _ => simp [ftag] at ht
  | imp p q ihp ihq =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | imp p' q' =>
      simp only [Formula.noParam, Bool.and_eq_true] at hn hn'
      simp only [Formula.scope] at hs hs'
      simp only [fPrintM] at hcode
      obtain ⟨h1, h2⟩ := conn_args hbs hbs' hn.1 hn'.1 (isWord_cast _).1 hcode
      simp only [sat]
      exact imp_congr
        (ihp hbs hbs' hn.1 hn'.1 (le_of_max_le_left hs) (le_of_max_le_left hs') h1)
        (ihq hbs hbs' hn.2 hn'.2 (le_of_max_le_right hs) (le_of_max_le_right hs') h2)
    | _ => simp [ftag] at ht
  | and p q ihp ihq =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | and p' q' =>
      simp only [Formula.noParam, Bool.and_eq_true] at hn hn'
      simp only [Formula.scope] at hs hs'
      simp only [fPrintM] at hcode
      obtain ⟨h1, h2⟩ := conn_args hbs hbs' hn.1 hn'.1 (isWord_cast _).1 hcode
      simp only [sat]
      exact and_congr
        (ihp hbs hbs' hn.1 hn'.1 (le_of_max_le_left hs) (le_of_max_le_left hs') h1)
        (ihq hbs hbs' hn.2 hn'.2 (le_of_max_le_right hs) (le_of_max_le_right hs') h2)
    | _ => simp [ftag] at ht
  | or p q ihp ihq =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | or p' q' =>
      simp only [Formula.noParam, Bool.and_eq_true] at hn hn'
      simp only [Formula.scope] at hs hs'
      simp only [fPrintM] at hcode
      obtain ⟨h1, h2⟩ := conn_args hbs hbs' hn.1 hn'.1 (isWord_cast _).1 hcode
      simp only [sat]
      exact or_congr
        (ihp hbs hbs' hn.1 hn'.1 (le_of_max_le_left hs) (le_of_max_le_left hs') h1)
        (ihq hbs hbs' hn.2 hn'.2 (le_of_max_le_right hs) (le_of_max_le_right hs') h2)
    | _ => simp [ftag] at ht
  | all p ih =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | all p' =>
      have hn0 : p.noParam = true := hn
      have hn0' : p'.noParam = true := hn'
      simp only [Formula.scope] at hs hs'
      simp only [fPrintM, Nat.zero_add] at hcode
      simp only [sat]
      refine forall_congr' fun x => ?_
      have h := ih (hbs.cons (goodBlock_numcodeM x)) (hbs'.cons (goodBlock_numcodeM x)) hn0 hn0'
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        (quant_body hbs hbs' hn0 hn0' (isWord_cast _).1 hcode x)
      simpa only [vals, List.map_cons, envM_cons] using h
    | _ => simp [ftag] at ht
  | ex p ih =>
    intro bs bs' e' hbs hbs' hn hn' hs hs' hcode
    have ht := ftag_of_code_eq hbs.wordSlots hbs'.wordSlots hn hn' hcode
    cases e' with
    | ex p' =>
      have hn0 : p.noParam = true := hn
      have hn0' : p'.noParam = true := hn'
      simp only [Formula.scope] at hs hs'
      simp only [fPrintM, Nat.zero_add] at hcode
      simp only [sat]
      refine exists_congr fun x => ?_
      have h := ih (hbs.cons (goodBlock_numcodeM x)) (hbs'.cons (goodBlock_numcodeM x)) hn0 hn0'
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        (quant_body hbs hbs' hn0 hn0' (isWord_cast _).1 hcode x)
      simpa only [vals, List.map_cons, envM_cons] using h
    | _ => simp [ftag] at ht
  | param j => exact fun _ _ hn => by simp [Formula.noParam] at hn

end Model

end PriorityGames.Arith

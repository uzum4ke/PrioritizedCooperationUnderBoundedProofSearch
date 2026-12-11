import PriorityGames.Arith.JointPrintModel
import PriorityGames.Arith.LadderRun
import PriorityGames.Arith.LoopModel
import PriorityGames.Install.ClosedCertificate
import PriorityGames.Install.ProtectionModel
import PriorityGames.Lob.Consistency

/-!
# Protection at every budget implies consistency (M24, Appendix C)

For a menu with at least two actions and either principal checker, PA proves that the
protection sentence `Prot_D` implies the consistency of the installed calculus. PA does not
prove that consistency, so it does not prove `Prot_D`.

The implication is proved in an arbitrary model of PA. From a word of the model that the checker
accepts with the end `⊥`, the fixed proof of `⊥ → J(k)` gives, by specialization at the numeral
of a large budget `k` and modus ponens, an accepted word for the first joint goal of the ladder
`L_k` against the fixed opponent `RM:0`, within half that budget; for the contextual checker the
word takes the prefix `@`. The opponent's return-label box is the whole menu, so the first search
of the ladder is enabled, finds a word and returns the first action. Protection would then give
a return of `RM:0`, which has none at any step count of the model.

Unprovability of the consistency sentence is Lemma 17 at `F := ⊥` (`Lob.boundedSecond`).
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Guest
open PriorityGames.Interpreter PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (atM checkCP)
open RunProg (scanConfig iterM iterM_add trCP)
open MenuProg (wordsCode)
open StepProg (Mode)
open Verifier (verifier verifier_noParam verifier_scope)
open TrialA (Fn)
open TrialC (IsWord wlen)

/-- A fixed logical implication sends an input within `⌊k/D⌋` to an accepted word within
`⌊k/D'⌋`, for `D' < D`, beyond the cutoff of its scheme. -/
theorem closed_transform_div (m : List Bytes) {P Q : Formula} (D D' : ℕ) (hD' : 1 ≤ D')
    (hDD : D' < D) (hs : (Formula.imp P Q).scope ≤ 1) (hn : (Formula.imp P Q).noParam = true)
    (ht : PropTaut (.imp P Q)) :
    ∃ K : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w : M,
      (K : M) < k → wlen w ≤ k / (D : M) →
      (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w, atM P k] = 1 →
      ∃ w' : M, wlen w' ≤ k / (D' : M) ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w', atM Q k] = 1 := by
  let d := dC m
  obtain ⟨p, hp, hm⟩ := Lob.implication_scheme_div (certLaws_dC m) D hs hn ht
  let S := Scheme.mp (.spec (.word (baseWord (.all (.imp P Q)) p))) .hole
  have hS : S.typed d.vf d.gs P D = some Q := hp
  have hcount : (S.printer d.vf d.gs P D).lam.m = 1 := hm
  have hmult : (S.printer d.vf d.gs P D).lam.m * D' < D := by rw [hcount, one_mul]; exact hDD
  have hP : P.noParam = true := (Bool.and_eq_true_iff.mp hn).1
  have hscope : P.scope ≤ 1 := (Nat.max_le.mp hs).1
  refine ⟨S.cutoff d.vf d.gs P D D', fun M _ _ k w hK hlen hcheck => ?_⟩
  obtain ⟨hw, hentry⟩ := CertProg.input_leaf hcheck
  obtain ⟨hl, hc⟩ := CertProg.scheme_accept (D := D) (D' := D')
    (verifier_noParam false gsC) (verifier_scope false gsC) hP hscope (by omega) hD'
    S hmult hS hw hK (fun _ => ⟨hentry, hlen⟩)
  exact ⟨_, hl, hc⟩

/-- Ex falso as a propositional tautology. -/
private theorem falsum_imp_taut (Q : Formula) : PropTaut (.imp .falsum Q) := by
  intro v
  simp [propVal]

/-- The shape of `⊥ → Q`. Stated for a generic `Q`: a shape computation on a formula that
contains the verifier would compute the verifier's code. -/
private theorem falsum_imp_shape {Q : Formula} (hQp : Q.noParam = true) (hQs : Q.scope ≤ 1) :
    (Formula.imp .falsum Q).scope ≤ 1 ∧ (Formula.imp .falsum Q).noParam = true := by
  simp [Formula.scope, Formula.noParam, hQp, hQs]

/-- The shape of a joint template over a generic return formula. -/
private theorem joint_shape {R : Formula} (hRp : R.noParam = true) (hRs : R.scope ≤ 3)
    {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    (i : ℕ) :
    (jointTemplate R U W i).noParam = true ∧ (jointTemplate R U W i).scope ≤ 1 := by
  have hn : (Term.num i).noParam = true ∧ (Term.num i).scope ≤ 1 :=
    ⟨Lob.Term.noParam_num _, (Lob.Term.scope_num _).le.trans (by decide)⟩
  have h1 : ∀ u ∈ [U, W, Term.num i], u.noParam = true ∧ u.scope ≤ 1 := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have h2 : ∀ u ∈ [W, U, Term.num i], u.noParam = true ∧ u.scope ≤ 1 := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  exact ⟨Bool.and_eq_true_iff.mpr ⟨Lob.Formula.noParam_many hRp fun u hu => (h1 u hu).1,
      Lob.Formula.noParam_many hRp fun u hu => (h2 u hu).1⟩,
    Nat.max_le.mpr ⟨Lob.Formula.scope_many_le hRs fun u hu => (h1 u hu).2,
      Lob.Formula.scope_many_le hRs fun u hu => (h2 u hu).2⟩⟩

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A closed word checked at a goal, within half a budget above seven, gives each principal
mode a printable scan word within the budget that decodes to the goal: the word itself for the
closed checker, and the word with the prefix `@` for the contextual checker. -/
theorem scanWord_of_check {mode : Mode} (hmode : mode ≠ .padded) (gs : ℕ)
    (v w goal frame k : M) (hk : (7 : M) < k) (hlen : wlen w ≤ k / 2)
    (h : (checkCP false gs).eval ![v, w, goal] = 1) :
    ∃ u, IsWord u ∧ 3 ≤ wlen u ∧ wlen u ≤ k ∧
      (∀ i < wlen u, 32 ≤ TrialC.byteM u i ∧ TrialC.byteM u i ≤ 126) ∧
      mode.decodeP.eval ![u, pair v (gs : M), frame] = goal + 1 := by
  obtain ⟨hw, hmin, hbytes⟩ := CertProg.checkCP_printable h
  have hc := RunProg.closedDecode_of_check gs v w goal frame h
  cases mode with
  | closed => exact ⟨w, hw, hmin, hlen.trans (model_half_le k), hbytes, hc⟩
  | padded => exact absurd rfl hmode
  | contextual =>
    obtain ⟨hu, humin, hub, hubytes⟩ := ElabProg.contextualWord_scan [] (by simp) (by simp)
      hk hw hmin hlen hbytes
    refine ⟨ElabProg.contextualWord [] w, hu, humin, hub, hubytes, ?_⟩
    have he := ElabProg.elaborateP_contextualWord [] (by simp) hw (pair v (gs : M)) frame
    rw [List.foldr_nil, pi₂_pair] at he
    change ElabProg.elaborateP.eval ![ElabProg.contextualWord [] w, pair v (gs : M), frame] =
      goal + 1
    rw [he]
    simpa [StepProg.Mode.decodeP] using hc

/-- **A certificate of `⊥` makes the ladder return its first action against `RM:0`**, at a
budget of the model beyond the certificate. -/
theorem ladder_returns_of_falsum {mode : Mode} (hmode : mode ≠ .padded) {m : List Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) {a : Bytes}
    (ha : m.head? = some a) (z : M)
    (hz : (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (verifier false gsC).encode : M), z,
        (wordnum Formula.falsum.encode : M)] = 1) :
    ∃ k : M, ReturnsM mode m (ladM m k) (wordnum b!"RM:0" : M) (Installed.aid a : M) := by
  let V := verifier false gsC
  let R := retFormula mode V gsC m
  let i := Installed.aid a
  let T := name b!"RM:0"
  let t : M := (wordnum b!"RM:0" : M)
  let Q := jointTemplate R (ladderName m) T i
  have hRp : R.noParam = true := retFormula_noParam mode V gsC m
  have hRs : R.scope ≤ 3 := retFormula_scope mode V gsC m
  have hL := ladderName_shape m
  have hTs : T.scope ≤ 1 := (Lob.Term.scope_name _).le.trans (by decide)
  obtain ⟨hQp, hQs⟩ := joint_shape hRp hRs hL ⟨Lob.Term.noParam_name _, hTs⟩ i
  obtain ⟨hIs, hIp⟩ := falsum_imp_shape hQp hQs
  obtain ⟨K, hword⟩ := closed_transform_div (P := .falsum) (Q := Q) m 4 2 (by decide)
    (by decide) hIs hIp (falsum_imp_taut Q)
  let k : M := wlen z * ((4 : ℕ) : M) + ((K + 8 : ℕ) : M)
  have hK : (K : M) < k :=
    lt_of_lt_of_le (by exact_mod_cast (show K < K + 8 by omega)) le_add_self
  have hk7 : (7 : M) < k :=
    lt_of_lt_of_le (by exact_mod_cast (show 7 < K + 8 by omega)) le_add_self
  have hz4 : wlen z ≤ k / ((4 : ℕ) : M) :=
    InstProg.le_div_of_mul_le (by exact_mod_cast (show 0 < 4 by decide)) le_self_add
  have hat : atM Formula.falsum k = (wordnum Formula.falsum.encode : M) :=
    CertProg.atM_closed rfl k
  obtain ⟨w', hbnd', hchk'⟩ := hword M k z hK hz4 (by rw [hat]; exact hz)
  have hbnd2 : wlen w' ≤ k / 2 := by simpa using hbnd'
  let s := ladM m k
  let ctx := returnDataM V gsC m (wordnum R.encode : M) s t
  let q := (wordnum (jointQuery b!"L_k" a) : M)
  let who := (wordnum b!"L_k" : M)
  have ham : a ∈ m := List.mem_of_mem_head? ha
  have hlen : 1 < m.length := by omega
  have h0 : m[0] = a := by
    cases m with
    | nil => simp at hlen
    | cons b bs => exact Option.some.inj ha
  have henabled : MenuProg.memP.eval ![(wordnum m[0] : M),
      LiteralProg.retP.eval ![(wordsCode m : M), t]] ≠ 0 := by
    rw [RunProg.retP_loop, ← InstProg.eval_cast₂, MenuProg.memP_words]
    simp
  have hentry : iterM mode 2 ctx (pair 0 0) =
      scanConfig q k 0 (pair 5 (i : M)) (pair 1 1) who := by
    have he := RunProg.iterM_ladder_entry mode V R gsC m m (List.Perm.refl m) hm k t 0
      (by simpa using hlen) (fun j hj => (Nat.not_lt_zero j hj).elim) henabled
    simpa only [ctx, q, who, i, s, h0, Nat.cast_zero, zero_add] using he
  have hT : NameProg.nameM t = InstProg.tPrintM [some (InstProg.numcodeM k)] 0 T := by
    rw [CertProg.tPrintM_of_scope _ (Lob.Term.scope_name _).le]
    change NameProg.nameP.eval ![((wordnum b!"RM:0" : ℕ) : M)] = _
    rw [← InstProg.eval_cast₁, NameProg.nameP_nat]
  have hgoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] = atM Q k + 1 := by
    have hsel := GoalProg.eventgoalP_joint_ladder ham (wordnum R.encode : M) s t
    have he := (query_codes_of_names R ((Lob.Formula.noParam_iff _).mp hRp) hRs (ladderName m) T
      hL.2 hTs s t k i (ladderName_code m k) hT).2
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, q, who, he, i] using hsel
  obtain ⟨u, hu, humin, hub, hubytes, hdec⟩ := scanWord_of_check hmode (TrProg.gsCode gsC)
    (wordnum V.encode : M) w' (atM Q k) (pair s t) k hk7 hbnd2 hchk'
  obtain ⟨n, hn⟩ := RunProg.iterM_scan_of_word mode ctx q k (pair 5 (i : M)) (pair 1 1) who u
    (atM Q k) hu humin hub hubytes hgoal
    (by simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair] using hdec)
  have h2 : iterM mode (2 + n) ctx (pair 0 0) = pair 5 (i : M) := by
    rw [iterM_add, hentry, hn]
  have hs : IsWord s := by
    dsimp only [s, ladM]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  obtain ⟨hpos, hle⟩ := Installed.aid_mem_Icc hm ham
  exact ⟨k, Exists.intro (2 + n) (RunProg.trCP_of_halt mode V R gsC m s t _ (i : M) hs
    (TrialC.isWord_cast _).1 (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle) h2)⟩

/-- Truth of an implication, for generic formulas. -/
private theorem sat_imp_iff (ρ : ℕ → M) (A B : Formula) :
    sat (provOps M gsC) ρ (.imp A B) ↔
      (sat (provOps M gsC) ρ A → sat (provOps M gsC) ρ B) := Iff.rfl

/-- A tail of negations holds when its body fails everywhere. Stated for a generic body. -/
private theorem sat_tail_neg (ρ : ℕ → M) (K : ℕ) (X : Formula)
    (h : ∀ x : M, ¬ sat (provOps M gsC) (cons x ρ) X) :
    sat (provOps M gsC) ρ (tailForm K (.imp X .falsum)) := by
  simp only [tailForm, sat]
  exact fun x _ hX => h x hX

end Model

/-- The shape of an implication between closed formulas, for generic formulas. -/
private theorem imp_closed_shape {A B : Formula} (hAp : A.noParam = true) (hAs : A.scope = 0)
    (hBp : B.noParam = true) (hBs : B.scope = 0) :
    (Formula.imp A B).noParam = true ∧ (Formula.imp A B).scope = 0 := by
  simp [Formula.scope, Formula.noParam, hAp, hAs, hBp, hBs]

/-- The shape of `X → ⊥`, for a generic `X`. -/
private theorem imp_falsum_shape {X : Formula} (hp : X.noParam = true) (hs : X.scope ≤ 1) :
    (Formula.imp X .falsum).noParam = true ∧ (Formula.imp X .falsum).scope ≤ 1 := by
  simp [Formula.scope, Formula.noParam, hp, hs]

/-- A list with two entries has its head among the entries before the last. -/
private theorem head_mem_dropLast {α : Type} {m : List α} (h : 2 ≤ m.length) :
    ∃ a, m.head? = some a ∧ a ∈ m.dropLast := by
  rcases m with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · simp at h
  · simp at h
  · exact ⟨b, rfl, by simp⟩

/-- **Protection at every budget implies consistency** (Appendix C). For a menu with at least
two actions and either principal checker, PA proves `Prot_D → Con(S_*)`. -/
@[headline] theorem protectionConsistency : ProtectionConsistency := by
  intro m hm hm2 R hR
  obtain ⟨mode, hmode, rfl⟩ := principalReturns_mode hR
  obtain ⟨a, ha, hdl⟩ := head_mem_dropLast hm2
  obtain ⟨hUp, hUs⟩ := uniformProtection_shape
    (retFormula_noParam mode (verifier false gsC) gsC m)
    (retFormula_scope mode (verifier false gsC) gsC m) m
  obtain ⟨hIp, hIs⟩ := imp_closed_shape hUp hUs certConsistency_shape.1 certConsistency_shape.2
  refine paThm_tr_of_sat graphProvider_gsC hIp hIs fun M _ _ => ?_
  rw [sat_imp_iff, sat_uniformProtection, sat_certConsistency]
  rintro hprot ⟨z, hz⟩
  obtain ⟨k, hret⟩ := ladder_returns_of_falsum hmode hm hm2 ha z hz
  obtain ⟨n, hn⟩ := hprot (wordnum b!"RM:0" : M) k (TrialC.isWord_cast _).1 a hdl hret
  exact RunProg.trCP_loop mode _ gsC m _ _ n _ hn

/-- **Consistency of the installed calculus is unprovable** in PA: the second incompleteness
theorem for the certificate predicate of `S_*`. The verifier formula only meets generic lemmas,
by unification, so that its code is never computed. -/
@[headline] theorem certConsistencyUnprovable : CertConsistencyUnprovable := by
  intro h
  have hcon : ¬ (dC []).Thm .falsum := fun hf =>
    sat_of_paThm ((thm_iff rfl).mp hf) ℕ (provOps ℕ gsC) (fun _ => 0)
  refine Lob.boundedSecond (dC []) (certLaws_dC []) hcon 0 ((thm_iff rfl).mpr ?_)
  change paThm (tr gsC (tailForm 0 (.imp (boxDiv (verifier false gsC) .falsum 2) .falsum)))
  obtain ⟨hnp, hns⟩ := imp_falsum_shape
    (Lob.boxDiv_noParam (verifier_noParam false gsC) .falsum 2)
    (Lob.boxDiv_scope (verifier_scope false gsC) .falsum 2)
  refine paThm_tr_of_sat graphProvider_gsC (Lob.tailForm_noParam hnp 0)
    (Lob.tailForm_scope hns 0) fun M _ _ => ?_
  have hc := (sat_certConsistency (M := M) (fun _ => 0)).mp
    ((sat_tr (realizes graphProvider_gsC) _ certConsistency_shape.1 _).mp
      (sat_of_paThm h M (provOps M gsC) (fun _ => 0)))
  refine sat_tail_neg _ 0 _ fun x hbox => ?_
  obtain ⟨z, -, hz⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) (F := .falsum) rfl 2 x (fun _ => 0)).mp hbox
  rw [CertProg.atM_closed (G := .falsum) rfl x] at hz
  exact hc ⟨z, hz⟩

/-- **Protection at every budget is unprovable** in PA (Appendix C), for a menu with at least
two actions and either principal checker. -/
@[headline] theorem protectionUnprovable : ProtectionUnprovable := by
  intro m hm hm2 R hR h
  exact certConsistencyUnprovable (paThm_mp (protectionConsistency m hm hm2 R hR) h)

end PriorityGames.Install

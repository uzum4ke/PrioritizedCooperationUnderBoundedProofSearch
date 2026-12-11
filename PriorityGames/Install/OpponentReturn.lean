import PriorityGames.Arith.LadderRun
import PriorityGames.Arith.TreeRun
import PriorityGames.Arith.JointPrintModel
import PriorityGames.Arith.TemplateRange
import PriorityGames.Install.ClosedCertificate

/-!
# The bounded premise for recognized opponents (M22c)

The first rank with the joint end takes the ladder's enabled branch. Specializing the projection
of the joint end gives an accepted root certificate for the opposite orientation.
-/

namespace PriorityGames.Install

open PriorityGames.Abstract (act_eq act_mem opponentBlocks)
open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Guest
open PriorityGames.Guest.Canonical PriorityGames.Interpreter PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (atM checkCP)
open LadderProg (ladderP)
open MenuProg (memP wordsCode)
open RunProg (scanConfig iterM iterM_add iterM_succ)
open TrialA (Fn)
open TrialC (IsWord wlen)

private theorem opponent_ladder_entry {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (vf r : Formula) (gs : List Formula) {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (h : Recognized m p i T) (k : M) :
    let a := act m i
    let s := ladderP.eval ![k, (wordsCode m : M)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    let ctx := returnDataM vf gs m (wordnum r.encode : M) s t
    iterM .closed ((↑(i - 1 : ℕ) : M) + 2) ctx (pair 0 0) =
      scanConfig (wordnum (jointQuery b!"L_k" a) : M) k 0
        (pair 5 (Installed.aid a : M)) (pair 1 ((↑(i - 1 : ℕ) : M) + 1)) (wordnum b!"L_k" : M) := by
  let a := act m i
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  have ha : a ∈ m := act_mem h.pos h.lt.le
  have hr : LiteralProg.retP.eval ![(wordsCode m : M), t] =
      (wordsCode (opponentRange m a T) : M) := by
    simpa only [opponentRangeP, Fn.eval_call₂, Fn.eval_num, Fn.eval_var, Matrix.cons_val_zero, t]
      using opponentRangeP_model h.printed k
  have hmemb (c : Bytes) :
      memP.eval ![(wordnum c : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] ≠ 0 ↔
        c ∈ m ∧ (c = a ∨ c ∈ T.leaves) := by
    have he : c ∈ opponentRange m a T ↔ c ∈ m ∧ (c = a ∨ c ∈ T.leaves) := by
      simp [opponentRange]
    rw [← he, hr, ← InstProg.eval_cast₂, MenuProg.memP_words]
    by_cases hc : c ∈ opponentRange m a T <;> simp [hc]
  have hpos := h.pos
  have hlt := h.lt
  have hidx : i - 1 + 1 < m.length := by omega
  have hg : m[i - 1] = a := (act_eq hpos hlt.le).symm
  have hskip (j : ℕ) (hj : j < i - 1) :
      memP.eval ![(wordnum m[j] : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] = 0 := by
    have hj' : j < (m.take (i - 1)).length := by simp; omega
    have hmem : m[j] ∈ m.take (i - 1) := by
      simpa only [List.getElem_take] using List.getElem_mem hj'
    obtain ⟨hne, hafter⟩ := earlier_action hm hpos hlt hmem
    by_contra hn
    rcases ((hmemb _).mp hn).2 with he | he
    · exact hne he
    · exact hafter (h.lower _ he)
  have henabled :
      memP.eval ![(wordnum m[i - 1] : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] ≠ 0 := by
    rw [hg]
    exact (hmemb _).mpr ⟨ha, Or.inl rfl⟩
  simpa only [hg] using RunProg.iterM_ladder_entry .closed vf r gs m m (List.Perm.refl m) hm
    k t (i - 1) hidx hskip henabled

private theorem opponent_tree_entry {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (vf r : Formula) (gs : List Formula) {m : List Bytes} {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (h : Recognized m p i T) (k : M) :
    let a := act m i
    let s := ladderP.eval ![k, (wordsCode m : M)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    let ctx := returnDataM vf gs m (wordnum r.encode : M) t s
    let who := (wordnum p : M)
    let q := (wordnum (oppQuery p a) : M)
    ∃ fail, iterM .closed 2 ctx (pair 0 0) = scanConfig q k 0 (pair 2 1) (pair 2 fail) who ∧
      RunProg.stepM .closed ctx (pair 2 1) = pair 5 (Installed.aid a : M) := by
  let a := act m i
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  let qR := (wordnum (oppQuery p a) : M)
  let root := (Guest.Tree.node 0 a (.leaf a) T).mapGuards (oppQuery p)
  let rows := stackM ((ops 1 root).map (ParseProg.opCodeM (fun _ => k)))
  have hg₀ : SubstProg.nthM 0 rows = pair 1 (pair 1 (pair k qR)) := by
    simp [rows, root, Guest.Tree.mapGuards, ops, ParseProg.opCodeM, qR]
  have hg₁ : SubstProg.nthM 1 rows = pair 0 (pair 2 (wordnum a : M)) := by
    have hpush (x y tail : M) : SubstProg.nthM 1 (pair x (pair y tail + 1) + 1) = y := by
      simpa only [zero_add, SubstProg.nthM_push_zero] using
        SubstProg.nthM_push_succ x (pair y tail + 1) (0 : M)
    simp [rows, root, Guest.Tree.mapGuards, ops, ParseProg.opCodeM, hpush]
  exact RunProg.iterM_tree_entry .closed vf r gs m t s (wordnum p : M) rows
    k qR a (ladreadP_opponent h.printed k) (treeviewP_opponent h.printed k) hg₀ hg₁

private theorem sat_closed_of_halt {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (m : List Bytes) (k : M) (F G : Term) (f g l : M) (u : ℕ)
    (hF : tval (provOps M gsC) (cons k (fun _ => 0)) F = f)
    (hG : tval (provOps M gsC) (cons k (fun _ => 0)) G = g)
    (hf : IsWord f) (hg : IsWord g) (hpos : 0 < (u : M)) (hle : (u : M) ≤ (m.length : M))
    (he : iterM .closed l (returnDataM (dC m).vf gsC m (wordnum (dC m).ret.encode : M) f g)
      (pair 0 0) = pair 5 (u : M)) :
    sat (provOps M gsC) (cons k (fun _ => 0)) ((dC m).ret.many [F, G, Term.num u]) := by
  let d := dC m
  let args := [F, G, Term.num u]
  have hs : d.ret.scope ≤ args.length := retFormula_scope .closed d.vf gsC m
  change sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many args)
  rw [sat_many_env _ _ _ _ hs]
  change sat (provOps M gsC) _ (retFormula .closed d.vf gsC m)
  rw [(retIff graphProvider_gsC M .closed d.vf m).iff_]
  simp only [args, List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
    hF, hG, tval_num]
  exact ⟨l, RunProg.trCP_of_halt .closed d.vf d.ret gsC m f g l (u : M) hf hg hpos hle he⟩

/-- Bounded certificates for the two selected goals put both closed returns in the model. -/
theorem opponent_return_of_checks {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}
    (h : Recognized m p i T) (k w v : M) (hw : wlen w ≤ k) (hv : wlen v ≤ k)
    (hW : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
      atM (jointTemplate (dC m).ret (ladderName m) (opponentName p (act m i) T)
        (Installed.aid (act m i))) k] = 1)
    (hV : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), v,
      atM ((dC m).ret.many [ladderName m, opponentName p (act m i) T,
        Term.num (Installed.aid (act m i))]) k] = 1) :
    let a := act m i
    let U := ladderName m
    let W := opponentName p a T
    let b := Term.num (Installed.aid a)
    let ρ := cons k (fun _ => 0)
    sat (provOps M gsC) ρ ((dC m).ret.many [U, W, b]) ∧
      sat (provOps M gsC) ρ ((dC m).ret.many [W, U, b]) := by
  let d := dC m
  let a := act m i
  let u := Installed.aid a
  let U := ladderName m
  let W := opponentName p a T
  let b := Term.num u
  let P := jointTemplate d.ret U W u
  let Q := d.ret.many [U, W, b]
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  let rc := (wordnum d.ret.encode : M)
  let ctxL := returnDataM d.vf gsC m rc s t
  let ctxR := returnDataM d.vf gsC m rc t s
  let halt := pair (5 : M) (u : M)
  let qL := (wordnum (jointQuery b!"L_k" a) : M)
  let qR := (wordnum (oppQuery p a) : M)
  let pL := (wordnum b!"L_k" : M)
  let pR := (wordnum p : M)
  have ha : a ∈ m := act_mem h.pos h.lt.le
  have hL := opponent_ladder_entry d.vf d.ret gsC hm h k
  obtain ⟨fail, hR, hhalt⟩ := opponent_tree_entry d.vf d.ret gsC h k
  have hscope : d.ret.scope ≤ 3 := retFormula_scope .closed d.vf gsC m
  have hparam := (Lob.Formula.noParam_iff _).mp (retFormula_noParam .closed d.vf gsC m)
  have ⟨hX, hJ⟩ := query_codes_at_budget d.ret hparam hscope m p a T k
  have hgoL : GoalProg.eventgoalP.eval ![π₂ ctxL, π₁(π₁ ctxL), pair qL pL] =
      atM P k + 1 := by
    have hl := GoalProg.eventgoalP_joint_ladder ha rc s t
    calc
      _ = GoalProg.queryJP.eval ![rc, pair s t, (Installed.aid a : M)] + 1 := by
        simpa only [ctxL, returnDataM, pi₁_pair, pi₂_pair, qL, pL] using hl
      _ = _ := congrArg (· + 1) hJ
  have hp : p ≠ b!"opp" := by
    intro e
    have hf := h.printed.validid
    rw [e] at hf
    simp [validid, show b!"opp" ∈ reserved by decide] at hf
  have hgoR : GoalProg.eventgoalP.eval ![π₂ ctxR, π₁(π₁ ctxR), pair qR pR] =
      atM Q k + 1 := by
    have hl := GoalProg.eventgoalP_opponent h.printed.ident hp ha rc t s
    calc
      _ = GoalProg.queryXP.eval ![rc, pair s t, (Installed.aid a : M)] + 1 := by
        simpa only [ctxR, returnDataM, pi₁_pair, pi₂_pair, qR, pR] using hl
      _ = _ := congrArg (· + 1) hX
  obtain ⟨n, hn⟩ := RunProg.iterM_closedScan_of_check ctxL qL k halt
    (pair 1 ((↑(i - 1 : ℕ) : M) + 1)) pL w (atM P k) (TrProg.gsCode gsC)
    (by simp [ctxL, returnDataM]) hw hgoL
    (by simpa only [ctxL, returnDataM, pi₁_pair, pi₂_pair, P] using hW)
  obtain ⟨j, hj⟩ := RunProg.iterM_closedScan_of_check ctxR qR k (pair 2 1)
    (pair 2 fail) pR v (atM Q k) (TrProg.gsCode gsC) (by simp [ctxR, returnDataM]) hv hgoR
    (by simpa only [ctxR, returnDataM, pi₁_pair, pi₂_pair, Q, b, u] using hV)
  have htL : iterM .closed (((↑(i - 1 : ℕ) : M) + 2) + n) ctxL (pair 0 0) = halt := by
    rw [iterM_add, hL, hn]
  have htR : iterM .closed ((2 + j) + 1) ctxR (pair 0 0) = halt := by
    rw [iterM_succ, iterM_add, hR, hj]
    exact hhalt
  have hs : IsWord s := by
    dsimp only [s]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  have ht : IsWord t := templatePrintP_word _ _
  obtain ⟨ha₁, ha₂⟩ := Installed.aid_mem_Icc hm ha
  have ha₁' : (0 : M) < (u : M) := Nat.cast_pos.mpr ha₁
  have ha₂' : (u : M) ≤ (m.length : M) := Nat.cast_le.mpr ha₂
  exact ⟨sat_closed_of_halt m k U W s t _ u (ladderName_value m _) (opponentName_value p a T _)
      hs ht ha₁' ha₂' htL,
    sat_closed_of_halt m k W U t s _ u (opponentName_value p a T _) (ladderName_value m _)
      ht hs ha₁' ha₂' htR⟩

private theorem joint_left_taut (Q Y : Formula) : PropTaut (.imp (.and Q Y) Q) := by
  intro v
  simp only [propVal]
  cases propVal v Q <;> cases propVal v Y <;> rfl

private theorem closedTail_of_checks (m : List Bytes) (P Q : Formula)
    (hPs : P.scope ≤ 1) (hQs : Q.scope ≤ 1) (hPp : P.noParam = true) (hQp : Q.noParam = true)
    (himp : PropTaut (.imp P Q))
    (hret : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w v : M,
      wlen w ≤ k → wlen v ≤ k →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w, atM P k] = 1 →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), v, atM Q k] = 1 →
      sat (provOps M gsC) (cons k (fun _ => 0)) P) :
    ∃ K, paThm (tr gsC (tailForm K (.imp (boxHalf (dC m).vf P) P))) := by
  let d := dC m
  obtain ⟨K, hword⟩ := closed_transform_model (P := P) (Q := Q) m
    (Nat.max_le.mpr ⟨hPs, hQs⟩) (Bool.and_eq_true_iff.mpr ⟨hPp, hQp⟩) himp
  refine ⟨K, ?_⟩
  have hboxp : (boxHalf d.vf P).noParam = true := Lob.boxDiv_noParam
    (Verifier.verifier_noParam false gsC) P 2
  have hboxs : (boxHalf d.vf P).scope ≤ 1 := Lob.boxDiv_scope
    (Verifier.verifier_scope false gsC) P 2
  have hnp : (Formula.imp (boxHalf d.vf P) P).noParam = true :=
    Bool.and_eq_true_iff.mpr ⟨hboxp, hPp⟩
  have hns : (Formula.imp (boxHalf d.vf P) P).scope ≤ 1 := Nat.max_le.mpr ⟨hboxs, hPs⟩
  apply paThm_tr_of_sat graphProvider_gsC (Lob.tailForm_noParam hnp K) (Lob.tailForm_scope hns K)
  intro M _ _
  simp only [tailForm, sat, tval_num]
  intro k hk hbBox
  obtain ⟨w, hbnd, hchk⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hPp 2 k (fun _ => 0)).mp hbBox
  obtain ⟨v, hv, hchk'⟩ := hword M k w hk hbnd hchk
  exact hret M k w v (hbnd.trans (model_half_le k)) hv hchk hchk'

private theorem premise8_of_paTail (d : LobData) (hpa : d.prov = paProv) (R : Formula)
    (x : ℕ → Frame) (a : Bytes) (P : Formula) (K : ℕ)
    (hUniform : Uniform P (fun k => queryJ R (x k) (Installed.aid a)))
    (hTail : paThm (tr d.gs (tailForm K (.imp (boxHalf d.vf P) P)))) :
    Premise8 d R x a :=
  ⟨P, K, hUniform, (thm_iff hpa).mpr hTail⟩

private theorem opponent_formula_bounds (R : Formula) (hR : R.noParam = true)
    (hRs : R.scope ≤ 3) (m : List Bytes) (p a : Bytes) (T : Tree Bytes Bytes) :
    let U := ladderName m
    let W := opponentName p a T
    let u := Installed.aid a
    let Q := R.many [U, W, Term.num u]
    (jointTemplate R U W u).noParam = true ∧ Q.noParam = true ∧ Q.scope ≤ 1 := by
  let U := ladderName m
  let W := opponentName p a T
  let u := Installed.aid a
  let Q := R.many [U, W, Term.num u]
  let Y := R.many [W, U, Term.num u]
  have hU : U.noParam = true ∧ U.scope ≤ 1 := ladderName_shape m
  have hW : W.noParam = true ∧ W.scope ≤ 1 := opponentName_shape p a T
  have hQp : Q.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hYp : Y.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hQs : Q.scope ≤ 1 := Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2, Term.scope_num])
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hQp, hYp⟩, hQp, hQs⟩

private theorem sat_joint_template {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (R : Formula) (U W : Term) (u : ℕ) (k : M) :
    sat (provOps M gsC) (cons k (fun _ => 0)) (jointTemplate R U W u) ↔
      sat (provOps M gsC) (cons k (fun _ => 0)) (R.many [U, W, Term.num u]) ∧
      sat (provOps M gsC) (cons k (fun _ => 0)) (R.many [W, U, Term.num u]) :=
  Iff.rfl

/-- Lemma 16 for the concrete closed interpretation, including both model return traces. -/
@[headline] theorem lemma16_dC {m : List Bytes} (hm : Installed.menugood m = true) :
    Lemma16 (dC m) m := by
  intro p i T h
  let d := dC m
  let a := act m i
  let U := ladderName m
  let W := opponentName p a T
  let u := Installed.aid a
  let Q := d.ret.many [U, W, Term.num u]
  let Y := d.ret.many [W, U, Term.num u]
  let P := jointTemplate d.ret U W u
  have hR : d.ret.noParam = true := retFormula_noParam .closed d.vf gsC m
  have hRs : d.ret.scope ≤ 3 := retFormula_scope .closed d.vf gsC m
  have hP := opponentJoint_uniform hRs m p a T
  obtain ⟨hPp, hQp, hQs⟩ := opponent_formula_bounds d.ret hR hRs m p a T
  obtain ⟨K, hK⟩ := closedTail_of_checks m P Q hP.1 hQs hPp hQp (joint_left_taut Q Y) (by
    intro M _ _ k w v hw hv hChk hProj
    exact (sat_joint_template d.ret U W u k).mpr
      (opponent_return_of_checks hm h k w v hw hv hChk hProj))
  exact premise8_of_paTail d rfl d.ret (templateFrame m p a T) a P K hP hK

end PriorityGames.Install

import PriorityGames.Arith.JointPrintModel
import PriorityGames.Arith.LadderOpaque
import PriorityGames.Arith.LadderRun
import PriorityGames.Install.ClosedCertificate
import PriorityGames.Lob.Coordinate

/-!
# The bounded premise for ladder pairs (M22d)

The common first action is enabled at each ladder. The input joint certificate supplies the
first scan, and a word obtained by conjunction exchange supplies the reversed scan.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Guest
open PriorityGames.Interpreter PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (atM checkCP)
open RunProg (scanConfig iterM iterM_add trCP)
open MenuProg (memP wordsCode)
open LadderProg (ladderP)
open Verifier (verifier verifier_noParam verifier_scope)
open TrialA (Fn)
open TrialC (IsWord wlen)

private theorem ladderHalt_of_check {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} {a : Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m) (ha : l.head? = some a) (k w : M)
    (hBudget : wlen w ≤ k)
    (hCheck : (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dC m).vf.encode : M), w,
        atM (jointTemplate (dC m).ret (ladderName l) (ladderName r) (Installed.aid a)) k] = 1) :
    ∃ n, (trCP .closed).eval ![returnDataM (dC m).vf gsC m
      (wordnum (dC m).ret.encode : M) (ladderP.eval ![k, (wordsCode l : M)])
      (ladderP.eval ![k, (wordsCode r : M)]), n, (Installed.aid a : M)] = 1 := by
  let d := dC m
  let s := ladderP.eval ![k, (wordsCode l : M)]
  let t := ladderP.eval ![k, (wordsCode r : M)]
  let ctx := returnDataM d.vf gsC m (wordnum d.ret.encode : M) s t
  let q := (wordnum (jointQuery b!"L_k" a) : M)
  let who := (wordnum b!"L_k" : M)
  let i := (Installed.aid a : M)
  let P := jointTemplate d.ret (ladderName l) (ladderName r) (Installed.aid a)
  have hlm := Lob.menugood_perm hl hm
  have hrm := Lob.menugood_perm hr hm
  have hal := List.mem_of_mem_head? ha
  have ham := hl.mem_iff.mp hal
  have hlen : 1 < l.length := by rw [hl.length_eq]; omega
  have h0 : l[0] = a := by
    cases l with
    | nil => simp at hlen
    | cons b bs => exact Option.some.inj ha
  have hret : LiteralProg.retP.eval ![(wordsCode l : M), t] = (wordsCode l : M) := by
    simpa only [ladderRangeP, Fn.eval_call₂, Fn.eval_num, Fn.eval_var, Matrix.cons_val_zero, t]
      using ladderRangeP_model l hrm k
  have henabled : memP.eval ![(wordnum l[0] : M),
      LiteralProg.retP.eval ![(wordsCode l : M), t]] ≠ 0 := by
    rw [h0, hret, ← InstProg.eval_cast₂, MenuProg.memP_words]
    simp [hal]
  have hentry : iterM .closed 2 ctx (pair 0 0) = scanConfig q k 0 (pair 5 i) (pair 1 1) who := by
    have he := RunProg.iterM_ladder_entry .closed d.vf d.ret gsC m l hl hlm k t 0
      (by simpa using hlen)
      (fun j hj => (Nat.not_lt_zero j hj).elim) henabled
    simpa only [ctx, q, who, i, s, h0, Nat.cast_zero, zero_add] using he
  have hR : d.ret.noParam = true := retFormula_noParam .closed d.vf gsC m
  have hsR : d.ret.scope ≤ 3 := retFormula_scope .closed d.vf gsC m
  have hgoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] =
      atM P k + 1 := by
    have hsel := GoalProg.eventgoalP_joint_ladder ham (wordnum d.ret.encode : M) s t
    have he := ladderJoint_code d.ret ((Lob.Formula.noParam_iff _).mp hR)
      hsR l r (Installed.aid a) k
    change GoalProg.queryJP.eval ![(wordnum d.ret.encode : M), pair s t, i] = atM P k at he
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, q, who, he, i] using hsel
  have hc : (checkCP false (TrProg.gsCode gsC)).eval
      ![π₁(π₂(π₁ ctx)), w, atM P k] = 1 := by
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, d, P] using hCheck
  obtain ⟨n, hn⟩ := RunProg.iterM_closedScan_of_check ctx q k (pair 5 i) (pair 1 1) who w
    (atM P k) (TrProg.gsCode gsC) (by simp [ctx, returnDataM]) hBudget hgoal hc
  have h2 : iterM .closed (2 + n) ctx (pair 0 0) = pair 5 i := by
    rw [iterM_add, hentry, hn]
  have hs : IsWord s := by
    dsimp only [s]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  have ht : IsWord t := by
    dsimp only [t]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  obtain ⟨hpos, hle⟩ := Installed.aid_mem_Icc hm ham
  have hi₀ : (0 : M) < (Installed.aid a : M) := Nat.cast_pos.mpr hpos
  have hi₁ : (Installed.aid a : M) ≤ (m.length : M) := Nat.cast_le.mpr hle
  exact ⟨2 + n, RunProg.trCP_of_halt .closed d.vf d.ret gsC m s t _ i hs ht
    hi₀ hi₁ h2⟩

private theorem sat_ladderReturn_of_check {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} {a : Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m) (ha : l.head? = some a) (k w : M)
    (hBudget : wlen w ≤ k)
    (hCheck : (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dC m).vf.encode : M), w,
        atM (jointTemplate (dC m).ret (ladderName l) (ladderName r) (Installed.aid a)) k] = 1) :
    sat (provOps M gsC) (cons k (fun _ => 0))
      ((dC m).ret.many [ladderName l, ladderName r, Term.num (Installed.aid a)]) := by
  let d := dC m
  let args := [ladderName l, ladderName r, Term.num (Installed.aid a)]
  have hs : d.ret.scope ≤ args.length := retFormula_scope .closed d.vf gsC m
  change sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many args)
  rw [sat_many_env _ _ _ _ hs]
  change sat (provOps M gsC) _ (retFormula .closed d.vf gsC m)
  rw [(retIff graphProvider_gsC M .closed d.vf m).iff_]
  simp only [args, List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
    ladderName_value, tval_num, cons_zero]
  exact ladderHalt_of_check hm hm2 hl hr ha k w hBudget hCheck

/-- The premise (8) for two orderings with the same first action, using the installed closed
checker. -/
@[headline] theorem ladderExchange_dC {m : List Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) : LadderExchangePremise (dC m) m := by
  intro l r a hl hr ha hb
  let d := dC m
  let U := ladderName l
  let W := ladderName r
  let i := Installed.aid a
  let X := d.ret.many [U, W, Term.num i]
  let Y := d.ret.many [W, U, Term.num i]
  let P := Formula.and X Y
  let Q := Formula.and Y X
  have hR := retFormula_noParam .closed d.vf gsC m
  have hRs := retFormula_scope .closed d.vf gsC m
  have hU : U.noParam = true ∧ U.scope ≤ 1 := ladderName_shape l
  have hW : W.noParam = true ∧ W.scope ≤ 1 := ladderName_shape r
  have hXs : X.scope ≤ 1 := Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2, Term.scope_num])
  have hYs : Y.scope ≤ 1 := Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2, Term.scope_num])
  have hXp : X.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hYp : Y.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hPs : P.scope ≤ 1 := Nat.max_le.mpr ⟨hXs, hYs⟩
  have hQs : Q.scope ≤ 1 := Nat.max_le.mpr ⟨hYs, hXs⟩
  have hPp : P.noParam = true := by simp [P, Formula.noParam, hXp, hYp]
  have hQp : Q.noParam = true := by simp [Q, Formula.noParam, hXp, hYp]
  have hlogic : PropTaut (.imp P Q) := by
    intro v
    simp only [P, Q, propVal]
    cases propVal v X <;> cases propVal v Y <;> rfl
  obtain ⟨K, hword⟩ := closed_transform_model (P := P) (Q := Q) m
    (Nat.max_le.mpr ⟨hPs, hQs⟩) (Bool.and_eq_true_iff.mpr ⟨hPp, hQp⟩) hlogic
  refine ⟨P, K, ladderJoint_uniform hRs l r a, (thm_iff rfl).mpr ?_⟩
  have hvp := verifier_noParam false gsC
  have hvs := verifier_scope false gsC
  have hboxp : (boxHalf d.vf P).noParam = true := Lob.boxDiv_noParam hvp P 2
  have hboxs : (boxHalf d.vf P).scope ≤ 1 := Lob.boxDiv_scope hvs P 2
  have hnp : (Formula.imp (boxHalf d.vf P) P).noParam = true :=
    Bool.and_eq_true_iff.mpr ⟨hboxp, hPp⟩
  have hns : (Formula.imp (boxHalf d.vf P) P).scope ≤ 1 := Nat.max_le.mpr ⟨hboxs, hPs⟩
  apply paThm_tr_of_sat graphProvider_gsC (Lob.tailForm_noParam hnp K) (Lob.tailForm_scope hns K)
  intro M _ _
  simp only [tailForm, sat, tval_num]
  intro k hk hbBox
  obtain ⟨w, hbnd, hchk⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hPp 2 k (fun _ => 0)).mp hbBox
  obtain ⟨w', hbnd', hchk'⟩ := hword M k w hk hbnd hchk
  have hw : wlen w ≤ k := hbnd.trans (model_half_le k)
  exact ⟨sat_ladderReturn_of_check hm hm2 hl hr ha k w hw hchk,
    sat_ladderReturn_of_check hm hm2 hr hl hb k w' hbnd' hchk'⟩

end PriorityGames.Install

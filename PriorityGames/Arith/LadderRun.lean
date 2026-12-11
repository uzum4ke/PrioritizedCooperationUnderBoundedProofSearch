import PriorityGames.Arith.LadderModel
import PriorityGames.Arith.ScanModel

/-!
# The ladder's initial stages at a model budget (M22b)

At a fixed nondefault menu position, the membership tests give the entire prefix up to the
first enabled search. The model can contain arbitrary opponent words and budget values.
-/

namespace PriorityGames.Arith.RunProg

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC (wcat_cast)
open MenuProg (wordsCode aidP memP)
open TextProg (lenLP)
open InstProg (eval_cast₁ eval_cast₂ eval_wordC)
open LadderProg (ladderP ladreadP_ladder eval_cast₃)
open StepProg (Mode initP stageP stageBodyP allInG menuLen)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem len_menu (m : List Bytes) : lenLP.eval ![(wordsCode m : V)] = (m.length : V) := by
  rw [← eval_cast₁]
  simp [wordsCode, TextProg.lenLP_nat]

private theorem initP_ladder (m order : List Bytes) (hp : order.Perm m)
    (hm : Installed.menugood order = true) (k t : V) :
    initP.eval ![(wordsCode m : V), pair (ladderP.eval ![k, (wordsCode order : V)]) t] =
      pair 1 0 := by
  have he : allInG.eval ![(m.length : V), (wordsCode m : V), (wordsCode order : V)] = 1 := by
    rw [eval_cast₃, StepProg.allInG_nat m order _ le_rfl]
    have h : (m.all fun a => decide (a ∈ order)) = true := List.all_eq_true.mpr
      (fun a ha => decide_eq_true (hp.mem_iff.mpr ha))
    simp [h]
  have hNZ (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [initP, menuLen, ladreadP_ladder hm k, len_menu, hp.length_eq, he, hNZ, StepProg.stageC]

private theorem stageP_ladder (order : List Bytes) (hm : Installed.menugood order = true)
    (k t : V) (i : ℕ) (hi : i + 1 < order.length) :
    stageP.eval ![pair (ladderP.eval ![k, (wordsCode order : V)]) t, (i : V)] =
      if memP.eval ![(wordnum order[i] : V), LiteralProg.retP.eval ![(wordsCode order : V), t]] = 0
      then pair 1 ((i : V) + 1) else
        scanConfig (wordnum (jointQuery b!"L_k" order[i]) : V) k 0
          (pair 5 (Installed.aid order[i] : V)) (pair 1 ((i : V) + 1)) (wordnum b!"L_k" : V) := by
  have hlen₁ : (i : V) < (order.length : V) := by
    exact_mod_cast (show i < order.length by omega)
  have hlen₂ : (i : V) + 1 ≠ (order.length : V) := by
    exact_mod_cast (Nat.ne_of_lt hi)
  have hget : SubstProg.nthP.eval ![(i : V), (wordsCode order : V)] = (wordnum order[i] : V) := by
    rw [← eval_cast₂]
    simp [wordsCode, TableProg.nthP_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < order.length by omega)]
  have ha : aidP.eval ![(wordnum order[i] : V)] = (Installed.aid order[i] : V) := by
    rw [← eval_cast₁, MenuProg.aidP_nat]
  have hNZ (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [stageP, stageBodyP, menuLen, ladreadP_ladder hm k, len_menu, hlen₁, hlen₂, hget, ha,
    StepProg.stageC, StepProg.scanC, StepProg.haltC, scanConfig, GoalProg.jointQueryP,
    GoalProg.ownP, GoalProg.otherP, jointQuery, ownQuery, otherQuery, Guest.Canonical.oppQuery,
    eval_wordC, wcat_cast, hNZ]

/-- For a nondefault stage whose label is enabled, the interpreter arrives at that search after
initialization and the earlier, disabled stages. -/
theorem iterM_ladder_entry (mode : Mode) (vf r : Formula) (gs : List Formula)
    (m order : List Bytes) (hp : order.Perm m) (hm : Installed.menugood order = true)
    (k t : V) (i : ℕ) (hi : i + 1 < order.length)
    (hskip : ∀ j (hj : j < i),
      memP.eval ![(wordnum order[j] : V), LiteralProg.retP.eval ![(wordsCode order : V), t]] = 0)
    (henabled : memP.eval
      ![(wordnum order[i] : V), LiteralProg.retP.eval ![(wordsCode order : V), t]] ≠ 0) :
    let ctx := returnDataM vf gs m (wordnum r.encode : V)
      (ladderP.eval ![k, (wordsCode order : V)]) t
    iterM mode ((i : V) + 2) ctx (pair 0 0) =
      scanConfig (wordnum (jointQuery b!"L_k" order[i]) : V) k 0
        (pair 5 (Installed.aid order[i] : V)) (pair 1 ((i : V) + 1)) (wordnum b!"L_k" : V) := by
  let src := ladderP.eval ![k, (wordsCode order : V)]
  let ctx := returnDataM vf gs m (wordnum r.encode : V) src t
  have stage (j : ℕ) : stepM mode ctx (pair 1 (j : V)) =
      stageP.eval ![pair src t, (j : V)] := by
    simp [stepM, StepProg.stepP, returnDataM, ctx]
  have reach : ∀ j : ℕ, j ≤ i →
      iterM mode ((j : V) + 1) ctx (pair 0 0) = pair 1 (j : V) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, iterM_succ, iterM_zero]
      simp [stepM, StepProg.stepP, returnDataM, ctx, src,
        initP_ladder m order hp hm k t]
    | succ j ih =>
      intro hj
      rw [Nat.cast_succ, iterM_succ, ih (by omega), stage,
        stageP_ladder order hm k t j (by omega), ite_eq_left (hskip j (by omega))]
  change iterM mode ((i : V) + 2) ctx (pair 0 0) = _
  rw [show (i : V) + 2 = ((i : V) + 1) + 1 by ring, iterM_succ, reach i le_rfl, stage,
    stageP_ladder order hm k t i hi, ite_eq_right henabled]

end PriorityGames.Arith.RunProg

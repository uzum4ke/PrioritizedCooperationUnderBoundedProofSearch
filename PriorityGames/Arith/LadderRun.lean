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

/-! ## The ladder at a standard budget (M24)

At a standard budget a scan has finitely many ranks, all standard. The run of the ladder
against an arbitrary partner word therefore has two outcomes: some standard word decodes to the
joint goal of a nondefault stage, or the ladder halts with its default action after a standard
number of steps. -/

/-- A live rank: the word of the rank decodes to the goal of the scan, or the scan moves to the
next rank. -/
theorem stepM_scan_cases (mode : Mode) (ctx q k j yes no who : V)
    (h : RankProg.rankwordP.eval ![k, j] ≠ 0) :
    (GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] ≠ 0 ∧
      mode.decodeP.eval ![RankProg.rankwordP.eval ![k, j] - 1, π₂(π₁ ctx), π₂(π₂ ctx)] =
        GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who]) ∨
      stepM mode ctx (scanConfig q k j yes no who) = scanConfig q k (j + 1) yes no who := by
  let w := RankProg.rankwordP.eval ![k, j] - 1
  let g := GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who]
  by_cases hl : (3 : V) ≤ TrialC.wlen w
  · by_cases hg : g = 0
    · right
      simp [stepM, StepProg.stepP, scanConfig, StepProg.scanP, StepProg.scanC, h, w, g,
        hl.not_gt, hg]
    · by_cases hd : mode.decodeP.eval ![w, π₂(π₁ ctx), π₂(π₂ ctx)] = g
      · exact Or.inl ⟨hg, hd⟩
      · right
        simp [stepM, StepProg.stepP, scanConfig, StepProg.scanP, StepProg.scanC, h, w, g,
          hl.not_gt, hg, hd]
  · right
    simp [stepM, StepProg.stepP, scanConfig, StepProg.scanP, StepProg.scanC, h, w,
      lt_of_not_ge hl]

/-- A rank without a word ends the scan at its failure continuation. -/
theorem stepM_scan_dead (mode : Mode) (ctx q k j yes no who : V)
    (h : RankProg.rankwordP.eval ![k, j] = 0) :
    stepM mode ctx (scanConfig q k j yes no who) = no := by
  simp [stepM, StepProg.stepP, scanConfig, StepProg.scanP, StepProg.scanC, h]

/-- **A scan at a standard budget.** Some standard word decodes to the goal of the scan, or the
scan reaches its failure continuation after a standard number of steps. -/
theorem iterM_scan_standard (mode : Mode) (ctx q yes no who : V) (k : ℕ) :
    (∃ w : Bytes, GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] ≠ 0 ∧
      mode.decodeP.eval ![(wordnum w : V), π₂(π₁ ctx), π₂(π₂ ctx)] =
        GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who]) ∨
      ∃ n : ℕ, iterM mode (n : V) ctx (scanConfig q (k : V) 0 yes no who) = no := by
  by_cases hfound : ∃ w : Bytes,
      GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] ≠ 0 ∧
      mode.decodeP.eval ![(wordnum w : V), π₂(π₁ ctx), π₂(π₂ ctx)] =
        GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who]
  · exact Or.inl hfound
  right
  have hrank (j : ℕ) : RankProg.rankwordP.eval ![(k : V), (j : V)] =
      ((WireProg.optB (Words.rankword k j) : ℕ) : V) := by
    rw [← eval_cast₂, RankProg.rankwordP_nat]
  have hstep : ∀ d : ℕ, d ≤ Words.searchSize 100 k →
      iterM mode (d : V) ctx (scanConfig q (k : V) 0 yes no who) =
        scanConfig q (k : V) (d : V) yes no who := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : d < Words.searchSize 100 k := hd
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Abstract.rankword_isSome_iff.mpr hlt)
      have hr : RankProg.rankwordP.eval ![(k : V), (d : V)] = (wordnum w : V) + 1 := by
        rw [hrank, hw]
        simp [WireProg.optB]
      have hne : RankProg.rankwordP.eval ![(k : V), (d : V)] ≠ 0 := by
        rw [hr]
        exact ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
      push_cast
      rw [iterM_succ, ih (Nat.le_of_lt hlt)]
      rcases stepM_scan_cases mode ctx q (k : V) (d : V) yes no who hne with ⟨hg, hdec⟩ | hnext
      · rw [hr, add_tsub_cancel_right] at hdec
        exact absurd ⟨w, hg, hdec⟩ hfound
      · exact hnext
  refine ⟨Words.searchSize 100 k + 1, ?_⟩
  push_cast
  rw [iterM_succ, hstep _ le_rfl]
  apply stepM_scan_dead
  have hnone : Words.rankword k (Words.searchSize 100 k) = none := by
    rw [← Option.not_isSome_iff_eq_none, Abstract.rankword_isSome_iff]
    exact Nat.lt_irrefl _
  rw [hrank, hnone]
  simp [WireProg.optB]

private theorem stageP_ladder_last (order : List Bytes) (hm : Installed.menugood order = true)
    (k t : V) (i : ℕ) (hi : i + 1 = order.length) :
    stageP.eval ![pair (ladderP.eval ![k, (wordsCode order : V)]) t, (i : V)] =
      pair 5 (Installed.aid (order[i]'(by omega)) : V) := by
  have hil : i < order.length := by omega
  have hlen₁ : (i : V) < (order.length : V) := by exact_mod_cast hil
  have hlen₂ : (i : V) + 1 = (order.length : V) := by exact_mod_cast hi
  have hget : SubstProg.nthP.eval ![(i : V), (wordsCode order : V)] = (wordnum order[i] : V) := by
    rw [← eval_cast₂]
    simp [wordsCode, TableProg.nthP_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hil]
  have ha : aidP.eval ![(wordnum order[i] : V)] = (Installed.aid order[i] : V) := by
    rw [← eval_cast₁, MenuProg.aidP_nat]
  have hNZ (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [stageP, stageBodyP, menuLen, ladreadP_ladder hm k, len_menu, hlen₁, hlen₂, hget, ha,
    StepProg.haltC, hNZ]

/-- **The ladder at a standard budget against an arbitrary partner.** Some standard word decodes
to the joint goal of a nondefault stage, or the run halts with the default action after a
standard number of steps. -/
theorem iterM_ladder_standard (mode : Mode) (vf r : Formula) (gs : List Formula)
    (m : List Bytes) (hm : Installed.menugood m = true) (hne : m ≠ []) (k : ℕ) (t : V) :
    let ctx := returnDataM vf gs m (wordnum r.encode : V)
      (ladderP.eval ![(k : V), (wordsCode m : V)]) t
    (∃ (i : ℕ) (hi : i + 1 < m.length) (w : Bytes),
      GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx),
          pair (wordnum (jointQuery b!"L_k" m[i]) : V) (wordnum b!"L_k" : V)] ≠ 0 ∧
        mode.decodeP.eval ![(wordnum w : V), π₂(π₁ ctx), π₂(π₂ ctx)] =
          GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx),
            pair (wordnum (jointQuery b!"L_k" m[i]) : V) (wordnum b!"L_k" : V)]) ∨
      ∃ n : ℕ, iterM mode (n : V) ctx (pair 0 0) =
        pair 5 (Installed.aid (m.getLast hne) : V) := by
  intro ctx
  by_cases hfound : ∃ (i : ℕ) (hi : i + 1 < m.length) (w : Bytes),
      GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx),
          pair (wordnum (jointQuery b!"L_k" m[i]) : V) (wordnum b!"L_k" : V)] ≠ 0 ∧
        mode.decodeP.eval ![(wordnum w : V), π₂(π₁ ctx), π₂(π₂ ctx)] =
          GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx),
            pair (wordnum (jointQuery b!"L_k" m[i]) : V) (wordnum b!"L_k" : V)]
  · exact Or.inl hfound
  right
  have hlen : 0 < m.length := List.length_pos_iff.mpr hne
  have stage (j : ℕ) : stepM mode ctx (pair 1 (j : V)) =
      stageP.eval ![pair (ladderP.eval ![(k : V), (wordsCode m : V)]) t, (j : V)] := by
    simp [stepM, StepProg.stepP, returnDataM, ctx]
  have reach : ∀ i : ℕ, i + 1 ≤ m.length →
      ∃ n : ℕ, iterM mode (n : V) ctx (pair 0 0) = pair 1 (i : V) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 : iterM mode ((0 : V) + 1) ctx (pair 0 0) = pair 1 0 := by
        rw [iterM_succ, iterM_zero]
        simp [stepM, StepProg.stepP, returnDataM, ctx,
          initP_ladder m m (List.Perm.refl m) hm (k : V) t]
      exact ⟨1, by simpa using h1⟩
    | succ i ih =>
      intro hi
      obtain ⟨n, hn⟩ := ih (by omega)
      have hi' : i + 1 < m.length := by omega
      by_cases hmem : memP.eval
          ![(wordnum m[i] : V), LiteralProg.retP.eval ![(wordsCode m : V), t]] = 0
      · refine ⟨n + 1, ?_⟩
        push_cast
        rw [iterM_succ, hn, stage, stageP_ladder m hm (k : V) t i hi', ite_eq_left hmem]
      · have hscan : stepM mode ctx (pair 1 (i : V)) =
            scanConfig (wordnum (jointQuery b!"L_k" m[i]) : V) (k : V) 0
              (pair 5 (Installed.aid m[i] : V)) (pair 1 ((i : V) + 1))
              (wordnum b!"L_k" : V) := by
          rw [stage, stageP_ladder m hm (k : V) t i hi', ite_eq_right hmem]
        rcases iterM_scan_standard mode ctx (wordnum (jointQuery b!"L_k" m[i]) : V)
            (pair 5 (Installed.aid m[i] : V)) (pair 1 ((i : V) + 1)) (wordnum b!"L_k" : V) k
          with ⟨w, hg, hd⟩ | ⟨n', hn'⟩
        · exact absurd ⟨i, hi', w, hg, hd⟩ hfound
        · refine ⟨n + 1 + n', ?_⟩
          push_cast
          rw [iterM_add, iterM_succ, hn, hscan, hn']
  obtain ⟨n, hn⟩ := reach (m.length - 1) (by omega)
  refine ⟨n + 1, ?_⟩
  push_cast
  rw [iterM_succ, hn, stage, stageP_ladder_last m hm (k : V) t (m.length - 1) (by omega)]
  simp [List.getLast_eq_getElem]

/-- Two halts of one run carry the same action. -/
theorem halt_unique (mode : Mode) {ctx c n n' a a' : V}
    (h : iterM mode n ctx c = pair 5 a) (h' : iterM mode n' ctx c = pair 5 a') : a = a' := by
  rcases le_total n n' with hle | hle
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hle
    rw [iterM_add, h, iterM_halt] at h'
    exact (pair_ext_iff.mp h').2
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hle
    rw [iterM_add, h', iterM_halt] at h
    exact ((pair_ext_iff.mp h).2).symm

end PriorityGames.Arith.RunProg


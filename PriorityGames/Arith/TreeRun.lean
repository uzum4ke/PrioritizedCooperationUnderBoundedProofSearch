import PriorityGames.Arith.CompileRootModel
import PriorityGames.Arith.ScanModel

/-!
# The interpreter's positive tree branch (M22b and M22c)

The first guard takes two steps to reach its scan. Its success continuation is address one,
where the compiled positive leaf returns its action in one step.
-/

namespace PriorityGames.Arith.RunProg

open PriorityGames.Bytes PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open MenuProg (wordsCode aidP)
open StepProg (Mode stepP initP initTreeP treeP treeInstrP)
open SubstProg (nthM dropM nthM_eq dropM_succ)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

set_option maxHeartbeats 500000 in
-- Reducing the two length-independent stack projections uses more than the default budget.
private theorem rows_first_two {rows guard leaf : V} (hg : nthM 0 rows = guard)
    (hl : nthM 1 rows = leaf) (h : leaf ≠ 0) :
    rows = pair guard (pair leaf (dropM 2 rows) + 1) + 1 := by
  have hrest : dropM 1 rows ≠ 0 := by
    intro he
    rw [nthM_eq, he, zero_tsub, SubstProg.pi₁_zero_model] at hl
    exact h hl.symm
  have hn : rows ≠ 0 := by
    intro e
    exact hrest (by rw [e, SubstProg.dropM_nil])
  have hd : dropM 1 rows = π₂ (rows - 1) := by
    simpa only [zero_add, SubstProg.dropM_zero] using dropM_succ (0 : V) rows
  have hd' : dropM 2 rows = π₂ (dropM 1 rows - 1) := by
    simpa only [one_add_one_eq_two] using dropM_succ (1 : V) rows
  have hg' : π₁ (rows - 1) = guard := by
    simpa only [nthM_eq, SubstProg.dropM_zero] using hg
  have hl' : π₁ (dropM 1 rows - 1) = leaf := by
    simpa only [nthM_eq] using hl
  calc
    rows = pair guard (dropM 1 rows) + 1 := by
      simpa only [← hd, hg'] using CertProg.eq_pair_of_ne_zero hn
    _ = _ := by
      have he : dropM 1 rows = pair leaf (dropM 2 rows) + 1 := by
        simpa only [← hd', hl'] using CertProg.eq_pair_of_ne_zero hrest
      rw [he]

/-- For a source that reads as a tree, the two leading rows fix the scan and its positive
continuation in any interpreter mode. -/
theorem iterM_tree_entry (mode : Mode) (vf r : Formula) (gs : List Formula) (m : List Bytes)
    (s t who rows k q : V) (a : Bytes)
    (hL : LadderProg.ladreadP.eval ![s] = 0)
    (hview : LiteralProg.treeviewP.eval ![(wordsCode m : V), s] = pair who rows + 1)
    (hguard : nthM 0 rows = pair 1 (pair 1 (pair k q)))
    (hleaf : nthM 1 rows = pair 0 (pair 2 (wordnum a : V))) :
    let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
    ∃ fail, iterM mode 2 ctx (pair 0 0) = scanConfig q k 0 (pair 2 1) (pair 2 fail) who ∧
      stepM mode ctx (pair 2 1) = pair 5 (Installed.aid a : V) := by
  let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
  have hn (z : V) : z + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hl : pair (0 : V) (pair 2 (wordnum a : V)) ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : V) < 2)
      ((le_pair_left 2 (wordnum a : V)).trans (le_pair_right 0 _)))
  have he := CompileProg.compileP_positive k q (wordnum a : V) (dropM 2 rows)
  dsimp only at he
  rw [← rows_first_two hguard hleaf hl] at he
  obtain ⟨fail, h₀, h₁⟩ := he
  have hinit : stepM mode ctx (pair 0 0) = pair 2 0 := by
    simp [stepM, stepP, ctx, returnDataM, initP, initTreeP, hL, hview, hn, StepProg.pcC]
  have htree (j : V) : stepM mode ctx (pair 2 j) =
      treeInstrP.eval ![j, who, nthM j (CompileProg.compileP.eval ![(0 : V), rows])] := by
    simp [stepM, stepP, ctx, returnDataM, treeP, hview, hn, CompileProg.fetchP,
      nthP_eval_eq_nthM]
  have ha : aidP.eval ![(wordnum a : V)] = (Installed.aid a : V) := by
    rw [← InstProg.eval_cast₁, MenuProg.aidP_nat]
  refine ⟨fail, ?_, ?_⟩
  · conv_lhs => rw [show (2 : V) = (0 + 1) + 1 by norm_num]
    rw [iterM_succ, iterM_succ, iterM_zero, hinit, htree, h₀]
    simp [treeInstrP, StepProg.scanC, StepProg.pcC, scanConfig, hn]
  · rw [htree, h₁]
    simp [treeInstrP, StepProg.haltC, hn, ha]

end PriorityGames.Arith.RunProg

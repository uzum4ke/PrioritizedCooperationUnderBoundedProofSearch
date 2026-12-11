import PriorityGames.Install.Concrete
import PriorityGames.Arith.TemplateStatement

/-!
# The paired trace statements (M25a)

The same `trCP` program used by the return fixed point checks each component of a pair of
step counts. Count witnesses present the first-return traces through the M21c equivalence.
The matrix accepts zero outside the stated tail. The third input is the proposed witness,
and on the closed tail the second input is unused.
-/

namespace PriorityGames.Install

open PriorityGames.Abstract (opponentBlocks)
open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open StepProg (Mode)
open InstProg (ifEq ltP)

/-- A paired count witnesses both operational returns at the frame and its swap. -/
noncomputable def pairedTraceP {n : ℕ} (mode : Mode) (m : List Bytes) (a : Bytes)
    (s t w : Fn n) : Fn n :=
  let v := (dC m).vf
  let r := retFormula mode v gsC m
  let common := Fn.pr (.num (MenuProg.wordsCode m))
    (.pr (.num (wordnum v.encode)) (.num (TrProg.gsCode gsC)))
  let ctx := fun s t => Fn.pr common (.pr (.num (wordnum r.encode)) (.pr s t))
  .mul (.call₃ (RunProg.trCP mode) (ctx s t) w.fst (.num (Installed.aid a)))
    (.call₃ (RunProg.trCP mode) (ctx t s) w.snd (.num (Installed.aid a)))

/-- The contextual domain test of Corollary 28, on the free budget and source code. -/
def contextualTraceGuard (m : List Bytes) (i K : ℕ) : Fn 3 :=
  .mul (ltP (.num K) (.var 0))
    (.call₃ GoodProg.goodCore (.num (Installed.menucode m)) (.num i) (.pr (.var 0) (.var 1)))

/-- The paired-count matrix for one contextual priority. -/
noncomputable def contextualTraceMatrix (m : List Bytes) (i K : ℕ) : Fn 3 :=
  let s := Fn.call₂ LadderProg.ladderP (.var 0) (.num (MenuProg.wordsCode m))
  .ite (contextualTraceGuard m i K)
    (pairedTraceP .contextual m (act m i) s (.var 1) (.var 2))
    (ifEq (.var 2) 0 .one .zero)

/-- The paired-count matrix for one fixed closed template. -/
noncomputable def closedTraceMatrix (m : List Bytes) (p : Bytes) (i : ℕ) (T : Tree Bytes Bytes)
    (K : ℕ) : Fn 3 :=
  let s := Fn.call₂ LadderProg.ladderP (.var 0) (.num (MenuProg.wordsCode m))
  let t := Fn.call₁ (templatePrintP (opponentBlocks p (act m i) T)) (.var 0)
  .ite (ltP (.num K) (.var 0)) (pairedTraceP .closed m (act m i) s t (.var 2))
    (ifEq (.var 2) 0 .one .zero)

/-- The closed arithmetic sentence asserting totality of a paired trace matrix. -/
noncomputable def traceSectionSentence (P : Fn 3) : ArithmeticSentence :=
  “∀ k t, ∃ w, !P.graph 1 k t w”

/-- The contextual half of the PA input to Corollary 28. One cutoff serves every priority. -/
def ContextualTraceSectionsPA : Prop :=
  ∀ m : List Bytes, Installed.menugood m = true →
    ∃ K, ∀ i, 1 ≤ i → i < m.length →
      paProv (traceSectionSentence (contextualTraceMatrix m i K))

/-- The closed half of the PA input to Corollary 28. The cutoff may depend on the template. -/
def ClosedTraceSectionsPA : Prop :=
  ∀ (m : List Bytes) (p : Bytes) (i : ℕ) (T : Tree Bytes Bytes),
    Installed.menugood m = true → Recognized m p i T →
      ∃ K, paProv (traceSectionSentence (closedTraceMatrix m p i T K))

end PriorityGames.Install

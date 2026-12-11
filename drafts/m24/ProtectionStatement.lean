import PriorityGames.Install.Concrete
import PriorityGames.Arith.TemplateStatement

/-!
# The statements for limits of internalization (M24, Appendix C)

The protection sentence uses the installed return predicate with the budget and opponent
code free in its matrix. The payload consistency predicate tests the translated end
of the closed contradiction `0 = 1`.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open StepProg (Mode)

/-- The installed verifier is shared by the two principal modes. -/
noncomputable def protectionReturn (mode : Mode) (m : List Bytes) : Formula :=
  retFormula mode (dC m).vf gsC m

/-- The code of the opponent source occupies slot one. -/
noncomputable def sourceCodeTest : Formula :=
  .and (.lt .zero (.var 1))
    ((graphOf InstProg.wordTestP.graph).many [.var 1, .var 1])

/-- The protection implication for one action, with the budget and opponent in slots zero
and one. -/
noncomputable def actionProtection (mode : Mode) (m : List Bytes) (a : Bytes) : Formula :=
  let R := protectionReturn mode m
  let A := Term.num (Installed.aid a)
  .imp (R.many [ladderName m, .var 1, A]) (R.many [.var 1, ladderName m, A])

/-- The matrix of the Appendix C protection sentence. -/
noncomputable def protectionMatrix (mode : Mode) (m : List Bytes) : Formula :=
  .imp sourceCodeTest
    (m.dropLast.foldr (fun a F => .and (actionProtection mode m a) F) (.eq .zero .zero))

/-- Protection at the fixed standard budget `j`, with only the opponent code quantified. -/
noncomputable def fixedProtection (mode : Mode) (m : List Bytes) (j : ℕ) : Formula :=
  .all ((protectionMatrix mode m).many [Term.num j, .var 0])

/-- Protection with both the budget and opponent code quantified. -/
noncomputable def uniformProtection (mode : Mode) (m : List Bytes) : Formula :=
  foralln 2 (protectionMatrix mode m)

/-- The contradictory end of the closed base word in Appendix C. -/
def protectionContradiction : Formula := .eq .zero (.succ .zero)

/-- A payload for the translated and lowered end of the contradictory base word. -/
noncomputable def PayloadContradiction (M : Type) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  ∃ p : M, PayloadProg.payloadP.eval
    ![p, (wordnum (tr gsC protectionContradiction).lower.encode : M)] = 1

/-- Appendix C, protection at each fixed budget for both principal checkers. -/
def FixedProtectionProvable : Prop :=
  ∀ (mode : Mode) (m : List Bytes), mode = .closed ∨ mode = .contextual →
    Installed.menugood m = true → ∀ j, paThm (tr gsC (fixedProtection mode m j))

/-- The operational implication from uniform protection to payload consistency. -/
def UniformProtectionImpliesPayloadConsistency : Prop :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
    ∀ (mode : Mode) (m : List Bytes), mode = .closed ∨ mode = .contextual →
      Installed.menugood m = true → 2 ≤ m.length →
      sat (provOps M gsC) (fun _ => 0) (uniformProtection mode m) → ¬ PayloadContradiction M

end PriorityGames.Install

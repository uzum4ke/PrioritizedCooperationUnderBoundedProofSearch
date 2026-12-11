import PriorityGames.Install.ProtectionStatement
import Foundation.FirstOrder.Incompleteness.Consistency
import Foundation.FirstOrder.Incompleteness.Definability

/-!
# Consistency statements for M24

The internal bridge compares the consistency of the installed payload calculus with
Foundation's consistency sentence for PA.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open StepProg (Mode)

/-- The internal direction of the provability bridge required for consistency. -/
def PayloadInconsistencyBridge : Prop :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ¬ 𝗣𝗔.Consistent M →
    PayloadContradiction M

/-- Appendix C, PA proves that the protection sentence implies its consistency sentence. -/
def UniformProtectionImpliesConsistency : Prop :=
  ∀ (mode : Mode) (m : List Bytes), mode = .closed ∨ mode = .contextual →
    Installed.menugood m = true → 2 ≤ m.length → ∀ σ,
      toSemiformula 0 (tr gsC (uniformProtection mode m)).lower = some σ →
      𝗣𝗔 ⊢ σ 🡒 𝗣𝗔.consistent.val

/-- Appendix C, uniform protection is unprovable for either principal checker. -/
def UniformProtectionUnprovable : Prop :=
  ∀ (mode : Mode) (m : List Bytes), mode = .closed ∨ mode = .contextual →
    Installed.menugood m = true → 2 ≤ m.length → ¬ paThm (tr gsC (uniformProtection mode m))

end PriorityGames.Install

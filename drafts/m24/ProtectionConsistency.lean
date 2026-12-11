import PriorityGames.Install.ProtectionConsistencyStatement
import PriorityGames.Install.ProtectionLogic
import Foundation.FirstOrder.Incompleteness.Second

/-!
# The second incompleteness step (M24)

The implication to consistency composes the operational reduction with the internal
provability bridge. Foundation then supplies the unprovability consequence.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Compose the operational payload reduction and the internal bridge in every model. -/
theorem uniformProtection_implies_consistency
    (hprog : UniformProtectionImpliesPayloadConsistency) (hbridge : PayloadInconsistencyBridge) :
    UniformProtectionImpliesConsistency := by
  intro mode m hmode hm hm2 σ hσ
  have hp := (uniformProtection_shape mode m).1
  refine Arithmetic.complete.{0} 𝗣𝗔 _ (fun M _ _ => ?_)
  simp only [models_iff, Semiformula.eval_imp]
  intro h
  have hs : sat (provOps M gsC) (fun _ => 0) (uniformProtection mode m) := by
    rw [sat_toSemiformula (provOps M gsC) hσ ![] (fun _ => 0) (fun i => i.elim0), sat_lower,
      sat_tr (realizes graphProvider_gsC) _ hp] at h
    exact h
  apply (Bootstrapping.consistent.defined 𝗣𝗔).mpr
  exact fun hc => hprog M mode m hmode hm hm2 hs (hbridge M hc)

/-- Foundation's second incompleteness theorem applies to the translated protection sentence. -/
theorem uniformProtection_unprovable (hcon : UniformProtectionImpliesConsistency) :
    UniformProtectionUnprovable := by
  intro mode m hmode hm hm2 h
  obtain ⟨σ, hσ, hprov⟩ := h
  exact consistent_unprovable 𝗣𝗔
    (FFL.Entailment.modusPonens (hcon mode m hmode hm hm2 σ hσ) hprov)

end PriorityGames.Install

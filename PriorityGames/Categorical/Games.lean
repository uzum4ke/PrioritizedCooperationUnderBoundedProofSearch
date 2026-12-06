import PriorityGames.Statements
import PriorityGames.Meta.Headline

/-!
# Forward wires, exposure, the encounter and the designer game's best response (M12)

* `forwardWires` (Definition 3, Section 3): forward wires compose by composing their plays and
  tensor by pairing them, with total best response, and the representatives between discrete
  objects are the functions;
* `exposure` (Proposition 5): `Lit` is a functor that reflects observational identification,
  preserves products and the unit, and is a comonad with identity counit and comultiplication;
  it satisfies the quoting equation and exposes a point of `P_D` as its byte string;
* `encounter` (Proposition 6): on an installed menu the encounter takes values in `Part(A)²`; it is
  the play of `(e × e)(id × τ)Δ`, and the unique swap-equivariant map with first projection `e`;
* `designerBestResponse` (Definition 30): the best-response relation (12) of the designer game.

Proposition 31 (`DesignerIncentives`) needs checker soundness and ladder adequacy, which are in
`PriorityGames.Abstract`; it is proved there (`PriorityGames.Abstract.designerIncentives`).
-/

namespace PriorityGames.Categorical

open PriorityGames.Bytes PriorityGames.Interpreter PriorityGames.Claims

/-- **Forward wires** (Definition 3 and Section 3). -/
@[headline] theorem forwardWires : ForwardWires := fun _ _ _ _ _ f _ _ =>
  ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨trivial, trivial⟩, fun _ _ => rfl,
    fun _ _ _ _ => ⟨trivial, trivial⟩, ⟨⟨f, fun _ _ h => congrArg f h⟩, rfl⟩⟩

theorem lit_prod (A B : Annot) : Annot.Lit (A.prod B) = (Annot.Lit A).prod (Annot.Lit B) := by
  simp only [Annot.Lit, Annot.discrete, Annot.prod]
  congr
  funext p q
  exact propext Prod.ext_iff

/-- **Proposition 5** (exposing an implementation). -/
@[headline] theorem exposure : Exposure := by
  refine ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun A B f g h a => ?_, lit_prod, rfl,
    fun _ _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have e : f.toFun a = g.toFun a := h a
  rw [e]

/-- **Proposition 6** (the encounter). -/
@[headline] theorem encounter : Encounter := by
  intro I m
  refine ⟨fun hm x => ⟨?_, ?_⟩, fun _ _ => rfl, fun F hF h1 => funext fun x => ?_⟩
  · rintro a ⟨ha, hra⟩ a' ⟨ha', hra'⟩
    exact Installed.aid_injOn hm ha ha' (retCodes_subsingleton I m x hra hra')
  · rintro a ⟨ha, hra⟩ a' ⟨ha', hra'⟩
    exact Installed.aid_injOn hm ha ha' (retCodes_subsingleton I m x.swap hra hra')
  · refine Prod.ext (h1 x) ?_
    have e := congrArg Prod.fst (hF x)
    simp only [Prod.fst_swap] at e
    rw [← e, h1 x.swap]
    rfl

/-- **Definition 30**, the best-response relation (12) of the designer game. -/
@[headline] theorem designerBestResponse : DesignerBestResponse := by
  intro I m u s t s' t'
  simp only [designerGame, profile, OpenGame.seq, OpenGame.tensor, OpenGame.decision,
    OpenGame.lift, OpenGame.payoff, OpenGame.unitor, and_true, true_and]

end PriorityGames.Categorical

import PriorityGames.Install.Concrete
import PriorityGames.Arith.TemplateStatement

/-!
# The statements for the limits of internalization (M24, Appendix C)

Appendix C makes three claims about the arithmetic form of Theorem 2(1), for either principal
checker `D` of the concrete installation:

* for each fixed budget `j`, PA proves protection against every partner (`FixedProtection`);
* for a menu with at least two actions, PA proves that protection at every budget implies
  consistency (`ProtectionConsistency`);
* hence PA does not prove protection at every budget (`ProtectionUnprovable`).

The protection sentence is the display of Appendix C,
`Prot_D := ∀k ∀t (Src(t) → ⋀_{h < r} (R_D(S_A(k), t, a_h) → R_D(t, S_A(k), a_h)))`,
where `S_A(k)` is the ladder name with the budget free (`ladderName`, M22a) and `R_D` is the
installed return formula. `ProtectionTrue` records that the sentence is true in the standard
model, so that its unprovability says something.

Consistency is stated for the installed calculus itself, in two forms. `certConsistency` says
that no closed certificate of `S_*` has the end `⊥`. `payloadConsistency` says that the Hilbert
calculus of Appendix B, whose derivations are the ordinary payloads, does not derive `⊥`; this is
the manuscript's "number checking as an ordinary proof" (the manuscript writes the contradiction
as `0 = 1`). Second incompleteness for the first form (`CertConsistencyUnprovable`) comes from
Lemma 17, and needs no second provability predicate.
-/

namespace PriorityGames.Install

open PriorityGames.Arith PriorityGames.Bytes PriorityGames.Claims PriorityGames.Surface
open Verifier (verifier)

/-! ## The protection sentence -/

/-- The return formulas `R_D` of the two principal checkers: closed and contextual. -/
noncomputable def principalReturns (m : List Bytes) : List Formula := [(dC m).ret, (dC m).retLoc]

/-- `Src(t)`: the term `t` denotes the code of a byte string. Concatenation is zero at an invalid
code, the empty string has the code `1`, and `0` is not a code. -/
def srcTest (t : Term) : Formula := .and (.lt .zero t) (.eq (.cat t (Term.num 1)) t)

/-- `R(S_A(k), t, a) → R(t, S_A(k), a)` for one action `a`, with the budget `k` in slot `0` and
the partner's code `t` in slot `1`. -/
def protectionAt (R : Formula) (m : List Bytes) (a : Bytes) : Formula :=
  .imp (R.many [ladderName m, .var 1, Term.num (Installed.aid a)])
    (R.many [.var 1, ladderName m, Term.num (Installed.aid a)])

/-- The matrix of the protection sentence: `Src(t) → ⋀_{h < r} (…)`, over the nondefault actions
in menu order (the empty conjunction is `0 = 0`). Slot `0` is the budget and slot `1` the
partner's code. -/
def protectionMatrix (R : Formula) (m : List Bytes) : Formula :=
  .imp (srcTest (.var 1))
    (m.dropLast.foldr (fun a F => .and (protectionAt R m a) F) (.eq .zero .zero))

/-- `Prot_D(j)`: protection at the budget numeral `j̄`, with only the partner quantified. -/
def fixedProtection (R : Formula) (m : List Bytes) (j : ℕ) : Formula :=
  .all ((protectionMatrix R m).many [Term.num j, .var 0])

/-- `Prot_D`: protection with the budget and the partner both quantified. -/
def uniformProtection (R : Formula) (m : List Bytes) : Formula :=
  foralln 2 (protectionMatrix R m)

/-! ## The consistency sentences -/

/-- `Con(S_*)`: no closed certificate has the end `⊥`. -/
noncomputable def certConsistency : Formula :=
  .imp (.ex ((verifier false gsC).many
    [.var 0, Term.num (wordnum Formula.falsum.encode)])) .falsum

/-- Consistency of the Hilbert calculus of Appendix B: no ordinary payload derives `⊥`. The
payload checker is the program `payloadP` of M20c, which returns `1` on an accepted payload. -/
noncomputable def payloadConsistency : Formula :=
  .imp (.ex ((graphOf PayloadProg.payloadP.graph).many
    [.var 0, Term.num (wordnum Formula.falsum.encode), Term.num 1])) .falsum

/-! ## The claims -/

/-- **Protection is true**: the sentence `Prot_D` holds in the standard model, for both principal
checkers (Theorem 2(1) read through the return equation (14)). -/
def ProtectionTrue : Prop :=
  ∀ m : List Bytes, Installed.menugood m = true → ∀ R ∈ principalReturns m,
    (uniformProtection R m).True'

/-- **Appendix C, protection at each fixed budget**: PA proves `Prot_D(j)` for every `j` and
either principal checker. -/
def FixedProtection : Prop :=
  ∀ m : List Bytes, Installed.menugood m = true → ∀ R ∈ principalReturns m, ∀ j : ℕ,
    paThm (tr gsC (fixedProtection R m j))

/-- **Appendix C, the limit on quantifying over budgets**: for a menu with at least two actions
and either principal checker, PA proves `Prot_D → Con(S_*)`. -/
def ProtectionConsistency : Prop :=
  ∀ m : List Bytes, Installed.menugood m = true → 2 ≤ m.length → ∀ R ∈ principalReturns m,
    paThm (tr gsC (.imp (uniformProtection R m) certConsistency))

/-- PA proves that consistency of `S_*` implies consistency of the Hilbert calculus of
Appendix B: an ordinary payload for `⊥` is the payload of a base certificate. -/
def CertPayloadConsistency : Prop :=
  paThm (tr gsC (.imp certConsistency payloadConsistency))

/-- **Second incompleteness for `S_*`**: PA does not prove `Con(S_*)`. -/
def CertConsistencyUnprovable : Prop := ¬ paThm (tr gsC certConsistency)

/-- **Appendix C, unprovability**: for a menu with at least two actions and either principal
checker, PA does not prove `Prot_D`. -/
def ProtectionUnprovable : Prop :=
  ∀ m : List Bytes, Installed.menugood m = true → 2 ≤ m.length → ∀ R ∈ principalReturns m,
    ¬ paThm (tr gsC (uniformProtection R m))

end PriorityGames.Install

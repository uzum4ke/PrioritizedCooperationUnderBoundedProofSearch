import PriorityGames.Statements.Claims.Games
import PriorityGames.Statements.Claims.Lob
import Mathlib.Computability.Partrec

/-!
# Statements of Phases 2 and 3 (M6)

Each item of Phases 2 and 3 of `MILESTONES.md` is stated here as a proposition (`def … : Prop`);
the milestone that proves it states `theorem … : Claims.X`. Nothing here is proved.

**Phase 2** (M7–M12) is stated against the executable interpreter of M5 for an arbitrary
installation built from a verifier formula, a ground registry and a return formula. Where a result
needs soundness, its hypotheses are the standard-model readings of (14) and (16) and correct ground
graphs (`StandardModel`); the PA-provable forms are Phase 5.

**Phase 3** (M13–M16) is stated over `LobData`: a provability predicate on Foundation sentences and
the formulas of an installation (decision D5). The statements are parametric in the interface laws
`Laws : LobData → Prop` that M13 writes and checks against M18 and M20; they assume Lemmas 16 and 25
through their premise displays (`Premise8`, `ContextualPremise`), as gate G2 requires. M13 fixes
`Laws`; the conclusions below do not change with it.

**Effectivity.** Following decision D4, finite listings and searches are executable definitions
(`listing`, `kmin`, the counterexample bound of Theorem 22). Following D3, cutoffs and certificate
generators in Phase 3 are stated to exist; their computability by the dovetailing printer of
Appendix F.4 is a separate claim of M14 and M16. Proposition 15's tracking claim is a `Nat.Partrec`
statement on codes.

The Phase 5 statements (PA-internal forms, Lemmas 16 and 25 themselves, Corollary 28) are frozen at
M17a, not here.
-/

namespace PriorityGames.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## M7. Return-label analysis -/

/-- **Proposition 7** (source inspection distinguishes equal plays). For `|A| > 1`, `Ret` is a
function of the literal source but does not descend to observational classes: some two
observationally equal sources have different computed return sets. -/
def SourceInspection : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true → 2 ≤ m.length →
    ∃ s s', ObsEq I m s s' ∧ ret m s ≠ ret m s'

/-- **Proposition 11** (leaf support). `supp : T_G ⇒ P_f` is the unique fold taking leaves to
singletons and guard nodes to binary union; its values are finite and inhabited; it preserves the
unit and the Kleisli extension (6) (hence naturality and multiplication). -/
def LeafSupport : Prop :=
  ∀ (G X Y : Type),
    (∀ T : Tree G X, (Tree.supp T).Finite ∧ (Tree.supp T).Nonempty) ∧
    (∀ φ : Tree G X → Set X, (∀ a, φ (.leaf a) = {a}) →
      (∀ d b U V, φ (.node d b U V) = φ U ∪ φ V) → φ = Tree.supp) ∧
    (∀ a : X, Tree.supp (.leaf a : Tree G X) = {a}) ∧
    (∀ (T : Tree G X) (f : X → Tree G Y),
      Tree.supp (Tree.graft T f) = ⋃ x ∈ Tree.supp T, Tree.supp (f x))

/-- **Proposition 12** (soundness of the return-label wire), equation (3): every witnessed return
of `t`, against any argument, lies in `Ret(t)`. -/
def RetSoundness : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true →
    ∀ t z, returnSet I m (t, z) ⊆ {a | a ∈ ret m t}

/-- **Proposition 13** (conservative support as a monad morphism). `H` is a monad; `α : T^?_G ⇒ H`
preserves the unit and grafting and lands in `P_f X + {⊤}`; `c_A ∘ α_A` after the source parser
computes exactly `Ret`; and concretization is laxly natural, `P(h) c_X(u) ⊆ c_Y(H(h)(u))`
(Section 4.2). -/
def ConservativeSupport : Prop :=
  (∀ (X Y : Type) (a : X) (f : X → HSet Y), (HSet.pure a).bind f = f a) ∧
  (∀ (X : Type) (u : HSet X), u.bind HSet.pure = u) ∧
  (∀ (X Y Z : Type) (u : HSet X) (f : X → HSet Y) (g : Y → HSet Z),
    (u.bind f).bind g = u.bind fun x => (f x).bind g) ∧
  (∀ (G X Y : Type) (T : OTree G X) (f : X → OTree G Y),
    alpha (T.graft f) = (alpha T).bind (alpha ∘ f)) ∧
  (∀ (G X : Type) (T : OTree G X), (alpha T).Finite) ∧
  (∀ (m : List Bytes) (t : Bytes), Installed.menugood m = true →
    concMenu m (alpha (parseOpaque m t)) = {a | a ∈ ret m t}) ∧
  (∀ (X Y : Type) (h : X → Y) (u : HSet X), h '' u.conc ⊆ (u.map h).conc)

/-! ## M8. Stage composition and adequacy -/

/-- **Proposition 14** (action adequacy at the installed name). At the ladder's own print the
computed return set is the singleton of the stage composite (5): `e(s_k, t) = {D_k(s_k, t)}`,
also against partial opponents. The hypothesis on short words matches the interpreter, which skips
them without decoding; both principal checkers satisfy it. -/
def ActionAdequacy : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true → RejectsShort I →
    ∀ k t, returnSet I m (ladder k m, t) = {ladderMap I m k (ladder k m, t)}

/-- **Proposition 35** (trace adequacy). The writer-exception lift of (5) logs, at the installed
caller name, exactly the ordered transcript of the source's first-return trace at search
boundaries; erasing the log recovers (5) at every frame. -/
def TraceAdequacy : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true → RejectsShort I →
    (∀ k t z a, Trace I m (ladder k m, t) z a →
      (liftedLadder I m k (ladder k m, t)).1 = transcript I m (ladder k m, t) z) ∧
    (∀ k x, (liftedLadder I m k x).2 = ladderMap I m k x)

/-! ## M9. Names and evidence wires -/

/-- **Proposition 8**, external parts. On literal byte strings `Q` evaluates back to the source
code, is injective, and has a computable inverse on its image; on a fixed ladder or printed
template its dependence on the budget is a fixed term context filled with `k̄` (the contexts `U`,
`V` of Section 2). The PA form `val ∘ name = id` is M21. -/
def LiteralRetraction : Prop :=
  (∀ s, (name s).evalWord = some (wordnum s)) ∧ Function.Injective name ∧
  (∀ s, unname (name s) = some s) ∧ (∀ u s, unname u = some s → name s = u) ∧
  (∀ m, Installed.menugood m = true →
    ∃ U : Term, ∀ k, name (ladder k m) = U.plug [.inl (Term.num k)]) ∧
  (∀ (p ai : Bytes) (T : Tree Bytes Bytes),
    ∃ V : Term, ∀ k, name (opponent p ai T k) = V.plug [.inl (Term.num k)])

/-- **Definition 9**, its two side conditions: in either installation the empty word is rejected,
and a word fixes its end at all larger grades (evidence wires are nested). -/
def EvidenceConventions : Prop :=
  (∀ vf gs R, ∀ I ∈ principal vf gs R, ∀ x, I.decode x [] = none) ∧
  (∀ (Γ : Type) (D : Decoder Γ) (H : Γ → Formula) (n n' : ℕ), n ≤ n' → Ev D n H ⊆ Ev D n' H)

/-- **Lemma 10** (change of source and budget). Reindexing the checker and the goal along
`v : Δ → Γ` gives the canonical isomorphism `θ_v(d, (v d, w)) = (d, w)`; being given by this
formula, it commutes with grade inclusions and further changes of source. -/
def ChangeOfSource : Prop :=
  ∀ (Γ Δ : Type) (D : Decoder Γ) (H : Γ → Formula) (v : Δ → Γ) (n : ℕ),
    ∃ θ : pullback v (Ev D n H) ≃ Ev (reindex D v) n (H ∘ v),
      ∀ q, (θ q : Δ × Bytes) = ((q : Δ × (Γ × Bytes)).1, (q : Δ × (Γ × Bytes)).2.2)

/-! ## M10. Soundness and protection -/

/-- **Soundness of both checkers in ℕ** (the semantic halves of Proposition 32 and Lemma 26): with
correct ground graphs and the verifier specification (16) in ℕ, every closed, padded or contextual
end is true. -/
def CheckerSoundness : Prop :=
  ∀ (pad : Bool) (vf R : Formula) (gs : List Formula), GroundSpec gs → VerifierSpec pad gs vf →
    Sound (.closed vf gs R pad) ∧ (pad = false → Sound (.contextual vf gs R))

/-- The trace code `⟨κ(c₀), …, κ(c_m)⟩` of a configuration sequence at the frame `x`. -/
def traceCode (x : Frame) (z : List Config) : ℕ :=
  Guest.listint (z.map (Config.code (wordnum x.1) (wordnum x.2)))

/-- **Proposition 15** (protection as a map to the trace wire), standard-model form. For both
checkers and every grade, joint evidence `∂^D(x, w) = J_a(x)` determines the first-return traces at
`(x, a)` and `(τx, a)`; one partial recursive operator on codes computes them on accepted inputs.
The traces are unique (`trace_unique`), so the map commutes with base change and grade
inclusions. -/
def Protection : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    ∀ I ∈ principal vf gs R, StandardModel m false vf gs I →
      ∃ f : ℕ →. ℕ, Nat.Partrec f ∧
        ∀ (x : Frame) (a : ℕ) (w : Bytes), I.decode x w = some (queryJ R x a) →
          ∃ z z', Trace I m x z a ∧ Trace I m x.swap z' a ∧
            f (Nat.pair (wordnum x.1) (Nat.pair (wordnum x.2) (Nat.pair a (wordnum w)))) =
              Part.some (Nat.pair (traceCode x z) (traceCode x.swap z'))

/-- **Theorem 2(1)** (protection). For every budget and opponent `q`, a return `a_h`, `h < r`, by
`L_k` entails a return `a_h` by `q` on the actual source of `L_k`, even when `q` may diverge. -/
def Theorem2_1 : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    ∀ I ∈ principal vf gs R, StandardModel m false vf gs I →
      ∀ k q a, a ∈ m.dropLast → a ∈ returnSet I m (ladder k m, q) →
        a ∈ returnSet I m (q, ladder k m)

/-! ## M11. Finite support and order of quantifiers -/

/-- **Theorem 21** (effective finite support). For a single-end (closed or padded) installation and
positive `k`, `|E_k| ≤ N_b(k)`; the total end decoder computes the table (9) of the exceptions with
their actions, uniformly in `k`; at `k = 0` the empty proof is rejected and `E_0 = ∅`. -/
def FiniteSupport : Prop :=
  ∀ (m : List Bytes) (pad : Bool) (vf R : Formula) (gs : List Formula),
    StandardModel m pad vf gs (.closed vf gs R pad) →
      (∀ k, 0 < k → (exceptions (.closed vf gs R pad) m k).Finite ∧
        (exceptions (.closed vf gs R pad) m k).ncard ≤ wordCount k) ∧
      (∀ k t a, (t, a) ∈ listing (.closed vf gs R pad) m k ↔
        t ∈ exceptions (.closed vf gs R pad) m k ∧
          a = ladderMap (.closed vf gs R pad) m k (ladder k m, t)) ∧
      (∀ x, (Installation.closed vf gs R pad).decode x [] = none) ∧
      exceptions (.closed vf gs R pad) m 0 = ∅

/-- **Theorem 22** (sharp order of quantifiers), its first two sentences, in `S_*`, for `r ≥ 2`
and `i < r`: at every `k > 0` some comb of depth `7(k + 1)` yields `(a_r, a_r)` (the explicit
counterexample search, `2^{7(k+1)} > N_b(k)`), so no finite cutoff is valid for all recognized
printed fallback trees; and at least `2^n - N_b(k)` of the depth-`n` combs yield `(a_r, a_r)`. The
third sentence, eventual `(a_i, a_i)` for each fixed comb, is Theorem 2(2) applied to the comb. -/
def SharpOrder : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) → 2 ≤ m.length →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        (∀ k, 0 < k → ∃ u ∈ bitStrings (7 * (k + 1)),
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (dflt m)) ∧
        (¬ ∃ K, ∀ k, K < k → ∀ u,
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (act m i)) ∧
        (∀ k n, 0 < k → 2 ^ n - wordCount k ≤
          {u : List Bool | u.length = n ∧
            Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
              (dflt m)}.ncard)

/-- **Corollary 23** (computing the least cutoff for a given tree), in `S_*`. If `U` is an upper
cutoff for a recognized template, the finite search `kmin` below `U` computes the least
nonnegative cutoff for all positive common budgets; and across the combs these least cutoffs are
unbounded. -/
def LeastCutoff : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      (∀ i p T U, Recognized m p i T →
        (∀ j, U < j → Coordinates (.closed vf gs R) m (ladder j m) (opponent p (act m i) T j)
          (act m i)) →
        IsLeast {K | ∀ j, K < j →
            Coordinates (.closed vf gs R) m (ladder j m) (opponent p (act m i) T j) (act m i)}
          (kmin (.closed vf gs R) m (opponent p (act m i) T) (act m i) U)) ∧
      (2 ≤ m.length → ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        ∀ K, ∃ u, ∃ j, K < j ∧
          ¬ Coordinates (.closed vf gs R) m (ladder j m) (combText p j (act m i) (dflt m) u)
            (act m i))

/-- **Proposition 24** (a direct lower bound for the printed combs), in `S_*`, with `n = |u| + 1`
guards: `64 n (n + 1) + 4 n ℓ(k) > k` forces `(a_r, a_r)` at every `k > 0`; hence every cutoff
`K` of the comb has `K ≥ 64 (m + 1)(m + 2)` and `K ≥ (m + 1) ℓ(m + 1)`. -/
def CombLowerBound : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        (∀ k u, 0 < k → k < 64 * (u.length + 1) * (u.length + 2) + 4 * (u.length + 1) * ell k →
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (dflt m)) ∧
        (∀ u K, (∀ j, K < j →
            Coordinates (.closed vf gs R) m (ladder j m) (combText p j (act m i) (dflt m) u)
              (act m i)) →
          64 * (u.length + 1) * (u.length + 2) ≤ K ∧ (u.length + 1) * ell (u.length + 1) ≤ K)

/-- **Section 8, unnumbered**: the proportion bound (at most `N_b(k)` of the `2^n` combs elicit a
nondefault commitment) and a failing template at any positive budget (`n = ⌊k / (2ℓ(k))⌋`). -/
def CombCounting : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        (∀ k n, 0 < k → {u : List Bool | u.length = n ∧
            ladderMap (.closed vf gs R) m k (ladder k m, combText p k (act m i) (dflt m) u) ≠
              dflt m}.ncard ≤ wordCount k) ∧
        (∀ k u, 0 < k → u.length = k / (2 * ell k) →
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (dflt m))

/-- **Theorem 2(3)**. In `S_*` only finitely many literal inputs yield a nondefault return at each
budget, and for `r ≥ 2` the least cutoffs are unbounded even with a fixed nondefault root and only
`a_r` at the fallback leaves (the combs). -/
def Theorem2_3 : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      (∀ k, (exceptions (.closed vf gs R) m k).Finite) ∧
      (2 ≤ m.length → ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        ∀ K, ∃ u, ∃ j, K < j ∧
          ¬ Coordinates (.closed vf gs R) m (ladder j m) (combText p j (act m i) (dflt m) u)
            (act m i))

/-! ## M12. Designer game and categorical packaging -/

/-- **Forward wires** (Definition 3 and Section 3): forward wires compose by composing their plays
and tensor by pairing them, and the best-response relation of the composite or tensor stays total;
representatives between discrete objects are exactly the functions, so the discrete objects
recover the forward maps. -/
def ForwardWires : Prop :=
  ∀ (X Y Z X' Y' : Type) (f : X → Y) (g : Y → Z) (f' : X' → Y'),
    (∀ σ x, ((OpenGame.fwd g).seq (OpenGame.fwd f)).play σ x = g (f x)) ∧
    (∀ x k σ σ', ((OpenGame.fwd g).seq (OpenGame.fwd f)).best x k σ σ') ∧
    (∀ σ x, ((OpenGame.fwd f).tensor (OpenGame.fwd f')).play σ x = (f x.1, f' x.2)) ∧
    (∀ x k σ σ', ((OpenGame.fwd f).tensor (OpenGame.fwd f')).best x k σ σ') ∧
    ∃ r : Annot.Rep (Annot.discrete X) (Annot.discrete Y), r.toFun = f

/-- **Proposition 5** (exposing an implementation). `Lit` is a functor on the nose and reflects
observational identification (the exposure laws), preserves products and the unit, carries a
comonad structure with identity counit and comultiplication (naturality, counit laws,
coassociativity), satisfies the quoting equation at points, and exposes a point `s : 1 → P_D` as
the byte string `s`. -/
def Exposure : Prop :=
  (∀ A : Annot, Annot.Lit.map (Annot.Rep.id A) = Annot.Rep.id (Annot.Lit A)) ∧
  (∀ (A B C : Annot) (f : Annot.Rep A B) (g : Annot.Rep B C),
    Annot.Lit.map (g.comp f) = (Annot.Lit.map g).comp (Annot.Lit.map f)) ∧
  (∀ (A B : Annot) (f g : Annot.Rep A B),
    (Annot.Lit.map f).ObsEq (Annot.Lit.map g) → f.ObsEq g) ∧
  (∀ A B : Annot, Annot.Lit (A.prod B) = (Annot.Lit A).prod (Annot.Lit B)) ∧
  Annot.Lit Annot.unit = Annot.unit ∧
  (∀ (A B : Annot) (f : Annot.Rep A B),
    f.comp (Annot.counit A) = (Annot.counit B).comp (Annot.Lit.map f) ∧
    (Annot.Lit.map (Annot.Lit.map f)).comp (Annot.comult A) =
      (Annot.comult B).comp (Annot.Lit.map f)) ∧
  (∀ A : Annot, (Annot.counit (Annot.Lit A)).comp (Annot.comult A) = Annot.Rep.id _ ∧
    (Annot.Lit.map (Annot.counit A)).comp (Annot.comult A) = Annot.Rep.id _ ∧
    (Annot.comult (Annot.Lit A)).comp (Annot.comult A) =
      (Annot.Lit.map (Annot.comult A)).comp (Annot.comult A)) ∧
  (∀ (A : Annot) (a : A.carrier),
    ((Annot.comult A).comp (Annot.Lit.map (Annot.point a))).toFun () =
      (Annot.Lit.map (Annot.Lit.map (Annot.point a))).toFun ()) ∧
  (∀ (I : Installation) (m : List Bytes) (s : Bytes),
    (Annot.Lit.map (Annot.point (A := sourceP I m) s)).toFun () = s)

/-- **Proposition 6** (the encounter). Its values lie in `Z = Part(A)`; it is the play of the
forward open game `(e × e)(id × τ)Δ`; and it is the unique swap-equivariant map with first
projection `e`. -/
def Encounter : Prop :=
  ∀ (I : Installation) (m : List Bytes),
    (∀ x, (encounter I m x).1.Subsingleton ∧ (encounter I m x).2.Subsingleton) ∧
    (∀ σ x, ((OpenGame.fwd (Prod.map (returnSet I m) (returnSet I m))).seq
        ((OpenGame.fwd (Prod.map id Frame.swap)).seq (OpenGame.fwd fun x : Frame => (x, x)))).play
          σ x = encounter I m x) ∧
    (∀ F : Frame → Set Bytes × Set Bytes, (∀ x, F x.swap = (F x).swap) →
      (∀ x, (F x).1 = returnSet I m x) → F = encounter I m)

/-- **Definition 30**, the best-response relation (12) of the designer game:
`((s, t), (s', t'))` are related iff `s'` maximizes `v ↦ q₁(v, t)` and `t'` maximizes
`v ↦ q₂(s, v)`, with `q = u ∘ E`. -/
def DesignerBestResponse : Prop :=
  ∀ (I : Installation) (m : List Bytes) (u : Bytes × Bytes → ℝ × ℝ) (s t s' t' : total I m),
    (designerGame I m u).best () (fun _ => ()) (profile I m u s t) (profile I m u s' t') ↔
      (∀ v : total I m, (u (playE I m (v, t))).1 ≤ (u (playE I m (s', t))).1) ∧
      (∀ v : total I m, (u (playE I m (s, v))).2 ≤ (u (playE I m (s, t'))).2)

/-- **Proposition 31** (two different designer incentives), conditional on the two benchmark
outcomes. On the menu `C, D, E`, beyond a common cutoff for `Out(L_k, DU_k) = (C, C)` and
`Out(L_k, EU_k) = (D, D)`: the three programs are total, `(L_k, DU_k)` is a pure Nash profile for
CDR's payoffs, and the second designer has a strictly profitable deviation from `(L_k, EU_k)`.
Section 10 adds that the equilibrium is weak (the constant-`E` row program also earns `2`) and that
the row already plays a best response at `(L_k, EU_k)`. -/
def DesignerIncentives : Prop :=
  ∀ (vf R : Formula) (gs : List Formula) (pd pe pc : Bytes),
    let m := [b!"C", b!"D", b!"E"]
    ∀ I ∈ principal vf gs R, StandardModel m false vf gs I →
      validid pd m = true → validid pe m = true → validid pc m = true →
      let du := fun k => print pd (.node k b!"C" (.leaf b!"C") (.leaf b!"D"))
      let eu := fun k => print pe (.node k b!"D" (.leaf b!"D") (.leaf b!"E"))
      ∀ K, (∀ k, K < k → Coordinates I m (ladder k m) (du k) b!"C" ∧
          Coordinates I m (ladder k m) (eu k) b!"D") →
        ∀ k, K < k →
          ∃ (hl : ladder k m ∈ total I m) (hd : du k ∈ total I m) (he : eu k ∈ total I m)
            (hc : print pc (.leaf b!"E") ∈ total I m),
            PureNash I m cdrPayoff ⟨_, hl⟩ ⟨_, hd⟩ ∧
            (∃ v : total I m, (cdrPayoff (playE I m (⟨_, hl⟩, ⟨_, he⟩))).2 <
              (cdrPayoff (playE I m (⟨_, hl⟩, v))).2) ∧
            (cdrPayoff (playE I m (⟨_, hc⟩, ⟨_, hd⟩))).1 =
              (cdrPayoff (playE I m (⟨_, hl⟩, ⟨_, hd⟩))).1 ∧
            (∀ v : total I m, (cdrPayoff (playE I m (v, ⟨_, he⟩))).1 ≤
              (cdrPayoff (playE I m (⟨_, hl⟩, ⟨_, he⟩))).1)

/-! ## M13. Certificate-calculus interface (external parts) -/

/-- **Proposition 33**, external parts (its PA-uniform form is an interface field of M13). Bounded
quotation: for fixed `φ` and a literal bound or `t(k) = ⌊k/D⌋`, an accepted `w : φ(k̄)` with
`|w| ≤ t(k)` gives a certificate of `B^V_{t,φ}(k̄)` of length at most `|w| + a + b ℓ(k)`. Exact
quotation: an accepted closed `w` of end `F` gives a certificate of `V(⌜w⌝, ⌜F⌝)` of length at
most `e_* |w|`. -/
def BoundedQuotation : Prop :=
  ∀ (vf : Formula) (gs : List Formula),
    (∀ (φ : Formula) (D : ℕ), φ.scope ≤ 1 → 0 < D → ∃ a b : ℕ, ∀ k w,
      decode w vf gs false = some (φ.instantiate (Term.num k)) → w.length ≤ k / D →
      ∃ q, decode q vf gs false = some (boxend vf φ k (.quot (Term.num k) (Term.num D))) ∧
        q.length ≤ w.length + a + b * ell k) ∧
    (∃ e : ℕ, ∀ w F, decode w vf gs false = some F →
      ∃ q, decode q vf gs false =
          some (vf.many [Term.num (wordnum w), Term.num (wordnum F.encode)]) ∧
        q.length ≤ e * w.length)

/-- **The thresholds `T_h(a, b)`** of Appendix B.2: `a + b ℓ(k) ≤ ⌊k/h⌋` once
`k ≥ max{64, 2ha, (2hb)²}`. -/
def Thresholds : Prop :=
  ∀ h a b k : ℕ, 1 ≤ h → max 64 (max (2 * h * a) ((2 * h * b) ^ 2)) ≤ k → a + b * ell k ≤ k / h

/-! ## M14. Half-budget lifting and logarithmic certificates -/

/-- The conclusion of **Lemma 17** for the data `d`: from `⊢ ∀k > K₀ (□*_{⌊k/2⌋} F(k) → F(k))`,
a cutoff `K` with `⊢ ∀k > K F(k)` and closed `S_*` certificates of `[F]_k` of length at most
`a_F + b_F ℓ(k)` for `k > K`. -/
def HalfBudgetLifting (d : LobData) : Prop :=
  ∀ (F : Formula) (K₀ : ℕ), F.scope ≤ 1 → d.Thm (tailForm K₀ (.imp (boxHalf d.vf F) F)) →
    ∃ K, d.Thm (tailForm K F) ∧ ∃ a b : ℕ, ∃ gen : ℕ → Bytes, ∀ k, K < k →
      decode (gen k) d.vf d.gs false = some (F.instantiate (Term.num k)) ∧
        (gen k).length ≤ a + b * ell k

/-- **Lemma 17** (closed half-budget lifting) for every installation satisfying the interface. -/
def Lemma17 (Laws : LobData → Prop) : Prop := ∀ d, Laws d → HalfBudgetLifting d

/-- The frames `x_k = (s_k, t_k)` of the ladder against the printed opponent. -/
def templateFrame (m : List Bytes) (p ai : Bytes) (T : Tree Bytes Bytes) (k : ℕ) : Frame :=
  (ladder k m, opponent p ai T k)

/-- **Theorem 18** (logarithmic certificates in `S_*`). For a recognized template, assuming its
premise (8) (Lemma 16): closed certificates of the two installed calls, `J_{a_i}(x_k)` at `x_k`
and the root query `Y_{a_i}(τx_k)` at `τx_k`, of length `O(1 + ℓ(k))` on a tail. -/
def Theorem18 (Laws : LobData → Prop) : Prop :=
  ∀ d m p i T, Laws d → Installed.menugood m = true → Recognized m p i T →
    Premise8 d d.ret (templateFrame m p (act m i) T) (act m i) →
    ∃ K a b : ℕ, ∃ gen : ℕ → Bytes × Bytes, ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      d.closedI.decode x (gen k).1 = some (queryJ d.ret x (Installed.aid (act m i))) ∧
      d.closedI.decode x.swap (gen k).2 =
        some (queryY d.ret x.swap (Installed.aid (act m i))) ∧
      (gen k).1.length ≤ a + b * ell k ∧ (gen k).2.length ≤ a + b * ell k

/-- **Corollary 19** (lengths of the first accepted words). Under the hypotheses of Theorem 18,
each of the two searches finds a first accepted word of length `Θ(ℓ(k))` on a tail. -/
def Corollary19 (Laws : LobData → Prop) : Prop :=
  ∀ d m p i T, Laws d → Installed.menugood m = true → Recognized m p i T →
    Premise8 d d.ret (templateFrame m p (act m i) T) (act m i) →
    ∃ K c C : ℕ, 0 < c ∧ ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      ∃ w₁ w₂, search d.closedI x k (queryJ d.ret x (Installed.aid (act m i))) = some w₁ ∧
        search d.closedI x.swap k (queryY d.ret x.swap (Installed.aid (act m i))) = some w₂ ∧
        ell k ≤ c * w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ c * w₂.length ∧ w₂.length ≤ C * ell k

/-- **Theorem 2(2)**. In `S_*`, each recognized template whose premise (8) holds coordinates at
`a_i` beyond a cutoff; a finite collection of templates has a common cutoff. (The word lengths are
Corollary 19.) -/
def Theorem2_2 (Laws : LobData → Prop) : Prop :=
  ∀ d m, Laws d → Installed.menugood m = true →
    ∀ (S : List (Bytes × ℕ × Tree Bytes Bytes)),
      (∀ c ∈ S, Recognized m c.1 c.2.1 c.2.2 ∧
        Premise8 d d.ret (templateFrame m c.1 (act m c.2.1) c.2.2) (act m c.2.1)) →
      ∃ K, ∀ k, K < k → ∀ c ∈ S,
        Coordinates d.closedI m (ladder k m) (opponent c.1 (act m c.2.1) c.2.2 k) (act m c.2.1)

/-- **Corollary 20** (different priorities below a common first choice). Two orderings of an
installed menu of size at least two with common first action `a` give `(a, a)` on a tail, assuming
the premise (8) of each ordered pair; one cutoff serves all such pairs. -/
def Corollary20 (Laws : LobData → Prop) : Prop :=
  ∀ d m, Laws d → Installed.menugood m = true → 2 ≤ m.length →
    (∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m → m₁.head? = some a → m₂.head? = some a →
      Premise8 d d.ret (fun k => (ladder k m₁, ladder k m₂)) a) →
    ∃ K, ∀ k, K < k → ∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m → m₁.head? = some a →
      m₂.head? = some a → Coordinates d.closedI m (ladder k m₁) (ladder k m₂) a

/-! ## M15. Contextual installation -/

/-- **Lemma 26** (conservative elaboration), interface level. The converse: prefixing `@` to a
closed word of end `H` gives a contextual certificate of `H` at every frame. Erasure: under the
interface, every accepted contextual end is a theorem. (Primitive recursiveness is the executable
definition `elaborate`; soundness in ℕ is `CheckerSoundness`.) -/
def Lemma26 (Laws : LobData → Prop) : Prop :=
  (∀ w s t vf gs, elaborate (64 :: w) s t vf gs = decode w vf gs false) ∧
  (∀ d, Laws d → ∀ x c H, d.contextualI.decode x c = some H → d.Thm H)

/-- **Theorem 27** (one contextual cutoff for all recognized trees), assuming the contextual
premise of each priority (Lemma 25 with the rank construction). There is `K_A` and, for each
`i < r`, a closed word `p_i` such that at every `k > K_A` and every `t` with `g_i(k, t) = 1` the
words `dadb@p_i` and `pdsdb@p_i` certify the two local queries and the encounter coordinates at
`a_i`; and for `r ≥ 2` the literal nondefault partners at each such `k` are infinitely many.
Reciprocation at every budget is Theorem 2(1). -/
def Theorem27 (Laws : LobData → Prop) : Prop :=
  ∀ d m, Laws d → Installed.menugood m = true →
    (∀ i, 1 ≤ i → i < m.length → ContextualPremise d m i) →
    ∃ K : ℕ, ∃ pw : ℕ → Bytes, ∀ k, K < k →
      (∀ i t, 1 ≤ i → i < m.length → good m i k t = true →
        let x := (ladder k m, t)
        d.contextualI.decode x (b!"dadb@" ++ pw i) =
          some (queryJ d.retLoc x (Installed.aid (act m i))) ∧
        d.contextualI.decode x.swap (b!"pdsdb@" ++ pw i) =
          some (queryY d.retLoc x.swap (Installed.aid (act m i))) ∧
        Coordinates d.contextualI m (ladder k m) t (act m i)) ∧
      (2 ≤ m.length → (exceptions d.contextualI m k).Infinite)

/-- **Theorem 2(4)**. In the contextual installation one cutoff `K_A` works for every canonical
recognized tree of the menu, across all `i < r` and all `k > K_A`, with a fixed pair of submitted
words per priority. -/
def Theorem2_4 (Laws : LobData → Prop) : Prop :=
  ∀ d m, Laws d → Installed.menugood m = true →
    (∀ i, 1 ≤ i → i < m.length → ContextualPremise d m i) →
    ∃ K : ℕ, ∃ w₁ w₂ : ℕ → Bytes, ∀ k, K < k → ∀ i p T, Recognized m p i T →
      let x := (ladder k m, opponent p (act m i) T k)
      d.contextualI.decode x (w₁ i) = some (queryJ d.retLoc x (Installed.aid (act m i))) ∧
      d.contextualI.decode x.swap (w₂ i) =
        some (queryY d.retLoc x.swap (Installed.aid (act m i))) ∧
      Coordinates d.contextualI m (ladder k m) (opponent p (act m i) T k) (act m i)

/-- **Section 9.3**, no uniform closed section: no common tail carries closed certificates within
budget of the joint queries for all combs at once (it would give infinitely many nondefault
partners at one budget, against Theorem 21). -/
def NoUniformClosedSection : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) → 2 ≤ m.length →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        ¬ ∃ K, ∀ k, K < k → ∀ u, ∃ w, w.length ≤ k ∧
          let x := (ladder k m, combText p k (act m i) (dflt m) u)
          (Installation.closed vf gs R).decode x w = some (queryJ R x (Installed.aid (act m i)))

/-- **Proposition 29** (comparison at a fixed arithmetic endpoint). Closed evidence embeds in
contextual evidence at cost one character; under the interface, contextual evidence at a frame
transforms to closed evidence of the same end with a frame-dependent monotone grade map; for
`r ≥ 2`, beyond `K_A`, no single grade map works across all frames, even on the successful joint
queries of one fixed priority. -/
def Proposition29 (Laws : LobData → Prop) : Prop :=
  (∀ (d : LobData) x w H, d.closedI.decode x w = some H →
    d.contextualI.decode x (64 :: w) = some H ∧ (64 :: w).length = w.length + 1) ∧
  (∀ d, Laws d → ∀ x, ∃ ρ : ℕ → ℕ, Monotone ρ ∧ ∀ c H, d.contextualI.decode x c = some H →
    ∃ e, d.closedI.decode x e = some H ∧ e.length ≤ ρ c.length) ∧
  (∀ d m, Laws d → Installed.menugood m = true → 2 ≤ m.length →
    (∀ i, 1 ≤ i → i < m.length → ContextualPremise d m i) →
    ∃ K, ∀ k, K < k → ∀ i, 1 ≤ i → i < m.length →
      ¬ ∃ ρ : ℕ → ℕ, ∀ t c, good m i k t = true →
        d.contextualI.decode (ladder k m, t) c =
            some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) →
          ∃ e, d.closedI.decode (ladder k m, t) e =
              some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) ∧
            e.length ≤ ρ c.length)

/-! ## M16. Compared calculus and the padded checker -/

/-- **Appendix C**, the padded checker, external parts. Exact quotation stays linear; logarithmic
specialization fails already for `T(x) = (x = x) ∧ (0 = 0)` (every word for `[T]_k` is longer than
`k`); the closed box at half budget is empty for `F(x) = (x ≠ x) ∧ (0 = 0)`; and no nondefault
joint goal succeeds at any positive budget, so `E_k = ∅`. -/
def PaddedChecker : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    (∃ e : ℕ, ∀ w F, decode w vf gs true = some F →
      ∃ q, decode q vf gs true =
          some (vf.many [Term.num (wordnum w), Term.num (wordnum F.encode)]) ∧
        q.length ≤ e * w.length) ∧
    (∀ k w, 0 < k → decode w vf gs true =
        some (.and (.eq (Term.num k) (Term.num k)) (.eq .zero .zero)) → k < w.length) ∧
    (∀ k w, 0 < k → w.length ≤ k / 2 → decode w vf gs true ≠
        some (.and (.neg (.eq (Term.num k) (Term.num k))) (.eq .zero .zero))) ∧
    (StandardModel m true vf gs (.closed vf gs R true) → ∀ k, 0 < k →
      exceptions (.closed vf gs R true) m k = ∅)

/-- A compared calculus in the sense of Critch's internalized proof operations with linear
expansion `E(m) = e m` (Appendix C): bounded provability `prf m F` (a proof of at most `m`
characters), with the parameterized rule as a field. The full field list is part of M16. -/
structure ComparedCalculus where
  prf : ℕ → Formula → Prop
  e : ℕ
  mono : ∀ {m m' F}, m ≤ m' → prf m F → prf m' F

/-- **Lemma 34** (half-budget closure in the compared calculus), for a calculus `S` satisfying the
laws `SLaws` (Critch's Properties 1–4 in the linear case, fixed in M16): from the display (8) read
in `S` for `P`, a cutoff `K` and an `S`-proof of `∀k > K P(k)`. -/
def Lemma34 (SLaws : ComparedCalculus → Prop) (box : ComparedCalculus → Formula → Formula) :
    Prop :=
  ∀ S, SLaws S → ∀ (P : Formula) (K₀ : ℕ), P.scope ≤ 1 →
    (∃ n, S.prf n (tailForm K₀ (.imp (box S P) P))) → ∃ K n, S.prf n (tailForm K P)

end PriorityGames.Claims

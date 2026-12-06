import PriorityGames.Statements
import PriorityGames.Meta.Headline

/-!
# Evidence wires and proof transformations (M9)

Definition 9 and Lemma 10 of the paper, with the grade maps and proof transformations of
Section 3:

* `evidenceConventions`: the empty word has no end under either principal installation, and the
  evidence wires are nested in the grade;
* `changeOfSource` (Lemma 10): the pullback of an evidence wire along a change of frame is the
  evidence wire of the reindexed checker;
* `proofTransformations`: identities and composites of proof transformations;
* `closedEvidence`: for a single-end decoder the wire is cut out by the decoder at one frame.
-/

namespace PriorityGames.Abstract

open PriorityGames.Claims PriorityGames.Interpreter PriorityGames.Surface

/-- **The empty word has no closed end.** -/
theorem decode_nil (vf : Formula) (gs : List Formula) (pad : Bool) :
    Surface.decode [] vf gs pad = none := by
  simp [Surface.decode, cert]

/-- **The empty word has no contextual end.** -/
theorem elaborate_nil (s t : Bytes) (vf : Formula) (gs : List Formula) :
    elaborate [] s t vf gs = none := by
  simp [elaborate, Wire.sep]

/-- **Conventions of Definition 9.** -/
@[headline] theorem evidenceConventions : EvidenceConventions := by
  refine ⟨fun vf gs R I hI x => ?_, fun Γ D H n n' hn p hp => ⟨hp.1.trans hn, hp.2⟩⟩
  simp only [principal, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · exact decode_nil vf gs false
  · exact elaborate_nil x.1 x.2 vf gs

/-- **Lemma 10 (change of source).** -/
@[headline] theorem changeOfSource : ChangeOfSource := by
  intro Γ Δ D H v n
  refine ⟨⟨fun q => ⟨(q.1.1, q.1.2.2), ?_⟩, fun p => ⟨(p.1.1, (v p.1.1, p.1.2)), ?_⟩, ?_, ?_⟩,
    fun q => rfl⟩
  · obtain ⟨⟨d, g, w⟩, h, e⟩ := q
    simp only at e
    subst e
    exact h
  · exact ⟨p.2, rfl⟩
  · rintro ⟨⟨d, g, w⟩, h, e⟩
    simp only at e
    subst e
    rfl
  · rintro ⟨⟨d, w⟩, h⟩
    rfl

/-- **Identities and composites of proof transformations** (Section 3). -/
@[headline] theorem proofTransformations : ProofTransformations := by
  refine ⟨fun Γ D H x => ⟨⟨id, monotone_id, fun _ w => w, fun _ _ _ _ _ _ => rfl⟩, rfl,
    fun _ _ => rfl⟩, fun Γ D D' D'' H H' H'' x f g => ?_⟩
  refine ⟨⟨g.ρ ∘ f.ρ, g.mono.comp f.mono, fun n w => g.map (f.ρ n) (f.map n w), ?_⟩, rfl,
    fun _ _ => rfl⟩
  intro n n' w h h' hn
  have e : (f.map n' ⟨w, h'⟩ : Bytes) = f.map n ⟨w, h⟩ := f.compat n n' w h h' hn
  have h₂ : (f.map n ⟨w, h⟩ : Bytes) ∈ Cert D' (f.ρ n') H' x := e ▸ (f.map n' ⟨w, h'⟩).2
  have key := g.compat (f.ρ n) (f.ρ n') _ (f.map n ⟨w, h⟩).2 h₂ (f.mono hn)
  have hs : f.map n' ⟨w, h'⟩ = ⟨_, h₂⟩ := Subtype.ext e
  simp only [Function.comp]
  rw [hs]
  exact key

/-- **Closed evidence**: a single-end decoder has the evidence wire of one frame. -/
@[headline] theorem closedEvidence : ClosedEvidence := by
  intro I h x₀ n H
  ext p
  simp [Ev, I.frame_indep h p.1 x₀]

end PriorityGames.Abstract

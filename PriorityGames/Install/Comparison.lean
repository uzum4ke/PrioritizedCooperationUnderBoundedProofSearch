import PriorityGames.Install.Concrete
import PriorityGames.Lob.Sections

/-!
# Effective comparison at one endpoint (M23, Proposition 29)

A finite search tests whether every contextual end at one frame and input grade has a closed
word within a candidate output grade. The certificate laws guarantee that this search eventually
succeeds, so the least successful grade is a computable monotone bound.
-/

namespace PriorityGames.Install

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Interpreter PriorityGames.Claims

/-- Find a closed certificate for an end among the words of length at most `n`. -/
def closeEndpointWithin (I : Installation) (x : Frame) (H : Formula) (n : ℕ) : Option Bytes :=
  (bytesUpTo n).find? fun w => I.decode x w = some H

/-- Test whether the candidate grade `b` covers every accepted contextual word through grade
`n` at the frame `x`. -/
def endpointCoverageWithin (contextual closed : Installation) (x : Frame) (n b : ℕ) : Bool :=
  (bytesUpTo n).all fun c =>
    match contextual.decode x c with
    | none => true
    | some H => (closeEndpointWithin closed x H b).isSome

/-- Search for the first output grade that covers the input grade at this frame. -/
def endpointGrade (contextual closed : Installation) (x : Frame)
    (h : ∀ n, ∃ b, endpointCoverageWithin contextual closed x n b = true) (n : ℕ) : ℕ :=
  Nat.find (h n)

/-- Every finite input grade admits a closed output grade for the concrete PA installation. -/
theorem endpointCoverage_exists (m : List Bytes) (x : Frame) (n : ℕ) :
    ∃ b, endpointCoverageWithin (dC m).contextualI (dC m).closedI x n b = true := by
  obtain ⟨ρ, hmono, hρ⟩ := Lob.proposition29.2.1 (dC m) (certLaws_dC m) x
  refine ⟨ρ n, List.all_eq_true.2 fun c hc => ?_⟩
  cases hd : (dC m).contextualI.decode x c with
  | none => rfl
  | some H =>
    simp only [closeEndpointWithin, List.find?_isSome, decide_eq_true_eq]
    obtain ⟨e, he, hl⟩ := hρ c H hd
    exact ⟨e, Lob.mem_bytesUpTo _ _ (hl.trans (hmono (Lob.length_le_of_mem_bytesUpTo hc))), he⟩

/-- **Proposition 29**, effectivity at a fixed frame. The computed grade is monotone and the
bounded search produces a closed word with exactly the original end. -/
@[headline] theorem effective_endpoint_comparison (m : List Bytes) (x : Frame) :
    let closed := (dC m).closedI
    let contextual := (dC m).contextualI
    let ρ := endpointGrade contextual closed x (endpointCoverage_exists m x)
    Monotone ρ ∧ ∀ c H, contextual.decode x c = some H →
      ∃ e, closeEndpointWithin closed x H (ρ c.length) = some e ∧
        closed.decode x e = some H ∧ e.length ≤ ρ c.length := by
  dsimp only
  constructor
  · intro n n' hn
    apply Nat.find_mono
    intro b hb
    exact List.all_eq_true.2 fun c hc => List.all_eq_true.1 hb c
      (Lob.mem_bytesUpTo _ _ ((Lob.length_le_of_mem_bytesUpTo hc).trans hn))
  · intro c H hd
    have h := List.all_eq_true.1 (Nat.find_spec (endpointCoverage_exists m x c.length)) c
      (Lob.mem_bytesUpTo _ _ le_rfl)
    simp only [hd] at h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    exact ⟨e, he, by simpa using List.find?_some he,
      Lob.length_le_of_mem_bytesUpTo (List.mem_of_find?_eq_some he)⟩

end PriorityGames.Install

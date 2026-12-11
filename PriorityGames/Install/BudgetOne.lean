import PriorityGames.Install.Benchmarks

/-!
# The budget-one outcomes (M23, Appendix D)

At budget one the ladder's scans exhaust their words and the printed opponent takes its
fallback branch. The proof uses the word-length bound before any arithmetic formula is read.
-/

namespace PriorityGames.Install

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Guest PriorityGames.Guest.Canonical
  PriorityGames.Interpreter PriorityGames.Claims PriorityGames.Abstract

private theorem search_one_eq_none {I : Installation} (hr : RejectsShort I) (x : Frame)
    (H : Formula) : search I x 1 H = none := by
  cases hs : search I x 1 H with
  | none => rfl
  | some w =>
    have hw := length_le_of_mem_searchWords (search_mem hs)
    have hd := search_spec hs
    rw [hr x w (by omega)] at hd
    cases hd

private theorem ladder_defaults_one {I : Installation} {m : List Bytes}
    (hm : Installed.menugood m = true) (hr : RejectsShort I) (t : Bytes) :
    returnSet I m (ladder 1 m, t) = {dflt m} := by
  rw [actionAdequacy I m hm hr]
  have hnone : (m.dropLast.find? fun _ => false) = none := List.find?_eq_none.2 (by simp)
  simp [ladderMap, search_one_eq_none hr, hnone, dflt]

private theorem tree_defaults_one {I : Installation} {m : List Bytes} {p a b : Bytes}
    (hm : Installed.menugood m = true) (hP : Printed p m (.node 1 a (.leaf a) (.leaf b)))
    (s : Bytes) :
    returnSet I m (print p (.node 1 a (.leaf a) (.leaf b)), s) = {b} := by
  let x : Frame := (print p (.node 1 a (.leaf a) (.leaf b)), s)
  have hv : treeview m x.1 = some (p, (.node 1 (oppQuery p a) (.leaf a) (.leaf b))) :=
    treeview_print hP
  have hb : b ∈ m := hP.labels.1 b (by simp [Tree.leaves])
  have hroot : step I m x (.pc 0) = .scan (oppQuery p a) 1 0 (.pc 1) (.pc 2) p := by
    rw [step_pc_of_treeview hv]
    rfl
  have hfallback : step I m x (.pc 2) = .halt (Installed.aid b) := by
    rw [step_pc_of_treeview hv]
    rfl
  have hnone : (searchWords 1).any (trial I m x (oppQuery p a) p) = false := by
    rw [List.any_eq_false]
    intro w hw
    have hlen := length_le_of_mem_searchWords hw
    simp [trial, show ¬ 3 ≤ w.length by omega]
  obtain ⟨_, hs⟩ := path_scan_any (I := I) (m := m) (x := x) (q := oppQuery p a)
    (who := p) (k := 1) (y := .pc 1) (n := .pc 2) (Words.searchSize 100 1) 0 (by simp)
  rw [filterMap_range'_zero, hnone] at hs
  exact returnSet_eq_singleton hm hb
    (.step (by simp [Config.IsHalt]) (step_init_of_treeview hv)
      (.step (by simp [Config.IsHalt]) hroot
        (hs.trans (.step (by simp [Config.IsHalt]) hfallback (.refl _)))))

/-- **Appendix D**. At budget one the two concrete checkers yield `(E, D)` against `DU`
and `(E, E)` against `EU`. -/
@[headline] theorem budget_one :
    ∀ I ∈ [(dC cdeMenu).closedI, (dC cdeMenu).contextualI],
      Out I cdeMenu (ladder 1 cdeMenu) (du b!"DU" 1) = ({b!"E"}, {b!"D"}) ∧
      Out I cdeMenu (ladder 1 cdeMenu) (eu b!"EU" 1) = ({b!"E"}, {b!"E"}) := by
  intro I hI
  have hm : Installed.menugood cdeMenu = true := by decide
  have hr : RejectsShort I := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl
    · exact rejectsShort_closed _ _ _ _
    · exact rejectsShort_contextual _ _ _
  have hd : Printed b!"DU" cdeMenu (.node 1 b!"C" (.leaf b!"C") (.leaf b!"D")) :=
    printed_single_fallback 1 hm (by decide) (by decide) (by decide)
  have he : Printed b!"EU" cdeMenu (.node 1 b!"D" (.leaf b!"D") (.leaf b!"E")) :=
    printed_single_fallback 1 hm (by decide) (by decide) (by decide)
  exact ⟨Prod.ext (ladder_defaults_one hm hr _) (tree_defaults_one hm hd _),
    Prod.ext (ladder_defaults_one hm hr _) (tree_defaults_one hm he _)⟩

end PriorityGames.Install

import PriorityGames.Lob.Scan

/-!
# Positive coordination from accepted scans (M14)

Operational facts about the encounters of Phase 3, for any installation that rejects short
words:

* `ladderMap_print`: against the print of a root `node(k, a_i, leaf a_i, V)` whose fallback leaves
  come after position `i` (a recognized opponent, or any text the recognizer `good` accepts), the
  actions `a_h`, `h < i`, are not possible returns, so the ladder commits to `a_i` once the scan
  for `J_{a_i}` succeeds;
* `coordinates_print`, `coordinates_recognized`: if moreover the opponent's root scan for
  `Y_{a_i}` succeeds, the encounter coordinates at `a_i`;
* `returnSet_ladder_perm`: a ladder print in another order of the menu returns its first action
  against a ladder print once the scan for the joint query succeeds;
* `menugood_perm`: installed menus are closed under permutation.
-/

namespace PriorityGames.Lob

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Surface.Wire PriorityGames.Claims
  PriorityGames.Abstract PriorityGames.Interpreter PriorityGames.Guest PriorityGames.Guest.Canonical

variable {I : Installation} {m : List Bytes}

/-! ## Printed opponents -/

theorem leaves_atBudget (k : ℕ) : ∀ T : Tree Bytes Bytes, (atBudget k T).leaves = T.leaves
  | .leaf _ => rfl
  | .node _ _ U V => by simp [atBudget, Tree.leaves, leaves_atBudget k U, leaves_atBudget k V]

theorem guards_atBudget (k : ℕ) : ∀ T : Tree Bytes Bytes, (atBudget k T).guards = T.guards
  | .leaf _ => rfl
  | .node _ _ U V => by simp [atBudget, Tree.guards, guards_atBudget k U, guards_atBudget k V]

/-- The printed opponent at budget `k` is a canonical print. -/
theorem printed_opponent {p ai : Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 ai (.leaf ai) T)) (k : ℕ) :
    Printed p m (.node k ai (.leaf ai) (atBudget k T)) := by
  refine ⟨h.validid, h.ident_menu, ?_⟩
  have := h.labels
  simp only [LabelsIn, Tree.leaves, Tree.guards, leaves_atBudget, guards_atBudget] at this ⊢
  exact this

theorem opponent_eq_print (p ai : Bytes) (T : Tree Bytes Bytes) (k : ℕ) :
    opponent p ai T k = print p (.node k ai (.leaf ai) (atBudget k T)) := rfl

/-! ## The ladder against a printed root at priority `i` -/

section Print

variable {p : Bytes} {i k : ℕ} {V : Tree Bytes Bytes}

/-- The actions before `a_i` are not possible returns of the print of `node(k, a_i, leaf a_i, V)`
when the leaves of `V` come after position `i`. -/
theorem not_mem_ret_print (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hlow : ∀ a ∈ V.leaves, a ∈ m.drop i) {b : Bytes} (hb : b ∈ m.take (i - 1)) :
    b ∉ ret m (print p (.node k (act m i) (.leaf (act m i)) V)) := by
  have hnd := Installed.nodup_of_menugood hm
  rw [mem_ret_root hP]
  rintro ⟨-, hb' | hb'⟩
  · subst hb'
    have h1 : act m i ∈ m.drop (i - 1) := by
      rw [act_eq hi hil.le, List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp⟩
    exact List.disjoint_take_drop hnd le_rfl hb h1
  · have h1 : b ∈ m.drop (i - 1) := by
      have := hlow b hb'
      rw [show i = i - 1 + 1 by omega, ← List.drop_drop] at this
      exact List.mem_of_mem_drop this
    exact List.disjoint_take_drop hnd le_rfl hb h1

/-- **The ladder commits to `a_i`** against such a print once the joint scan succeeds. -/
theorem ladderMap_print (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hlow : ∀ a ∈ V.leaves, a ∈ m.drop i)
    (hJ : (search I (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) k
      (queryJ I.ret (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V))
        (Installed.aid (act m i)))).isSome) :
    ladderMap I m k (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) = act m i := by
  have hsplit : m.dropLast = m.take (i - 1) ++ act m i :: m.dropLast.drop i := by
    have h1 : m.dropLast.take (i - 1) = m.take (i - 1) := by
      rw [List.dropLast_eq_take, List.take_take]; congr 1; simp; omega
    have h2 : m.dropLast.drop (i - 1) = act m i :: m.dropLast.drop i := by
      rw [act_eq hi hil.le, List.drop_eq_getElem_cons (by simp; omega), List.getElem_dropLast]
      congr 1
      rw [show i - 1 + 1 = i by omega]
    rw [← h1, ← h2, List.take_append_drop]
  have hret : act m i ∈ ret m (print p (.node k (act m i) (.leaf (act m i)) V)) := by
    rw [mem_ret_root hP]
    exact ⟨act_mem hi hil.le, Or.inl rfl⟩
  rw [ladderMap_eq, hsplit, List.find?_append,
    List.find?_eq_none.2 (fun b hb => by simp [not_mem_ret_print hm hi hil hP hlow hb])]
  simp [hret, hJ]

/-- **Coordination at `a_i`** against such a print: the ladder's joint scan and the print's root
scan both succeed. -/
theorem coordinates_print (hm : Installed.menugood m = true) (hr : RejectsShort I) (hi : 1 ≤ i)
    (hil : i < m.length) (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hlow : ∀ a ∈ V.leaves, a ∈ m.drop i)
    (hJ : (search I (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) k
      (queryJ I.ret (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V))
        (Installed.aid (act m i)))).isSome)
    (hY : (search I (print p (.node k (act m i) (.leaf (act m i)) V), ladder k m) k
      (queryY I.ret (print p (.node k (act m i) (.leaf (act m i)) V), ladder k m)
        (Installed.aid (act m i)))).isSome) :
    Coordinates I m (ladder k m) (print p (.node k (act m i) (.leaf (act m i)) V)) (act m i) := by
  have hai := act_mem hi hil.le
  set t := print p (.node k (act m i) (.leaf (act m i)) V) with ht
  set s := ladder k m
  have hL : returnSet I m (s, t) = {act m i} := by
    rw [actionAdequacy I m hm hr, ladderMap_print hm hi hil hP hlow hJ]
  refine Prod.ext hL ?_
  have hv : treeview m (t, s).1 = some (p,
      (Guest.Tree.node k (act m i) (.leaf (act m i)) V).mapGuards (oppQuery p)) :=
    treeview_print hP
  obtain ⟨hc, hU, -⟩ := (locatedAt_compile
    ((Guest.Tree.node k (act m i) (.leaf (act m i)) V).mapGuards (oppQuery p))).node
  have hs : Interpreter.step I m (t, s) (.pc 0) =
      .scan (oppQuery p (act m i)) k 0 (.pc 1) (.pc 2) p := by
    rw [step_pc_of_treeview hv, hc]
    rfl
  obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := (t, s)) (q := oppQuery p (act m i))
    (who := p) (k := k) (y := .pc 1) (n := .pc 2) (Words.searchSize 100 k) 0 (by omega)
  have hyes : ((List.range' 0 (Words.searchSize 100 k)).filterMap (Words.rankword k)).any
      (trial I m (t, s) (oppQuery p (act m i)) p) = true := by
    rw [filterMap_range'_zero, List.any_eq_true]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hY
    have hd := search_spec hw
    refine ⟨w, search_mem hw, ?_⟩
    simp only [trial, decide_eq_true_eq]
    rw [eventgoal_opp _ _ hP.ident (ne_opp_of_validid hP.validid) hai]
    refine ⟨?_, rfl, hd⟩
    by_contra h3
    rw [hr _ _ (by omega)] at hd
    cases hd
  rw [hyes] at hl
  simp only [↓reduceIte] at hl
  exact returnSet_eq_singleton hm hai
    (.step (by simp [Config.IsHalt]) (step_init_of_treeview hv)
      (.step (by simp [Config.IsHalt]) hs (hl.trans
        (.step (by simp [Config.IsHalt]) (by rw [step_pc_of_treeview hv, hU.leaf]) (.refl _)))))

end Print

/-! ## The ladder against a recognized opponent -/

/-- **The ladder commits to `a_i`** against a recognized opponent once the joint scan succeeds. -/
theorem ladderMap_recognized (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hR : Recognized m p i T) {k : ℕ}
    (hJ : (search I (ladder k m, opponent p (act m i) T k) k
      (queryJ I.ret (ladder k m, opponent p (act m i) T k) (Installed.aid (act m i)))).isSome) :
    ladderMap I m k (ladder k m, opponent p (act m i) T k) = act m i :=
  ladderMap_print hm hR.pos hR.lt (printed_opponent hR.printed k)
    (by rw [leaves_atBudget]; exact hR.lower) hJ

/-- **Coordination at `a_i`** against a recognized opponent: the ladder's joint scan and the
opponent's root scan both succeed. -/
theorem coordinates_recognized (hm : Installed.menugood m = true) (hr : RejectsShort I)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (hR : Recognized m p i T) {k : ℕ}
    (hJ : (search I (ladder k m, opponent p (act m i) T k) k
      (queryJ I.ret (ladder k m, opponent p (act m i) T k) (Installed.aid (act m i)))).isSome)
    (hY : (search I (opponent p (act m i) T k, ladder k m) k
      (queryY I.ret (opponent p (act m i) T k, ladder k m) (Installed.aid (act m i)))).isSome) :
    Coordinates I m (ladder k m) (opponent p (act m i) T k) (act m i) :=
  coordinates_print hm hr hR.pos hR.lt (printed_opponent hR.printed k)
    (by rw [leaves_atBudget]; exact hR.lower) hJ hY

/-! ## Ladders in other orders -/

/-- **Installed menus are closed under permutation.** -/
theorem menugood_perm {m₁ : List Bytes} (h : m₁.Perm m) (hm : Installed.menugood m = true) :
    Installed.menugood m₁ = true := by
  simp only [Installed.menugood, decide_eq_true_eq] at hm ⊢
  obtain ⟨hne, hnd, hc⟩ := hm
  refine ⟨fun e => hne (List.Perm.eq_nil (e ▸ h).symm), h.nodup_iff.2 hnd, ?_⟩
  rw [h.length_eq]
  rcases hc with ⟨hl, hb⟩ | hb
  · exact Or.inl ⟨hl, fun a ha => hb a (h.mem_iff.1 ha)⟩
  · exact Or.inr fun a ha => hb a (h.mem_iff.1 ha)

/-- **A ladder print returns its first action** against a ladder print, at the interpreter of
the menu `m`, once the scan for its joint query succeeds. -/
theorem returnSet_ladder_perm (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    (hr : RejectsShort I) {m₁ m₂ : List Bytes} (h₁ : m₁.Perm m) (h₂ : m₂.Perm m) {a : Bytes}
    (ha : m₁.head? = some a) {k : ℕ}
    (hJ : (search I (ladder k m₁, ladder k m₂) k
      (queryJ I.ret (ladder k m₁, ladder k m₂) (Installed.aid a))).isSome) :
    returnSet I m (ladder k m₁, ladder k m₂) = {a} := by
  have hm₁ := menugood_perm h₁ hm
  have hm₂ := menugood_perm h₂ hm
  have hlad := ladread_ladder hm₁ k
  have ha₁ : a ∈ m₁ := List.mem_of_mem_head? ha
  have ham : a ∈ m := h₁.mem_iff.1 ha₁
  have hl₁ : m₁.length = m.length := h₁.length_eq
  set x : Frame := (ladder k m₁, ladder k m₂)
  have hret : a ∈ ret m₁ x.2 := by
    rw [ret_ladder (fun b hb => Installed.ident_of_menugood hm₂ hb)]
    exact ha₁
  have h0 : Interpreter.step I m x .init = .stage 0 := by
    have hall : m.all (· ∈ m₁) = true := List.all_eq_true.2 fun b hb => by
      simpa using h₁.mem_iff.2 hb
    simp only [Interpreter.step, x, hlad, hl₁, hall, and_self, ↓reduceIte]
  have hs : Interpreter.step I m x (.stage 0) =
      .scan (jointQuery b!"L_k" a) k 0 (.halt (Installed.aid a)) (.stage 1) b!"L_k" := by
    have h0a : m₁[0]? = some a := by rw [List.head?_eq_getElem?] at ha; exact ha
    simp only [Interpreter.step, x, hlad, h0a, show ¬ (0 + 1 = m₁.length) by omega, ↓reduceIte,
      hret]
  obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := x) (q := jointQuery b!"L_k" a)
    (who := b!"L_k") (k := k) (y := .halt (Installed.aid a)) (n := .stage 1)
    (Words.searchSize 100 k) 0 (by omega)
  have hyes : ((List.range' 0 (Words.searchSize 100 k)).filterMap (Words.rankword k)).any
      (trial I m x (jointQuery b!"L_k" a) b!"L_k") = true := by
    rw [filterMap_range'_zero, List.any_eq_true]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hJ
    have hd := search_spec hw
    refine ⟨w, search_mem hw, ?_⟩
    simp only [trial, decide_eq_true_eq]
    rw [eventgoal_joint _ _ ham]
    refine ⟨?_, rfl, hd⟩
    by_contra h3
    rw [hr _ _ (by omega)] at hd
    cases hd
  rw [hyes] at hl
  simp only [↓reduceIte] at hl
  exact returnSet_eq_singleton hm ham
    (.step (by simp [Config.IsHalt]) h0 (.step (by simp [Config.IsHalt]) hs hl))

end PriorityGames.Lob

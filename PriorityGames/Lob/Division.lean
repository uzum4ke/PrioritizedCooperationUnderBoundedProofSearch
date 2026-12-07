import PriorityGames.Lob.Certs
import PriorityGames.Statements.Claims.Compared

/-!
# The literal division proof (M16)

**The division printer** of Appendix C (`division.py`) in `S_*`. From accepted words for the rules
`divRules D`, the word `divProof base D n` certifies `⌊n/D⌋‾ = quot(n̄, D̄)`:

* `divPrefix base D n` certifies `E_{n mod D}(n̄, ⌊n/D⌋‾)`, one step per binary digit of `n`
  (`decode_divPrefix`). The step from the prefix `p = ⌊N/2⌋` to `N = 2p + b` writes
  `p = D q + r` and `2r + b = D j + r'`. Then `N = D (2q + j) + r'`, with `N̄ = A_b(p̄)` and
  `(2q + j)‾ = A_j(q̄)` (`num_bit`), so the rule `divStep2 D r b` specialized at `p̄`, `q̄` applies.
  While the quotient is zero it uses `divStep1 D r b` instead, since `A_0(0)` is not the numeral
  `0`;
* Euclidean division `divClose D r` closes the chain.

Each step costs `O(1 + ℓ(N))` bytes and there are `size n + 1` of them, so the proof has
`O((1 + ℓ(n))²)` bytes (`length_divPrefix`).
-/

namespace PriorityGames.Lob

open PriorityGames.Bytes PriorityGames.Surface PriorityGames.Surface.Wire PriorityGames.Claims

/-! ## Numerals -/

theorem num_zero : Term.num 0 = .zero := by
  rw [Term.num]
  simp

/-- The Horner step: `(2p + b)‾ = A_b(p̄)` when `2p + b > 0`. -/
theorem num_bit (p : ℕ) (b : Bool) (h : 0 < 2 * p + b.toNat) :
    Term.num (2 * p + b.toNat) = bitA b (Term.num p) := by
  cases b
  · simp only [Bool.toNat_false, Nat.add_zero] at h ⊢
    rw [Term.num]
    simp [bitA, show 2 * p ≠ 0 by omega, show 2 * p / 2 = p by omega]
  · simp only [Bool.toNat_true] at h ⊢
    rw [Term.num]
    simp [bitA, show (2 * p + 1) / 2 = p by omega, show (2 * p + 1) % 2 = 1 by omega]

/-! ## Scopes of the rule shapes -/

@[simp] theorem bitA_scope (b : Bool) (t : Term) : (bitA b t).scope = t.scope := by
  cases b <;> simp [bitA, Term.scope, Term.two]

@[simp] theorem bitA_noParam (b : Bool) (t : Term) : (bitA b t).noParam = t.noParam := by
  cases b <;> simp [bitA, Term.noParam, Term.two]

@[simp] theorem divE_scope (D r : ℕ) (p v : Term) : (divE D r p v).scope = max p.scope v.scope := by
  simp [divE, Formula.scope, Term.scope]

@[simp] theorem divE_noParam (D r : ℕ) (p v : Term) :
    (divE D r p v).noParam = (p.noParam && v.noParam) := by
  simp [divE, Formula.noParam, Term.noParam]

@[simp] theorem divEnd_scope (D : ℕ) (p v : Term) :
    (divEnd D p v).scope = max v.scope p.scope := by
  simp [divEnd, Formula.scope, Term.scope]

@[simp] theorem divEnd_noParam (D : ℕ) (p v : Term) :
    (divEnd D p v).noParam = (v.noParam && p.noParam) := by
  simp [divEnd, Formula.noParam, Term.noParam]

/-! ## The specialized rules -/

theorem spec_divStep1 (D r p : ℕ) (b : Bool) :
    specAll (divStep1 D r b) (Term.num p) = .imp (divE D r (Term.num p) .zero)
      (divE D ((2 * r + b.toNat) % D) (bitA b (Term.num p)) .zero) := by
  cases b <;> simp [specAll, divStep1, divE, bitA, Term.two, Formula.instantiate, Formula.subst,
    Formula.bind, Term.bind, Formula.substVar]

theorem spec_divStep2_gen (D r s p : ℕ) (b j : Bool) :
    specAll (.all (.all (.imp (divE D r (.var 1) (.var 0))
      (divE D s (bitA b (.var 1)) (bitA j (.var 0)))))) (Term.num p) =
      .all (.imp (divE D r (Term.num p) (.var 0))
        (divE D s (bitA b (Term.num p)) (bitA j (.var 0)))) := by
  cases b <;> cases j <;> simp [specAll, divE, bitA, Term.two, Formula.instantiate,
    Formula.subst, Formula.bind, Term.bind, Formula.substVar]

theorem spec_divStep2 (D r p : ℕ) (b : Bool) :
    specAll (divStep2 D r b) (Term.num p) = .all (.imp (divE D r (Term.num p) (.var 0))
      (divE D ((2 * r + b.toNat) % D) (bitA b (Term.num p))
        (bitA ((2 * r + b.toNat) / D == 1) (.var 0)))) :=
  spec_divStep2_gen D r _ p b _

theorem spec_divStep2' (D r s p q : ℕ) (b j : Bool) :
    specAll (.all (.imp (divE D r (Term.num p) (.var 0))
      (divE D s (bitA b (Term.num p)) (bitA j (.var 0))))) (Term.num q) =
      .imp (divE D r (Term.num p) (Term.num q)) (divE D s (bitA b (Term.num p))
        (bitA j (Term.num q))) := by
  cases b <;> cases j <;> simp [specAll, divE, bitA, Term.two, Formula.instantiate,
    Formula.subst, Formula.bind, Term.bind, Formula.substVar]

theorem spec_divClose (D r n : ℕ) :
    specAll (divClose D r) (Term.num n) =
      .all (.imp (divE D r (Term.num n) (.var 0)) (divEnd D (Term.num n) (.var 0))) := by
  simp [specAll, divClose, divE, divEnd, Formula.instantiate, Formula.subst, Formula.bind,
    Term.bind, Formula.substVar]

theorem spec_divClose' (D r n q : ℕ) :
    specAll (.all (.imp (divE D r (Term.num n) (.var 0)) (divEnd D (Term.num n) (.var 0))))
      (Term.num q) =
      .imp (divE D r (Term.num n) (Term.num q)) (divEnd D (Term.num n) (Term.num q)) := by
  simp [specAll, divE, divEnd, Formula.instantiate, Formula.subst, Formula.bind, Term.bind,
    Formula.substVar]

/-! ## The rules used -/

theorem divStart_mem (D : ℕ) : divStart D ∈ divRules D := List.mem_cons_self

theorem divStep1_mem {D r : ℕ} {b : Bool} (hr : r < D) (h : (2 * r + b.toNat) / D = 0) :
    divStep1 D r b ∈ divRules D :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr,
    List.mem_append_left _ (List.mem_filterMap.2 ⟨b, by cases b <;> simp, by simp [h]⟩)⟩)

theorem divStep2_mem {D r : ℕ} (b : Bool) (hr : r < D) : divStep2 D r b ∈ divRules D :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr,
    List.mem_append_right _ (by cases b <;> simp)⟩)

theorem divClose_mem {D r : ℕ} (hr : r < D) : divClose D r ∈ divRules D :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr,
    List.mem_append_right _ (by simp)⟩)

/-! ## The arithmetic of a step -/

/-- The step from `p = D q + r` to `N = 2p + b`, with `s = 2r + b`: `N mod D = s mod D` and
`⌊N/D⌋ = 2q + ⌊s/D⌋` with `⌊s/D⌋ ≤ 1`. -/
theorem div_step {D N p q r : ℕ} {b : Bool} (hD : 1 ≤ D) (hN : N = 2 * p + b.toNat)
    (hpq : D * q + r = p) (hr : r < D) :
    N % D = (2 * r + b.toNat) % D ∧ N / D = 2 * q + (2 * r + b.toNat) / D ∧
      (2 * r + b.toNat) / D ≤ 1 := by
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  have h1 : N = D * (2 * q) + (2 * r + b.toNat) := by
    have : D * (2 * q) = 2 * (D * q) := by ring
    omega
  refine ⟨by rw [h1, Nat.mul_add_mod], by rw [h1, Nat.mul_add_div (by omega)], ?_⟩
  have : 2 * r + b.toNat < 2 * D := by omega
  have := (Nat.div_lt_iff_lt_mul (by omega)).2 this
  omega

/-! ## Correctness -/

variable {vf : Formula} {gs : List Formula}

/-- The prefix chain certifies `E_{n mod D}(n̄, ⌊n/D⌋‾)`. -/
theorem decode_divPrefix {D : ℕ} {base : Formula → Bytes} (hD : 1 ≤ D)
    (hbase : ∀ F ∈ divRules D, decode (base F) vf gs false = some F) (n : ℕ) :
    decode (divPrefix base D n) vf gs false =
      some (divE D (n % D) (Term.num n) (Term.num (n / D))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [divPrefix]
    simpa [divStart, num_zero] using hbase _ (divStart_mem D)
  have ihp := ih ((n + 1) / 2) (by omega)
  rw [divPrefix]
  dsimp only
  generalize hp : (n + 1) / 2 = p at ihp ⊢
  generalize hb : decide ((n + 1) % 2 = 1) = b
  have hN : n + 1 = 2 * p + b.toNat := by
    cases b <;> simp at hb <;> simp <;> omega
  have hpq : D * (p / D) + p % D = p := Nat.div_add_mod p D
  have hrD : p % D < D := Nat.mod_lt _ (by omega)
  obtain ⟨hm, hd, hj1⟩ := div_step hD hN hpq hrD
  have hnum : Term.num (n + 1) = bitA b (Term.num p) := by
    rw [← num_bit p b (by omega), ← hN]
  split_ifs with hc
  · -- the quotient prefix stays zero: `divStep1`
    rw [spec_divStep1]
    have hF : (Formula.imp (divE D (p % D) (Term.num p) .zero)
        (divE D ((2 * (p % D) + b.toNat) % D) (bitA b (Term.num p)) .zero)).scope = 0 := by
      simp [Formula.scope, Term.scope]
    have hch := decode_specWord (vf := vf) (gs := gs) hF (by simp [Formula.noParam, Term.noParam])
      (Term.ground_num p) (hbase _ (divStep1_mem hrD hc.2)) (spec_divStep1 D (p % D) p b)
    have hq0 : (n + 1) / D = 0 := by omega
    refine decode_mpWord (H := divE D (p % D) (Term.num p) (Term.num (p / D)))
      (by simp) (by simp) (hch.trans ?_) ihp
    rw [hc.1, hq0, hm, hnum, num_zero]
  · -- the general step: `divStep2`
    rw [spec_divStep2, spec_divStep2']
    have hj : ((2 * (p % D) + b.toNat) / D == 1).toNat = (2 * (p % D) + b.toNat) / D := by
      generalize (2 * (p % D) + b.toNat) / D = x at hj1 ⊢
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> rfl
    have hR : (Formula.all (.imp (divE D (p % D) (Term.num p) (.var 0))
        (divE D ((2 * (p % D) + b.toNat) % D) (bitA b (Term.num p))
          (bitA ((2 * (p % D) + b.toNat) / D == 1) (.var 0))))).scope = 0 := by
      simp [Formula.scope, Term.scope]
    have h1 := decode_specWord (vf := vf) (gs := gs) hR
      (by simp [Formula.noParam, Term.noParam]) (Term.ground_num p)
      (hbase _ (divStep2_mem b hrD)) (spec_divStep2 D (p % D) p b)
    have h2 := decode_specWord (vf := vf) (gs := gs) (t := Term.num (p / D))
      (by simp [Formula.scope]) (by simp [Formula.noParam])
      (Term.ground_num _) h1 (spec_divStep2' D (p % D) _ p (p / D) b _)
    refine decode_mpWord (H := divE D (p % D) (Term.num p) (Term.num (p / D)))
      (by simp) (by simp) (h2.trans ?_) ihp
    have hpos : 0 < 2 * (p / D) + ((2 * (p % D) + b.toNat) / D == 1).toNat := by
      rw [hj]
      rcases not_and_or.1 hc with h | h <;> omega
    have hq : Term.num ((n + 1) / D) =
        bitA ((2 * (p % D) + b.toNat) / D == 1) (Term.num (p / D)) := by
      rw [← num_bit _ _ hpos, hj, hd]
    rw [hm, hnum, hq]

/-- The division proof certifies `⌊n/D⌋‾ = quot(n̄, D̄)`. -/
theorem decode_divProof {D : ℕ} {base : Formula → Bytes} (hD : 1 ≤ D)
    (hbase : ∀ F ∈ divRules D, decode (base F) vf gs false = some F) (n : ℕ) :
    decode (divProof base D n) vf gs false =
      some (divEnd D (Term.num n) (Term.num (n / D))) := by
  unfold divProof
  dsimp only
  rw [spec_divClose, spec_divClose']
  have hrD : n % D < D := Nat.mod_lt _ (by omega)
  have h1 := decode_specWord (vf := vf) (gs := gs) (t := Term.num n)
    (by simp [Formula.scope, Term.scope]) (by simp [Formula.noParam, Term.noParam])
    (Term.ground_num n) (hbase _ (divClose_mem hrD)) (spec_divClose D (n % D) n)
  have h2 := decode_specWord (vf := vf) (gs := gs) (t := Term.num (n / D))
    (by simp [Formula.scope]) (by simp [Formula.noParam])
    (Term.ground_num _) h1 (spec_divClose' D (n % D) n (n / D))
  exact decode_mpWord (by simp) (by simp) h2
    (decode_divPrefix hD hbase n)

/-! ## Length -/

theorem length_mpWord (F : Formula) (u v : Bytes) :
    (mpWord F u v).length = 1 + (2 * F.encode.length + 1) + u.length + v.length := by
  simp [mpWord]
  omega

theorem length_specWord (F : Formula) (t : Term) (u : Bytes) :
    (specWord F t u).length =
      1 + (2 * F.encode.length + 1) + (2 * t.encode.length + 1) + u.length := by
  simp [specWord]
  omega

theorem len_zero : Term.zero.encode.length = 1 := by simp [Term.encode]

theorem len_var0 : (Term.var 0).encode.length = 3 := by
  simp only [Term.encode, List.length_append]
  rw [Term.binary]
  simp

theorem len_bitA (b : Bool) (t : Term) : (bitA b t).encode.length ≤ t.encode.length + 7 := by
  cases b <;> simp [bitA, Term.encode, Term.two]

theorem len_divE (D r : ℕ) (p v : Term) : (divE D r p v).encode.length =
    p.encode.length + v.encode.length + (Term.num D).encode.length +
      (Term.num r).encode.length + 3 := by
  simp [divE, Formula.encode, Term.encode]
  omega

theorem len_divEnd (D : ℕ) (p v : Term) : (divEnd D p v).encode.length =
    p.encode.length + v.encode.length + (Term.num D).encode.length + 2 := by
  simp [divEnd, Formula.encode, Term.encode]
  omega

theorem ell_mono {a b : ℕ} (h : a ≤ b) : ell a ≤ ell b := by
  unfold ell
  exact max_le_max le_rfl (Nat.size_le_size h)

theorem num_len_le {x N : ℕ} (h : x ≤ N) : (Term.num x).encode.length ≤ 7 * ell N + 1 :=
  le_trans (num_encode_le_ell x) (by have := ell_mono h; omega)

theorem size_half_succ (n : ℕ) : Nat.size ((n + 1) / 2) + 1 = Nat.size (n + 1) := by
  have h := Nat.size_bit (b := Nat.bodd (n + 1)) (n := Nat.div2 (n + 1))
    (by rw [Nat.bit_bodd_div2]; omega)
  rw [Nat.bit_bodd_div2, Nat.div2_val] at h
  omega

/-- Each step of the prefix chain costs `O(1 + ℓ(N))` bytes. -/
theorem length_divPrefix_step {D : ℕ} {base : Formula → Bytes} (hD : 1 ≤ D) {B : ℕ}
    (hB : ∀ F ∈ divRules D, (base F).length ≤ B) (n : ℕ) :
    (divPrefix base D (n + 1)).length ≤ (divPrefix base D ((n + 1) / 2)).length +
      (200 + 50 * (7 * ell D + 1) + B) + 50 * (7 * ell (n + 1) + 1) := by
  rw [divPrefix]
  dsimp only
  generalize hp : (n + 1) / 2 = p
  have hpN : p ≤ n + 1 := by omega
  generalize hb : decide ((n + 1) % 2 = 1) = b
  have hrD : p % D < D := Nat.mod_lt _ (by omega)
  have hnN := num_len_le (le_refl (n + 1))
  have hnp := num_len_le hpN
  have hnq := num_len_le (show p / D ≤ n + 1 from (Nat.div_le_self p D).trans hpN)
  have hnND := num_len_le (Nat.div_le_self (n + 1) D)
  have hnD := num_len_le (le_refl D)
  have hnr := num_len_le hrD.le
  have hns := num_len_le (Nat.mod_lt (2 * (p % D) + b.toNat) (show 0 < D by omega)).le
  have hnm := num_len_le (Nat.mod_lt (n + 1) (show 0 < D by omega)).le
  have hbp := len_bitA b (Term.num p)
  split_ifs with hc
  · rw [spec_divStep1]
    have hbase := hB _ (divStep1_mem hrD hc.2)
    simp only [length_mpWord, length_specWord, Formula.encode, List.length_append, len_divE,
      len_zero]
    simp only [List.length_cons, List.length_nil] at *
    omega
  · rw [spec_divStep2, spec_divStep2']
    have hbase := hB _ (divStep2_mem b hrD)
    have hbq := len_bitA ((2 * (p % D) + b.toNat) / D == 1) (Term.num (p / D))
    have hbv := len_bitA ((2 * (p % D) + b.toNat) / D == 1) (Term.var 0)
    simp only [length_mpWord, length_specWord, Formula.encode, List.length_append, len_divE,
      len_var0] at hbv ⊢
    simp only [List.length_cons, List.length_nil] at *
    omega

/-- The closing step costs `O(1 + ℓ(n))` bytes. -/
theorem length_divProof_close {D : ℕ} {base : Formula → Bytes} (hD : 1 ≤ D) {B : ℕ}
    (hB : ∀ F ∈ divRules D, (base F).length ≤ B) (n : ℕ) :
    (divProof base D n).length ≤ (divPrefix base D n).length +
      (200 + 50 * (7 * ell D + 1) + B) + 50 * (7 * ell n + 1) := by
  unfold divProof
  dsimp only
  rw [spec_divClose, spec_divClose']
  have hrD : n % D < D := Nat.mod_lt _ (by omega)
  have hbase := hB _ (divClose_mem hrD)
  have hnn := num_len_le (le_refl n)
  have hnq := num_len_le (Nat.div_le_self n D)
  have hnD := num_len_le (le_refl D)
  have hnr := num_len_le hrD.le
  simp only [length_mpWord, length_specWord, Formula.encode, List.length_append, len_divE,
    len_divEnd, len_var0]
  simp only [List.length_cons, List.length_nil] at *
  omega

/-- The prefix chain has `O((1 + ℓ(n)) (size n + 1))` bytes. -/
theorem length_divPrefix {D : ℕ} {base : Formula → Bytes} (hD : 1 ≤ D) {B : ℕ}
    (hB : ∀ F ∈ divRules D, (base F).length ≤ B) (n : ℕ) :
    (divPrefix base D n).length ≤
      (650 + 350 * ell D + B) * (1 + ell n) * (Nat.size n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [divPrefix, show ell 0 = 1 by simp [ell], Nat.size_zero]
    have := hB _ (divStart_mem D)
    ring_nf
    omega
  have hstep := length_divPrefix_step hD hB n
  have ihp := ih ((n + 1) / 2) (by omega)
  have hs := size_half_succ n
  have hl : ell ((n + 1) / 2) ≤ ell (n + 1) := ell_mono (by omega)
  have hL : 1 ≤ ell (n + 1) := le_max_left _ _
  generalize hc : 650 + 350 * ell D + B = c at ihp ⊢
  have h1 : c * (1 + ell ((n + 1) / 2)) * (Nat.size ((n + 1) / 2) + 1) ≤
      c * (1 + ell (n + 1)) * (Nat.size ((n + 1) / 2) + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h400 : 400 * ell (n + 1) ≤ c * ell (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have e1 : c * (1 + ell (n + 1)) = c + c * ell (n + 1) := by ring
  have e2 : c * (1 + ell (n + 1)) * (Nat.size ((n + 1) / 2) + 1 + 1) =
      c * (1 + ell (n + 1)) * (Nat.size ((n + 1) / 2) + 1) + c * (1 + ell (n + 1)) := by ring
  rw [← hs, e2]
  omega

/-- **The literal division proof printer** (Appendix C, `division.py`): `divProof base D n`
certifies `⌊n/D⌋‾ = quot(n̄, D̄)` with `O((1 + ℓ(n))²)` bytes. -/
@[headline] theorem divisionPrinter : DivisionPrinter := by
  intro vf gs D base hD hbase
  have hB : ∀ F ∈ divRules D, (base F).length ≤ ((divRules D).map fun F => (base F).length).sum :=
    fun F hF => List.le_sum_of_mem (List.mem_map_of_mem hF)
  refine ⟨2 * (650 + 350 * ell D + ((divRules D).map fun F => (base F).length).sum),
    fun n => ⟨decode_divProof hD hbase n, ?_⟩⟩
  have h1 := length_divProof_close hD hB n
  have h2 := length_divPrefix hD hB n
  have hS : Nat.size n ≤ ell n := le_max_right _ _
  generalize ((divRules D).map fun F => (base F).length).sum = B at h1 h2 ⊢
  generalize hc : 650 + 350 * ell D + B = c at h2 ⊢
  have h400 : 400 * ell n ≤ c * ell n := Nat.mul_le_mul_right _ (by omega)
  have h3 : c * (1 + ell n) * (Nat.size n + 1) ≤ c * (1 + ell n) * (2 * ell n + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : 2 * c * (1 + ell n) ^ 2 = c * (1 + ell n) * (2 * ell n + 1) + c + c * ell n := by
    ring
  omega

end PriorityGames.Lob

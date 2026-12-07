import PriorityGames.Lob.Length
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The polynomial tail estimate (M16, Appendix C)

`polynomialTail`: `h u ℓ(k)^t ≤ k` once `k ≥ 2^M` with `M = max{2(t+1), h u 2^{2t+1} (t+1)!}`.
As in the manuscript, for `2^n ≤ k < 2^{n+1}` and `n ≥ M`,
`k ≥ 2^n ≥ C(n, t+1) ≥ (n/2)^{t+1}/(t+1)! ≥ h u (2n)^t ≥ h u ℓ(k)^t`; in integers,
`n^{t+1} ≤ 2^{t+1} (n - t)^{t+1} ≤ 2^{t+1} n^{\underline{t+1}} = 2^{t+1} (t+1)! C(n, t+1)`.

`comparedThresholds`: beyond the cutoff of a compared scheme its cost at the input grade
`⌊k/D⌋` fits the output grade `⌊k/D'⌋`, since `n D' ≤ D - 1` and the polynomial part fits
`⌊k/(D D')⌋`.
-/

namespace PriorityGames.Lob

open PriorityGames.Claims PriorityGames.Abstract

/-- `h u (n+1)^t ≤ 2^n` for `n ≥ M`. -/
theorem poly_le_two_pow {h u t n : ℕ} (hn : polyM h u t ≤ n) : h * u * (n + 1) ^ t ≤ 2 ^ n := by
  simp only [polyM, max_le_iff] at hn
  obtain ⟨h1, h2⟩ := hn
  have hd : (n - t) ^ (t + 1) ≤ n.descFactorial (t + 1) := by
    have := Nat.pow_sub_le_descFactorial n (t + 1)
    rwa [show n + 1 - (t + 1) = n - t by omega] at this
  have hc : n.descFactorial (t + 1) ≤ (t + 1).factorial * 2 ^ n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow n (t + 1))
  have hpow : n ^ (t + 1) ≤ 2 ^ (t + 1) * (n - t) ^ (t + 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hA : h * u * 2 ^ (2 * t + 1) * (t + 1).factorial * n ^ t ≤ n ^ (t + 1) :=
    calc h * u * 2 ^ (2 * t + 1) * (t + 1).factorial * n ^ t ≤ n * n ^ t :=
          Nat.mul_le_mul_right _ h2
      _ = n ^ (t + 1) := by ring
  have hB : (n + 1) ^ t ≤ 2 ^ t * n ^ t := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have key : h * u * (2 ^ t * n ^ t) * (2 ^ (t + 1) * (t + 1).factorial) ≤
      2 ^ n * (2 ^ (t + 1) * (t + 1).factorial) :=
    calc h * u * (2 ^ t * n ^ t) * (2 ^ (t + 1) * (t + 1).factorial)
        = h * u * 2 ^ (2 * t + 1) * (t + 1).factorial * n ^ t := by ring
      _ ≤ n ^ (t + 1) := hA
      _ ≤ 2 ^ (t + 1) * (n - t) ^ (t + 1) := hpow
      _ ≤ 2 ^ (t + 1) * ((t + 1).factorial * 2 ^ n) := Nat.mul_le_mul_left _ (hd.trans hc)
      _ = 2 ^ n * (2 ^ (t + 1) * (t + 1).factorial) := by ring
  have hpos : 0 < 2 ^ (t + 1) * (t + 1).factorial := by positivity
  calc h * u * (n + 1) ^ t ≤ h * u * (2 ^ t * n ^ t) := Nat.mul_le_mul_left _ hB
    _ ≤ 2 ^ n := Nat.le_of_mul_le_mul_right key hpos

/-- **The polynomial tail estimate** (Appendix C). -/
@[headline] theorem polynomialTail : PolynomialTail := by
  intro h u t k hk
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  obtain ⟨hpow, hell⟩ := two_pow_ell_le hk0
  have hM : polyM h u t < ell k := by
    have := lt_two_pow_ell k
    by_contra hc
    have : 2 ^ ell k ≤ 2 ^ polyM h u t := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := poly_le_two_pow (h := h) (u := u) (t := t) (n := ell k - 1) (by omega)
  rw [show ell k - 1 + 1 = ell k by omega] at this
  omega

/-- **The cutoffs of compared schemes.** -/
@[headline] theorem comparedThresholds : ComparedThresholds := by
  intro S T D D' k hD hD' hn hk
  simp only [CScheme.cutoff, max_lt_iff] at hk
  obtain ⟨-, hk⟩ := hk
  set c := T.cost S with hc
  set u := max 1 (c.a + c.b + c.q) with hu
  have hl1 : 1 ≤ ell k := le_max_left _ _
  have hP : c.a + c.b * ell k + c.q * ell k ^ 2 ≤ u * ell k ^ 2 := by
    have h1 : 1 ≤ ell k ^ 2 := Nat.one_le_pow _ _ hl1
    have h2 : ell k ≤ ell k ^ 2 := by nlinarith
    have : c.a + c.b + c.q ≤ u := le_max_right _ _
    nlinarith
  simp only [CCost.bound]
  split_ifs at hk with h0
  · have hT := polynomialTail D' u 2 k hk.le
    rw [h0, zero_mul, zero_add, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  · have hT := polynomialTail (D * D') u 2 k hk.le
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : (c.a + c.b * ell k + c.q * ell k ^ 2) * D' ≤ k / D := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (c.a + c.b * ell k + c.q * ell k ^ 2) * D' * D
          ≤ u * ell k ^ 2 * D' * D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP)
        _ = D * D' * u * ell k ^ 2 := by ring
        _ ≤ k := hT
    have h2 : c.n * D' ≤ D - 1 := by omega
    have h3 : D * (k / D) ≤ k := Nat.mul_div_le k D
    have h4 : c.n * (k / D) * D' ≤ (D - 1) * (k / D) :=
      calc c.n * (k / D) * D' = (c.n * D') * (k / D) := by ring
        _ ≤ (D - 1) * (k / D) := Nat.mul_le_mul_right _ h2
    have h5 : (D - 1) * (k / D) + k / D = D * (k / D) := by
      obtain ⟨D, rfl⟩ : ∃ D₀, D = D₀ + 1 := ⟨D - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    nlinarith

end PriorityGames.Lob

import Capacity.KernelSeries

/-! Summing unconditional concatenation errors over all late jump times.
The bound is independent of the terminal time. -/

noncomputable section
namespace Capacity

theorem exp_log_square_le_square_tail {c x y : ℝ}
    (hc : 0 < c) (hx : 1 ≤ x) (hxy : x ≤ y) (hcut : 4 ≤ c * Real.log x) :
    Real.exp (-c * Real.log y ^ 2) ≤
      Real.exp (-(c / 2) * Real.log x ^ 2) * y ^ (-2 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hly := Real.log_le_log hx0 hxy
  have hly0 : 0 ≤ Real.log y := hlx.trans hly
  have hcy : 4 ≤ c * Real.log y := hcut.trans (mul_le_mul_of_nonneg_left hly hc.le)
  have hsq := pow_le_pow_left₀ hlx hly 2
  have he : -c * Real.log y ^ 2 ≤ -(c / 2) * Real.log x ^ 2 + Real.log y * (-2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le,
      mul_le_mul_of_nonneg_right hcy hly0]
  rw [Real.rpow_def_of_pos hy0, ← Real.exp_add]
  exact Real.exp_le_exp.mpr he

theorem log_square_jump_tail_sum {c : ℝ} (hc : 0 < c) {K : ℕ}
    (hK : 2 ≤ K) (hcut : 4 ≤ c * Real.log (K : ℝ)) (M : ℕ) :
    (∑ j ∈ Finset.range M, Real.exp (-c * Real.log ((K + j : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-(c / 2) * Real.log (K : ℝ) ^ 2) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hsum : (∑ j ∈ Finset.range M, ((K + j : ℕ) : ℝ) ^ (-2 : ℝ)) ≤ 1 := by
    have h := rpow_tail_sum_le (α := (2 : ℝ)) (by norm_num)
      (N := K - 1) (by omega) M
    have he (j : ℕ) : j + (K - 1) + 1 = K + j := by omega
    simp only [he] at h
    simp only [show (1 : ℝ) - 2 = -1 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
    have hKm : (1 : ℝ) ≤ (K - 1 : ℕ) := by exact_mod_cast (show 1 ≤ K - 1 by omega)
    apply h.trans
    simpa only [Real.rpow_neg_one, one_div, inv_one] using
      (one_div_le_one_div_of_le zero_lt_one hKm)
  calc
    _ ≤ ∑ j ∈ Finset.range M,
        Real.exp (-(c / 2) * Real.log (K : ℝ) ^ 2) * ((K + j : ℕ) : ℝ) ^ (-2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply exp_log_square_le_square_tail hc hKr
      · exact_mod_cast (Nat.le_add_right K j)
      · exact hcut
    _ = Real.exp (-(c / 2) * Real.log (K : ℝ) ^ 2) *
        ∑ j ∈ Finset.range M, ((K + j : ℕ) : ℝ) ^ (-2 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end Capacity

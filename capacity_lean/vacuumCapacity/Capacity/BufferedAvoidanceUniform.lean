import Capacity.BufferedAvoidance

/-! Uniform absorption of the explicit covering constant on r >= exp(d^2).
The earlier cutoff r^(3/2) still leaves a decaying H1 error in large dimension. -/

noncomputable section
namespace Capacity

def earlierAvoidanceExponent (d : ℕ) : ℝ :=
  (d : ℝ) / 2 + 1 / 2 + (3 / 2 : ℝ) * (1 - avoidanceExponent d)

theorem bufferedAvoidanceConstant_le_exp_dim_sq {d : ℕ} (hd : 1000 ≤ d) :
    bufferedAvoidanceConstant d ≤ Real.exp ((d : ℝ) ^ 2) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hi : 1 / (100 * (d : ℝ)) ≤ (1 / 100 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hαlo : 1 ≤ avoidanceExponent d - 1 := by unfold avoidanceExponent; linarith
  have hαhi : avoidanceExponent d - 1 ≤ (d : ℝ) := by
    unfold avoidanceExponent
    have : 0 ≤ 1 / (100 * (d : ℝ)) := by positivity
    linarith
  have hD : 0 ≤ thickeningKernelConstant d := by unfold thickeningKernelConstant; positivity
  have hsqrt : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_self_iff.mpr (Or.inr hd1)
  have hkernel : thickeningKernelConstant d ≤ (7 * (d : ℝ)) ^ d := by
    unfold thickeningKernelConstant
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hquarter : (1 / 4 : ℝ) ^ (1 - avoidanceExponent d) ≤ (4 : ℝ) ^ d := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    simpa only [neg_sub, Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hαhi
  have height : (8 : ℝ) ^ ((d : ℝ) / 2) ≤ (8 : ℝ) ^ d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hbase : 672 * (d : ℝ) ≤ Real.exp (d : ℝ) := by
    have he := Real.pow_div_factorial_le_exp (d : ℝ) (by positivity) 3
    norm_num at he
    have hsq : (4032 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (d : ℝ) by positivity)]
  calc
    _ ≤ (3 : ℝ) ^ d * (thickeningKernelConstant d * (8 : ℝ) ^ ((d : ℝ) / 2) *
        (1 / 4 : ℝ) ^ (1 - avoidanceExponent d)) := by
      unfold bufferedAvoidanceConstant avoidanceScaleConstant
      exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hαlo) (by positivity)
    _ ≤ (3 : ℝ) ^ d * ((7 * (d : ℝ)) ^ d * (8 : ℝ) ^ d * (4 : ℝ) ^ d) := by
      gcongr
    _ = (672 * (d : ℝ)) ^ d := by simp only [← mul_pow]; congr 1; ring
    _ ≤ (Real.exp (d : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem earlierAvoidanceExponent_add_one_le {d : ℕ} (hd : 1000 ≤ d) :
    earlierAvoidanceExponent d + 1 ≤ -(d : ℝ) / 8 := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hi : 1 / (100 * (d : ℝ)) ≤ (1 / 100 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold earlierAvoidanceExponent avoidanceExponent
  linarith

theorem Parameters.earlier_avoidance_uniform_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    bufferedAvoidanceConstant d * p.r ^ earlierAvoidanceExponent d ≤ p.r ^ (-(d : ℝ) / 8) := by
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  calc
    _ ≤ p.r * p.r ^ earlierAvoidanceExponent d :=
      mul_le_mul_of_nonneg_right ((bufferedAvoidanceConstant_le_exp_dim_sq hd).trans hp.2.2.1)
        (Real.rpow_nonneg hr.le _)
    _ = p.r ^ (earlierAvoidanceExponent d + 1) := by rw [Real.rpow_add hr, Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr1 (earlierAvoidanceExponent_add_one_le hd)

theorem Parameters.buffered_avoidance_uniform_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d ≤ p.r ^ (-(d : ℝ) / 8) := by
  have hα := avoidanceExponent_gt_one hp.1
  have hpow : bufferedAvoidanceExponent d ≤ earlierAvoidanceExponent d := by
    have he : bufferedAvoidanceExponent d =
        (d : ℝ) / 2 + 1 / 2 + 2 * (1 - avoidanceExponent d) := by
      unfold bufferedAvoidanceExponent avoidanceScaleExponent avoidanceExponent
      ring
    rw [he]
    unfold earlierAvoidanceExponent
    linarith
  have hD : 0 ≤ bufferedAvoidanceConstant d := by
    unfold bufferedAvoidanceConstant avoidanceScaleConstant thickeningKernelConstant
    positivity
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (p.admissible_scale_bounds hp).1 hpow) hD).trans (p.earlier_avoidance_uniform_bound hp hd)

end Capacity

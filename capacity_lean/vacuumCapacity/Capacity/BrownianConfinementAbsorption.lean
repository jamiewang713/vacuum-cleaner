import Capacity.BrownianConfinementLower
import Capacity.BufferedExitStrongScale

/-! Numerical comparison of the proved Brownian confinement cost with
the robust-exit error and count. This does not assert the still-unproved
local-ball avoidance and access part of the macroscopic route. -/

noncomputable section
namespace Capacity

theorem brownian_confinement_dominates_exit_error
    {d : ℕ} {C : ℝ} (hd : 1 ≤ d) (hC : C + 6 ≤ (d : ℝ)) :
    3 * Real.exp (-(d : ℝ) ^ 3) ≤ Real.exp (-C * (d : ℝ) ^ 2) / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hpow : -(d : ℝ) ^ 3 ≤ -C * (d : ℝ) ^ 2 - 6 := by
    nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (d : ℝ))]
  have he : 6 ≤ Real.exp (6 : ℝ) := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have hinv : Real.exp (-(6 : ℝ)) ≤ 1 / 6 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  calc
    _ ≤ 3 * Real.exp (-C * (d : ℝ) ^ 2 - 6) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (by norm_num)
    _ = 3 * Real.exp (-C * (d : ℝ) ^ 2) * Real.exp (-(6 : ℝ)) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 3 * Real.exp (-C * (d : ℝ) ^ 2) * (1 / 6) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

theorem Parameters.bufferedExitCount_absorbs_confinement
    {d : ℕ} (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ)))
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) {C : ℝ}
    (hC : 4 * (C + 2) ≤ (d : ℝ) ^ 2) :
    1 ≤ (p.bufferedExitCount : ℝ) * (Real.exp (-C * (d : ℝ) ^ 2) / 2) := by
  have hcount := p.bufferedExitCount_ge_exp_dim_sq hp hd ha hscale
    (show 4 * ((C + 1) + 1) ≤ (d : ℝ) ^ 2 by linarith)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hexp : 2 ≤ Real.exp ((d : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp ((d : ℝ) ^ 2)]
  calc
    _ ≤ Real.exp ((d : ℝ) ^ 2) / 2 := by linarith
    _ = Real.exp ((C + 1) * (d : ℝ) ^ 2) * (Real.exp (-C * (d : ℝ) ^ 2) / 2) := by
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

end Capacity

import Paper62.SlabDiffusion
import Paper62.LocalDyadicVariance

/-! A single diffusion coefficient on capacity-test slabs, with prefix costs
on the base slab measured at the observation horizon. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

theorem test_coefficient_replacement {d m n : ℕ} (hd : 0 < d) (n₂ : 2 ≤ n) (nm : n ≤ m)
    {a β γ : ℝ} (ha : a ≤ 1/4) (diff : |β-γ| ≤ 16*(m:ℝ)^(a-1/2))
    {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {F : Z → BrownianTrajectory d}
    (br : StandardBrownianMotion (fun t w => F w t) P) :
    P {w | ∃ j ≤ n, 80000*(n:ℝ)^(0.4:ℝ) <
      ‖(β/Real.sqrt d) • F w j-(γ/Real.sqrt d) • F w j‖} ≤
      ENNReal.ofReal (Real.exp (-(Real.log (2*(n:ℝ)))^2)) := by
  let z := Real.log (2*(n:ℝ))
  have np : 0 < n := by omega
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have logn := Real.log_nonneg n1
  have zlog : z = Real.log 2+Real.log n := Real.log_mul (by norm_num) npos.ne'
  have z₁ : 1 ≤ z := by
    have lo := Real.log_le_log (by norm_num : (0:ℝ)<2) (Nat.cast_le.mpr n₂ : (2:ℝ) ≤ n)
    linarith [Real.log_two_gt_d9]
  have sq : 2 ≤ 4*z^2 := by nlinarith only [z₁,sq_nonneg (z-1)]
  have bound := brownian_slab_max_tail br hd np sq
  have coef := diff.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos npos (Nat.cast_le.mpr nm) (by linarith : a-1/2 ≤ 0)) (by norm_num : (0:ℝ) ≤ 16))
  have root : Real.sqrt (n*(4*z^2)) = Real.sqrt n*(2*z) := by
    rw [Real.sqrt_mul npos.le,show 4*z^2=(2*z)^2 by ring,Real.sqrt_sq (by linarith)]
  have logbound : z ≤ 11*(n:ℝ)^(0.1:ℝ) := by
    have pow : (1:ℝ) ≤ (n:ℝ)^(0.1:ℝ) := Real.one_le_rpow n1 (by norm_num)
    rw [Real.rpow_def_of_pos npos] at pow ⊢
    linarith only [zlog,Real.log_two_lt_d9,pow,Real.add_one_le_exp (Real.log n*0.1)]
  have spatial : (16*(n:ℝ)^(a-1/2))*(Real.exp 1*(64*Real.sqrt (n*(4*z^2)))) ≤ 80000*(n:ℝ)^(0.4:ℝ) := by
    rw [root,Real.sqrt_eq_rpow]
    calc
      _ = 2048*Real.exp 1*((n:ℝ)^(a-1/2)*(n:ℝ)^(1/2:ℝ))*z := by ring
      _ = 2048*Real.exp 1*(n:ℝ)^a*z := by rw [← Real.rpow_add npos,sub_add_cancel]
      _ ≤ 2048*3*(n:ℝ)^a*(11*(n:ℝ)^(0.1:ℝ)) := by
        gcongr; linarith [Real.exp_one_lt_d9]
      _ = 67584*((n:ℝ)^a*(n:ℝ)^(0.1:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add npos]
        exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)) (by positivity) (by norm_num)
  apply (measure_mono ?_).trans (bound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  · rintro w ⟨j,hj,far⟩
    refine ⟨j,hj,?_⟩
    by_contra! small
    have eq : (β/Real.sqrt d) • F w j-(γ/Real.sqrt d) • F w j =
        (β-γ) • ((Real.sqrt d)⁻¹ • F w j) := by rw [← sub_smul,smul_smul,← sub_div,div_eq_mul_inv]
    rw [eq,norm_smul,Real.norm_eq_abs] at far
    exact far.not_ge ((mul_le_mul coef small (norm_nonneg _) (by positivity)).trans spatial)
  · change -(4*z^2) ≤ -z^2
    nlinarith only [sq_nonneg z]

end Capacity.Paper62

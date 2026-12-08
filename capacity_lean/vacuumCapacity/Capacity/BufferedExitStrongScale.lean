import Capacity.BufferedExitCount
import Capacity.LocalPlacementStrongScale

/-! Explicit strong-scale estimates for the common buffered-exit event
and its number of distinct indices. The macroscopic route is not assumed. -/

noncomputable section
open MeasureTheory Set
namespace Capacity.Parameters
universe u

theorem sqrt_jump_polynomial_term_le_exp_neg_dim_cube {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) {Cb Cc varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc) (hv : 0 ≤ varianceHi) (hC : 0 ≤ C)
    (hdM : PlacementBudget d Cb Cc varianceHi C) :
    16 * varianceHi * (d : ℝ) * p.L ^ (-2 / 3 : ℝ) ≤ Real.exp (-(d : ℝ) ^ 3) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hlr := Real.log_le_log (Real.exp_pos _) hscale
  rw [Real.log_exp] at hlr
  have hlogL : (d : ℝ) ^ 4 / 2 ≤ Real.log p.L := by
    rw [L, Real.log_rpow hr]
    have h := mul_le_mul_of_nonneg_left hlr (show 0 ≤ 1 / (2 * (d : ℝ)) by positivity)
    have he : 1 / (2 * (d : ℝ)) * (d : ℝ) ^ 5 = (d : ℝ) ^ 4 / 2 := by field_simp
    rwa [he] at h
  have hd13 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 3 by decide)
  have hcoef : 16 * varianceHi * (d : ℝ) ≤ Real.exp (d : ℝ) := by
    have he := Real.pow_div_factorial_le_exp (d : ℝ) (by positivity) 4
    norm_num at he
    have hm : 16 * varianceHi ≤ placementCoefficient Cb Cc varianceHi 0 := by
      unfold placementCoefficient
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdM.base (show 0 ≤ (d : ℝ) ^ 3 by positivity)
    have hsmall := mul_le_mul_of_nonneg_left hd13 (show 0 ≤ 16 * varianceHi by positivity)
    have hlarge := mul_le_mul_of_nonneg_right hm (show 0 ≤ (d : ℝ) ^ 3 by positivity)
    nlinarith only [he, hmul, hsmall, hlarge]
  have hdecay : p.L ^ (-2 / 3 : ℝ) ≤ Real.exp (-(d : ℝ) ^ 4 / 3) := by
    rw [Real.rpow_def_of_pos hL]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (d : ℝ) * Real.exp (-(d : ℝ) ^ 4 / 3) :=
      mul_le_mul hcoef hdecay (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) - (d : ℝ) ^ 4 / 3) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ d by linarith)
        (show 0 ≤ (d : ℝ) ^ 3 by positivity)]

theorem bufferedExitError_le_two_exp_neg_dim_cube {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) {Cb cb Cc cc varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc)
    (hv : 0 ≤ varianceHi) (hC : 0 ≤ C)
    (hdb : 288 / cb ≤ (d : ℝ)) (hdc : 288 / cc ≤ (d : ℝ))
    (hdM : PlacementBudget d Cb Cc varianceHi C) :
    p.bufferedExitError Cb cb Cc cc varianceHi C ≤ 2 * Real.exp (-(d : ℝ) ^ 3) := by
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hold := p.localPlacementError_le_exp_neg_dim_cube hp hd hscale
    hCb hcb hCc hcc hv hC hdb hdc hdM
  have hnew := p.sqrt_jump_polynomial_term_le_exp_neg_dim_cube hp hd hscale hCb hCc hv hC hdM
  have hcompare : p.bufferedExitError Cb cb Cc cc varianceHi C ≤
      p.localPlacementError Cb cb Cc cc varianceHi C +
        16 * varianceHi * (d : ℝ) * p.L ^ (-2 / 3 : ℝ) := by
    unfold bufferedExitError localPlacementError sqrtJumpError shortJumpError
    have hnonneg : 0 ≤ 400 * varianceHi * (d : ℝ) ^ 3 * p.L ^ (-5 / 3 : ℝ) := by positivity
    linarith
  linarith

theorem poisson_buffered_exit_control_strong_scale
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    {Cb cb Cc cc varianceLo varianceHi C : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hvHi : 0 ≤ varianceHi)
    (hdb : 288 / cb ≤ (d : ℝ)) (hdc : 288 / cc ≤ (d : ℝ))
    (hdM : PlacementBudget d Cb Cc varianceHi C)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (hC : 0 ≤ C) (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A ∩ Metric.ball p.x (5 * p.r / 4))
    (hA : A ⊆ p.enlargedBall) (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {J : ℕ} (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hJT : (J : ℝ) < p.T) :
    μ.real {ω | greedyPath (config ω).1 start ∉ p.bufferedExitControl A J} ≤
      2 * Real.exp (-(d : ℝ) ^ 3) := by
  have hdim : 48 / cc ≤ (d : ℝ) :=
    (div_le_div_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 288) hcc.le).trans hdc
  exact (p.poisson_buffered_exit_control_failure hProcess hp hd ha hCb hcb.le hCc hcc hvHi
    hdim hBrownian hConcat hC hH1 start A hstart hA hn hJ hJT).trans
      (p.bufferedExitError_le_two_exp_neg_dim_cube hp hd hscale hCb hcb hCc hcc hvHi hC hdb hdc hdM)

theorem bufferedExitCount_ge_exp_dim_sq {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) {M : ℝ}
    (hM : 4 * (M + 1) ≤ (d : ℝ) ^ 2) :
    Real.exp (M * (d : ℝ) ^ 2) ≤ (p.bufferedExitCount : ℝ) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hlr := Real.log_le_log (Real.exp_pos _) hscale
  rw [Real.log_exp] at hlr
  have hlogL : (d : ℝ) ^ 4 / 2 ≤ Real.log p.L := by
    rw [L, Real.log_rpow hr]
    have h := mul_le_mul_of_nonneg_left hlr (show 0 ≤ 1 / (2 * (d : ℝ)) by positivity)
    have he : 1 / (2 * (d : ℝ)) * (d : ℝ) ^ 5 = (d : ℝ) ^ 4 / 2 := by field_simp
    rwa [he] at h
  have hden : 0 < 40 * (d : ℝ) := by positivity
  have hlog : Real.log (40 * (d : ℝ)) ≤ (d : ℝ) ^ 2 := by
    have h := Real.log_le_sub_one_of_pos hden
    nlinarith
  have he : Real.exp (M * (d : ℝ) ^ 2 + Real.log (40 * (d : ℝ))) ≤ Real.sqrt p.L := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ (d : ℝ) ^ 2 by positivity)]
  rw [Real.exp_add, Real.exp_log hden] at he
  exact ((le_div_iff₀ hden).mpr he).trans (p.bufferedExitCount_lower hp hd ha)

end Capacity.Parameters

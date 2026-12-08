import Capacity.JumpComparisonScales
import Capacity.CellGeometry

/-! A quantitative volume lower bound for the fresh first-jump window.
The local-time union of the Poisson void costs is at most 1/r on the
original admissible scales, for d >= 1000. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters

theorem buffer_half_ball_volume_lower {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) :
    p.r ^ (1 / 4 : ℝ) ≤ (volume (ball (0 : Space d) (p.a / 2))).toReal := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have ha0 : 0 < p.a := by rw [ha]; positivity
  have hcube : closedCube (0 : Space d) (Real.sqrt p.L) ⊆ ball 0 (p.a / 2) := by
    intro z hz
    have hsum : (∑ i : Fin d, dist (z i) ((0 : Space d) i) ^ 2) ≤ (d : ℝ) * p.L / 4 := by
      calc
        _ ≤ ∑ _i : Fin d, p.L / 4 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.dist_eq]
          have hi := hz i
          have hs := Real.sq_sqrt hL.le
          have hh := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt p.L / 2) |>.mpr hi
          nlinarith
        _ = _ := by simp; ring
    rw [← PiLp.dist_sq_eq_of_L2] at hsum
    have hscale := p.hundred_dim_cube_le_L hp hd
    have hstrict : 25 * (d : ℝ) ^ 3 < p.L := by
      nlinarith [show 0 < (d : ℝ) ^ 3 by positivity]
    have hs : (d : ℝ) * p.L < p.a ^ 2 := by
      rw [ha, div_pow]
      apply (lt_div_iff₀ (by positivity : 0 < (5 * (d : ℝ)) ^ 2)).mpr
      nlinarith [mul_lt_mul_of_pos_right hstrict hL]
    change dist z 0 < p.a / 2
    nlinarith [dist_nonneg (x := z) (y := (0 : Space d))]
  have hm := measure_mono (μ := volume) hcube
  rw [closedCube_volume _ (Real.sqrt_nonneg _)] at hm
  have hpow : (Real.sqrt p.L) ^ d = p.r ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    unfold L
    rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hpow] at hm
  exact (ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne).mp hm

theorem poisson_jump_void_cost_le_inverse_r {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) :
    (⌊p.r ^ 2 / 2⌋₊ : ℝ) * Real.exp (-(volume (ball (0 : Space d) (p.a / 2))).toReal) ≤
      1 / p.r := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hlog := Real.log_le_log (Real.exp_pos _) hp.2.2.1
  rw [Real.log_exp] at hlog
  have hlog96 : 96 ≤ Real.log p.r := by nlinarith
  have hexp := Real.pow_div_factorial_le_exp (Real.log p.r / 4) (by linarith) 2
  norm_num at hexp
  have hroot : 3 * Real.log p.r ≤ p.r ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hr, mul_one_div]
    nlinarith [mul_nonneg (show 0 ≤ Real.log p.r by linarith)
      (show 0 ≤ Real.log p.r - 96 by linarith)]
  have hvol := p.buffer_half_ball_volume_lower hp hd ha
  have htail : Real.exp (-(volume (ball (0 : Space d) (p.a / 2))).toReal) ≤ p.r ^ (-3 : ℝ) := by
    rw [Real.rpow_def_of_pos hr]
    exact Real.exp_le_exp.mpr (by linarith)
  have hN : (⌊p.r ^ 2 / 2⌋₊ : ℝ) ≤ p.r ^ 2 :=
    (Nat.floor_le (by positivity)).trans (by nlinarith [sq_nonneg p.r])
  calc
    _ ≤ p.r ^ (2 : ℕ) * p.r ^ (-3 : ℝ) :=
      mul_le_mul hN htail (Real.exp_pos _).le (sq_nonneg _)
    _ = 1 / p.r := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]
      norm_num [Real.rpow_neg_one, one_div]

theorem initial_jump_maximal_term_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (ha : p.a = p.L / (5 * (d : ℝ)))
    {v : ℝ} (hv : 0 ≤ v) :
    16 * v * d * ⌊p.L ^ (1 / 3 : ℝ)⌋₊ / p.a ^ 2 ≤
      400 * v * (d : ℝ) ^ 3 * p.L ^ (-5 / 3 : ℝ) := by
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hd0 : (d : ℝ) ≠ 0 := by have := hp.1; positivity
  calc
    _ ≤ 16 * v * d * p.L ^ (1 / 3 : ℝ) / p.a ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)) (sq_nonneg _)
    _ = 400 * v * (d : ℝ) ^ 3 * (p.L ^ (1 / 3 : ℝ) / p.L ^ (2 : ℕ)) := by
      rw [ha]
      field_simp
      ring
    _ = _ := by
      rw [← Real.rpow_natCast p.L 2, ← Real.rpow_sub hL]
      norm_num

theorem initial_time_log_square_error_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-c * Real.log (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 2) ≤
      Real.exp (-(c / 36) * Real.log p.L ^ 2) := by
  obtain ⟨hK, hlog⟩ := p.jump_initial_time_log_bounds hp hd
  have hL0 := Real.log_nonneg (p.admissible_scale_bounds hp).2.1
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log p.L / 6) hlog 2
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hs hc]

end Capacity.Parameters

import Capacity.SquareRootJumpScales
import Capacity.PoissonAnnularPlacement

/-! Uniform sqrt(L) jump control from the original Poisson count law and
the two explicit comparisons. No conditional comparison or H2 is used. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters
universe u

theorem sqrt_half_ball_volume_lower {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    p.r ^ (1 / 8 : ℝ) ≤ (volume (ball (0 : Space d) (Real.sqrt p.L / 2))).toReal := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hrootSq : (p.L ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt p.L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, Real.sqrt_eq_rpow]
    norm_num
  have hdim : (d : ℝ) < Real.sqrt p.L := by
    have hscale := p.hundred_dim_cube_le_L hp hd
    have hs := Real.sq_sqrt hL.le
    have hn := Real.sqrt_nonneg p.L
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - 1 by linarith) (sq_nonneg (d : ℝ))]
  have hcube : closedCube (0 : Space d) (p.L ^ (1 / 4 : ℝ)) ⊆
      ball 0 (Real.sqrt p.L / 2) := by
    intro z hz
    have hsum : (∑ i : Fin d, dist (z i) ((0 : Space d) i) ^ 2) ≤
        (d : ℝ) * Real.sqrt p.L / 4 := by
      calc
        _ ≤ ∑ _i : Fin d, Real.sqrt p.L / 4 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.dist_eq]
          have hi := hz i
          have hh := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ p.L ^ (1 / 4 : ℝ) / 2) |>.mpr hi
          nlinarith
        _ = _ := by simp; ring
    rw [← PiLp.dist_sq_eq_of_L2] at hsum
    change dist z 0 < Real.sqrt p.L / 2
    have hs := Real.sqrt_pos.mpr hL
    nlinarith [mul_lt_mul_of_pos_right hdim hs,
      dist_nonneg (x := z) (y := (0 : Space d))]
  have hm := measure_mono (μ := volume) hcube
  rw [closedCube_volume _ (by positivity)] at hm
  have hpow : (p.L ^ (1 / 4 : ℝ)) ^ d = p.r ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast]
    unfold L
    rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hpow] at hm
  exact (ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne).mp hm

theorem sqrt_jump_void_cost_le_inverse_r {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    (⌊p.r ^ 2 / 2⌋₊ : ℝ) *
      Real.exp (-(volume (ball (0 : Space d) (Real.sqrt p.L / 2))).toReal) ≤ 1 / p.r := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hlog := Real.log_le_log (Real.exp_pos _) hp.2.2.1
  rw [Real.log_exp] at hlog
  have hlog384 : 384 ≤ Real.log p.r := by nlinarith
  have hexp := Real.pow_div_factorial_le_exp (Real.log p.r / 8) (by linarith) 2
  norm_num at hexp
  have hroot : 3 * Real.log p.r ≤ p.r ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos hr, mul_one_div]
    nlinarith [mul_nonneg (show 0 ≤ Real.log p.r by linarith)
      (show 0 ≤ Real.log p.r - 384 by linarith)]
  have hvol := p.sqrt_half_ball_volume_lower hp hd
  have htail : Real.exp (-(volume (ball (0 : Space d) (Real.sqrt p.L / 2))).toReal) ≤
      p.r ^ (-3 : ℝ) := by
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

def sqrtJumpError {d : ℕ} (p : Parameters d) (Cb cb Cc cc varianceHi : ℝ) : ℝ :=
  16 * varianceHi * (d : ℝ) * p.L ^ (-2 / 3 : ℝ) +
    Cb * Real.exp (-(cb / 36) * Real.log p.L ^ 2) + 1 / p.r +
    Cc * Real.exp (-(cc / 72) * Real.log p.L ^ 2)

theorem poisson_sqrt_jump_local_time
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) {Cb cb Cc cc varianceLo varianceHi : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 ≤ cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc) (hvHi : 0 ≤ varianceHi)
    (hdim : 48 / cc ≤ (d : ℝ))
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (start : Space d) :
    μ.real {ω | ∃ n < ⌊p.r ^ 2 / 2⌋₊, Real.sqrt p.L <
      dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))} ≤
      p.sqrtJumpError Cb cb Cc cc varianceHi := by
  rw [(hProcess.greedyPath_hasLaw start).measureReal_eq (measurableSet_long_jump _ _)]
  obtain ⟨hKN, hNH, _, _⟩ := p.jump_comparison_scale_bounds hp hd ha
  obtain ⟨hK, hlog⟩ := p.jump_initial_time_log_bounds hp hd
  have hKH := (p.early_lastExit_brownian_scale_bounds hp hd ha).2.1
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hlogL : (d : ℝ) / 2 ≤ Real.log p.L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (p.exp_half_dim_le_L hp)
  have hcut : 4 ≤ cc * Real.log (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
    have hdc := (div_le_iff₀ hcc).mp hdim
    nlinarith [mul_le_mul_of_nonneg_left hlog hcc.le,
      mul_le_mul_of_nonneg_left hlogL hcc.le]
  have hlate (n : ℕ) (hn : n < ⌊p.r ^ 2 / 2⌋₊) :
      ((n : ℝ) + (n + 1 : ℕ)) ^ (3 * p.xi) ≤ Real.sqrt p.L / 2 := by
    have hnR : ((n + 1 : ℕ) : ℝ) ≤ (⌊p.r ^ 2 / 2⌋₊ : ℝ) := by exact_mod_cast hn
    have hf := Nat.floor_le (show 0 ≤ p.r ^ 2 / 2 by positivity)
    have hclock : (n : ℝ) + (n + 1 : ℕ) ≤ p.r ^ 2 := by push_cast at hnR ⊢; linarith
    exact (p.local_concatenation_error_le_quarter_sqrt hp hd hclock).trans
      (by linarith [Real.sqrt_nonneg p.L])
  have hraw := poisson_long_jump_before_bound hProcess (by omega) hCb hCc hcc hBrownian hConcat
    hK hKH hKN hNH (Real.sqrt_pos.mpr hL) hcut
    (fun _ hk => p.sqrt_jump_initial_error hp hd hk) hlate start
  have hi : 16 * varianceHi * d * ⌊p.L ^ (1 / 3 : ℝ)⌋₊ / (Real.sqrt p.L) ^ 2 ≤
      16 * varianceHi * d * p.L ^ (-2 / 3 : ℝ) := by
    rw [Real.sq_sqrt hL.le]
    calc
      _ ≤ 16 * varianceHi * d * p.L ^ (1 / 3 : ℝ) / p.L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.floor_le (by positivity)) (by positivity)) hL.le
      _ = _ := by
        have he : p.L ^ (1 / 3 : ℝ) / p.L = p.L ^ (-2 / 3 : ℝ) := by
          simpa only [Real.rpow_one, show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]
            using (Real.rpow_sub hL (1 / 3 : ℝ) 1).symm
        rw [mul_div_assoc, he]
  have hb := mul_le_mul_of_nonneg_left (p.initial_time_log_square_error_bound hp hd hcb) hCb
  have hc := mul_le_mul_of_nonneg_left
    (p.initial_time_log_square_error_bound hp hd (show 0 ≤ cc / 2 by positivity)) hCc
  have hcEq : cc / 2 / 36 = cc / 72 := by ring
  rw [hcEq] at hc
  exact hraw.trans (add_le_add (add_le_add (add_le_add hi hb)
    (p.sqrt_jump_void_cost_le_inverse_r hp hd)) hc)

end Capacity.Parameters

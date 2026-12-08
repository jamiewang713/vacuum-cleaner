import Capacity.AnnularSeedDepth
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Real.Pi.Bounds

/-! A uniform directional-variance lower bound from the Poisson model.
The Gaussian integral improves the earlier cube bound r_0 >= 1/2 to
r_0^2 >= d*log(2)/16 for the unit-volume radius. -/

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal

namespace Capacity

theorem euclidean_gaussian_integrable (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : Space d => Real.exp (-b * ‖y‖ ^ 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have heq (y : Fin d → ℝ) : Real.exp (-b * ‖WithLp.toLp 2 y‖ ^ 2) =
      ∏ i : Fin d, Real.exp (-b * y i ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  simpa only [Function.comp_def, heq, MeasureTheory.MeasureSpace.volume] using
    Integrable.fintype_prod (fun _ : Fin d => integrable_exp_neg_mul_sq hb)

theorem euclidean_gaussian_integral (d : ℕ) (b : ℝ) :
    (∫ y : Space d, Real.exp (-b * ‖y‖ ^ 2)) = Real.sqrt (Real.pi / b) ^ d := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have heq (y : Fin d → ℝ) : Real.exp (-b * ‖WithLp.toLp 2 y‖ ^ 2) =
      ∏ i : Fin d, Real.exp (-b * y i ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  simp only [heq]
  change (∫ x : Fin d → ℝ, ∏ i, Real.exp (-b * x i ^ 2)
    ∂Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) = _
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin d) (x : ℝ) => Real.exp (-b * x ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A dimension-linear squared-radius bound, with an absolute constant. -/
theorem normalized_ball_radius_sq_lower {d : ℕ} {r0 : ℝ}
    (hr0 : 0 < r0) (hv : volume (ball (0 : Space d) r0) = 1) :
    (d : ℝ) * Real.log 2 / 16 ≤ r0 ^ 2 := by
  let B := ball (0 : Space d) r0
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hI : Integrable (B.indicator (fun _ : Space d => Real.exp (-16 * r0 ^ 2))) :=
    (integrableOn_const (μ := (volume : Measure (Space d)))
      (s := B) (C := Real.exp (-16 * r0 ^ 2))
      (by dsimp [B]; exact measure_ball_lt_top.ne)).integrable_indicator hB
  have hpoint (y : Space d) : B.indicator (fun _ => Real.exp (-16 * r0 ^ 2)) y ≤
      Real.exp (-16 * ‖y‖ ^ 2) := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hyn : ‖y‖ < r0 := by simpa [B, mem_ball, dist_zero_right] using hy
      apply Real.exp_le_exp.mpr
      nlinarith [sq_le_sq₀ (norm_nonneg y) hr0.le |>.mpr hyn.le]
    · rw [indicator_of_notMem hy]
      positivity
  have h := integral_mono hI (euclidean_gaussian_integrable d (by norm_num : (0 : ℝ) < 16)) hpoint
  rw [integral_indicator_const _ hB, smul_eq_mul, euclidean_gaussian_integral] at h
  have hBr : volume.real B = 1 := by simp [Measure.real, B, hv]
  rw [hBr, one_mul] at h
  have hs : Real.sqrt (Real.pi / 16) ≤ 1 / 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith [Real.pi_lt_four]
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg (Real.pi / 16)) hs d
  have he : (1 / 2 : ℝ) ^ d = Real.exp (-(d : ℝ) * Real.log 2) := by
    rw [show -(d : ℝ) * Real.log 2 = (d : ℝ) * (-Real.log 2) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [he] at hp
  have hh := Real.exp_le_exp.mp (h.trans hp)
  linarith

theorem UnitPoissonCountLaw.directional_variance_uniform_lower
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1) :
    Real.exp (-1) * Real.log 2 / 16 ≤ poissonDirectionalMoment μ config e 2 := by
  obtain ⟨r0, hr0, hv⟩ := exists_ball_radius_of_volume (by omega : 0 < d) (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv
  have hrad := normalized_ball_radius_sq_lower hr0 hv
  have hmoment := hProcess.firstJump_norm_moment_lower (by omega) hr0 hv (q := 2) hd
  rw [← hProcess.firstJump_directional_second_moment hd he] at hmoment
  have h := mul_le_mul_of_nonneg_left hrad (Real.exp_pos (-1)).le
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hprod : (d : ℝ) * (Real.exp (-1) * Real.log 2 / 16) ≤
      (d : ℝ) * poissonDirectionalMoment μ config e 2 := by nlinarith
  exact (mul_le_mul_iff_right₀ hdR).mp hprod

/-- The volume-d comparison radius is at most sqrt(d), using the unit-cube
comparison and d <= 2^d. -/
theorem comparison_ball_radius_sq_le {d : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d) : ρ ^ 2 ≤ d := by
  obtain ⟨r0, hr0, hv0⟩ := exists_ball_radius_of_volume hd (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv0
  have hvol := volume_ball_from_normalized hr0 hv0 hρ
  rw [hv] at hvol
  have heq := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at heq
  have hpow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (Nat.le_of_lt d.lt_two_pow_self)
  have hratio : ρ / r0 ≤ 2 := by
    by_contra h
    have hp := pow_lt_pow_left₀ (lt_of_not_ge h) (by norm_num : (0 : ℝ) ≤ 2) hd.ne'
    linarith
  have hρr := (div_le_iff₀ hr0).mp hratio
  have hu := normalized_ball_radius_upper hd hr0 hv0
  have hρsqrt : ρ ≤ Real.sqrt d := by linarith
  exact ((sq_le_sq₀ hρ.le (Real.sqrt_nonneg _)).mpr hρsqrt).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg d))

end Capacity

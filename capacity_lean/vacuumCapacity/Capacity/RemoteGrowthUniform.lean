import Capacity.RemoteGrowthBound

/-! Uniform absorption of the explicit remote-growth coefficients. The volume-growth
constant M is retained; this file does not assign it a value for the stopped history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Parameters

theorem remote_growth_early_coefficient_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) :
    p.r ^ 2 * earlyGrowthCoefficient d (p.r / 8) (6 * p.L) ≤
      (256 * (96 : ℝ) ^ d) * p.r ^ bufferedAvoidanceExponent d := by
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := hp.1; omega)
  let e := -(d : ℝ) + 2 / (100 * (d : ℝ))
  let q := (d : ℝ) / 2
  have hfar : (4 * (p.r / 8)) ^ q * (p.r / 8) ^ e ≤
      (8 : ℝ) ^ d * p.r ^ (q + e) := by
    have hfirst : (4 * (p.r / 8)) ^ q ≤ p.r ^ q :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by dsimp [q]; positivity)
    have he : -e ≤ (d : ℝ) := by
      have hi : 0 ≤ 2 / (100 * (d : ℝ)) := by positivity
      dsimp [e]
      linarith
    have height : (8 : ℝ) ^ (-e) ≤ (8 : ℝ) ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    have hfactor : (p.r / 8) ^ e = (8 : ℝ) ^ (-e) * p.r ^ e := by
      rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num)]
      ring
    calc
      _ ≤ p.r ^ q * ((8 : ℝ) ^ d * p.r ^ e) := by rw [hfactor]; gcongr
      _ = _ := by rw [Real.rpow_add hr q e]; ring
  have hLpow := p.L_pow_dimension (by have := hp.1; omega) hr.le
  have hγ : 2 + (1 / 2 : ℝ) + (q + e) ≤ bufferedAvoidanceExponent d := by
    dsimp [q, e, bufferedAvoidanceExponent, avoidanceScaleExponent]
    linarith
  calc
    _ ≤ p.r ^ 2 * (256 * (6 * p.L) ^ d * ((8 : ℝ) ^ d * p.r ^ (q + e))) := by
      unfold earlyGrowthCoefficient
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfar (by have hL := (p.admissible_scale_bounds hp).2.1; positivity))
        (sq_nonneg p.r)
    _ = (256 * (48 : ℝ) ^ d) * p.r ^ (2 + (1 / 2 : ℝ) + (q + e)) := by
      rw [mul_pow, hLpow, Real.rpow_add hr (2 + (1 / 2 : ℝ)) (q + e),
        Real.rpow_add hr 2 (1 / 2), Real.rpow_two]
      rw [show (48 : ℝ) = 6 * 8 by norm_num, mul_pow]
      ring
    _ ≤ _ := by gcongr; norm_num

theorem remote_growth_late_coefficient_le {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) :
    growthClearanceCoefficient d (3 * p.L) *
        ((p.r ^ 2 / 4) ^ (1 - growthClearanceExponent d) / (growthClearanceExponent d - 1)) ≤
      (384 * (96 : ℝ) ^ d) * p.r ^ bufferedAvoidanceExponent d := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hL : 0 ≤ p.L := zero_le_one.trans (p.admissible_scale_bounds hp).2.1
  have hroot := (p.remote_growth_radius_bounds hp hd).1
  have hxi : 1 / (100 * (d : ℝ)) ≤ (1 / 100 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hηlo : 1 ≤ growthClearanceExponent d - 1 := by unfold growthClearanceExponent; linarith
  have hηhi : growthClearanceExponent d - 1 ≤ (d : ℝ) := by
    unfold growthClearanceExponent
    have hxi0 : 0 ≤ 1 / (100 * (d : ℝ)) := by positivity
    linarith
  have hA : spatialGrowthCoefficient d ≤ 3 * (4 : ℝ) ^ d := by
    have hfour : (4 : ℝ) ^ ((d : ℝ) / 2) ≤ (4 : ℝ) ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have htwo : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    unfold spatialGrowthCoefficient
    linarith
  have hquarter : (1 / 4 : ℝ) ^ (1 - growthClearanceExponent d) ≤ (4 : ℝ) ^ d := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    simpa only [neg_sub, Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hηhi
  have hD : growthClearanceCoefficient d (3 * p.L) ≤
      384 * (24 : ℝ) ^ d * p.r ^ (1 / 2 : ℝ) := by
    have hA0 : 0 ≤ spatialGrowthCoefficient d := by unfold spatialGrowthCoefficient; positivity
    calc
      _ ≤ 128 * (6 * p.L) ^ d * (3 * (4 : ℝ) ^ d) := by
        unfold growthClearanceCoefficient
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d)
            (by norm_num)) hA hA0 (by positivity)
      _ = _ := by
        rw [mul_pow, p.L_pow_dimension (by omega) hr.le,
          show (24 : ℝ) = 6 * 4 by norm_num, mul_pow]
        ring
  have htail : (p.r ^ 2 / 4) ^ (1 - growthClearanceExponent d) /
      (growthClearanceExponent d - 1) ≤
      (4 : ℝ) ^ d * p.r ^ (2 * (1 - growthClearanceExponent d)) := by
    calc
      _ ≤ (p.r ^ 2 / 4) ^ (1 - growthClearanceExponent d) := div_le_self (by positivity) hηlo
      _ = (1 / 4 : ℝ) ^ (1 - growthClearanceExponent d) *
          p.r ^ (2 * (1 - growthClearanceExponent d)) := by
        rw [show p.r ^ 2 / 4 = (1 / 4 : ℝ) * p.r ^ 2 by ring,
          Real.mul_rpow (by norm_num) (sq_nonneg p.r), ← Real.rpow_natCast p.r 2,
          ← Real.rpow_mul hr.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hquarter (by positivity)
  have hexp : (1 / 2 : ℝ) + 2 * (1 - growthClearanceExponent d) =
      bufferedAvoidanceExponent d := by
    unfold growthClearanceExponent bufferedAvoidanceExponent avoidanceScaleExponent
    ring
  calc
    _ ≤ (384 * (24 : ℝ) ^ d * p.r ^ (1 / 2 : ℝ)) *
        ((4 : ℝ) ^ d * p.r ^ (2 * (1 - growthClearanceExponent d))) :=
      mul_le_mul hD htail (by positivity) (by positivity)
    _ = _ := by
      rw [← hexp, Real.rpow_add hr, show (96 : ℝ) = 24 * 4 by norm_num, mul_pow]
      ring

/-- All dimension-dependent spatial and time-summation costs are absorbed by r>=exp(d^2).
The explicit volume-growth coefficient M remains a multiplicative factor. -/
theorem remote_growth_error_quarter_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (C M : ℝ) :
    p.remoteGrowthError C M ≤ ENNReal.ofReal C * ENNReal.ofReal M *
      ENNReal.ofReal (p.r ^ (-(d : ℝ) / 4)) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hL : 0 ≤ p.L := zero_le_one.trans (p.admissible_scale_bounds hp).2.1
  have hearly := p.remote_growth_early_coefficient_le hp
  have hlate := p.remote_growth_late_coefficient_le hp hd
  have hconst : 640 * (96 : ℝ) ^ d ≤ Real.exp ((d : ℝ) ^ 2) := by
    have h640 : (640 : ℝ) ≤ (640 : ℝ) ^ d := le_self_pow₀ (by norm_num) (by omega)
    have he : (61440 : ℝ) ≤ Real.exp (d : ℝ) := by
      have hseries := Real.pow_div_factorial_le_exp (d : ℝ) (by positivity) 2
      norm_num at hseries
      nlinarith
    calc
      _ ≤ (640 : ℝ) ^ d * (96 : ℝ) ^ d := mul_le_mul_of_nonneg_right h640 (by positivity)
      _ = (61440 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      _ ≤ (Real.exp (d : ℝ)) ^ d := pow_le_pow_left₀ (by norm_num) he d
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp : bufferedAvoidanceExponent d + 1 ≤ -(d : ℝ) / 4 := by
    have hxi : 1 / (100 * (d : ℝ)) ≤ (1 / 100 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hxi2 : 2 / (100 * (d : ℝ)) ≤ (2 / 100 : ℝ) := by
      linarith [show 2 / (100 * (d : ℝ)) = 2 * (1 / (100 * (d : ℝ))) by ring]
    unfold bufferedAvoidanceExponent avoidanceScaleExponent
    linarith
  have hscalar : (640 * (96 : ℝ) ^ d) * p.r ^ bufferedAvoidanceExponent d ≤
      p.r ^ (-(d : ℝ) / 4) := by
    calc
      _ ≤ p.r * p.r ^ bufferedAvoidanceExponent d :=
        mul_le_mul_of_nonneg_right (hconst.trans hp.2.2.1) (by positivity)
      _ = p.r ^ (bufferedAvoidanceExponent d + 1) := by rw [Real.rpow_add hr, Real.rpow_one]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr1 hexp
  have hD0 : 0 ≤ growthClearanceCoefficient d (3 * p.L) := by
    unfold growthClearanceCoefficient spatialGrowthCoefficient
    positivity
  unfold remoteGrowthError
  calc
    _ = (ENNReal.ofReal C * ENNReal.ofReal M) *
        (ENNReal.ofReal (p.r ^ 2 * earlyGrowthCoefficient d (p.r / 8) (6 * p.L)) +
          ENNReal.ofReal (growthClearanceCoefficient d (3 * p.L) *
            ((p.r ^ 2 / 4) ^ (1 - growthClearanceExponent d) / (growthClearanceExponent d - 1)))) := by
      rw [ENNReal.ofReal_mul (sq_nonneg p.r), ENNReal.ofReal_mul hD0]
      ring
    _ ≤ (ENNReal.ofReal C * ENNReal.ofReal M) *
        (ENNReal.ofReal ((256 * (96 : ℝ) ^ d) * p.r ^ bufferedAvoidanceExponent d) +
          ENNReal.ofReal ((384 * (96 : ℝ) ^ d) * p.r ^ bufferedAvoidanceExponent d)) := by
      exact mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal hearly) (ENNReal.ofReal_le_ofReal hlate)) _
    _ = (ENNReal.ofReal C * ENNReal.ofReal M) *
        ENNReal.ofReal ((640 * (96 : ℝ) ^ d) * p.r ^ bufferedAvoidanceExponent d) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal hscalar) _

/-- Retain the previously established endpoint while exposing the stronger decay above. -/
theorem remote_growth_error_uniform_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (C M : ℝ) :
    p.remoteGrowthError C M ≤ ENNReal.ofReal C * ENNReal.ofReal M *
      ENNReal.ofReal (p.r ^ (-(d : ℝ) / 8)) := by
  apply (p.remote_growth_error_quarter_bound hp hd C M).trans
  apply mul_le_mul_right
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
    (p.admissible_scale_bounds hp).1 (by
      have hd0 : (0 : ℝ) ≤ d := by positivity
      linarith))

theorem remoteBufferedInteraction_le_uniform_growth {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)]
    (hu : u ∈ ball p.x (2 * p.r)) (B : Set (Space d))
    (hB : B ⊆ (ball p.x (3 * p.r))ᶜ) {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ ρ : ℝ, p.r / 8 ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    law u (p.remoteBufferedInteraction B) ≤ ENNReal.ofReal C * ENNReal.ofReal M *
      ENNReal.ofReal (p.r ^ (-(d : ℝ) / 8)) :=
  (p.remoteBufferedInteraction_le_of_growth hp hd hH1 u hu B hB hM hmass).trans
    (p.remote_growth_error_uniform_bound hp hd C M)

end Capacity.Parameters

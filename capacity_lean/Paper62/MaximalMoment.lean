import Capacity.Section4SharpMoments928
import Capacity.PoissonPrefixConcatenation
import Capacity.SparseSetAvoidance928

/-! The maximal moment in (1.3), with an absolute prefactor and all real orders
`p ≥ 2`. The finite-time range tail comes from the unit Poisson count law. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Capacity.Paper62
open Draft928

/-- Layer-cake bound used for the maximal moment and for integrating a spherical cap. -/
theorem moment_of_inverseSquare_tail {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → ℝ) (hf : Measurable f)
    (hpos : ∀ x, 0 ≤ f x) (htail : ∀ t : ℝ, 1 < t →
      ν {x | t < f x} ≤ ENNReal.ofReal (t ^ (-2 : ℝ))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ 2 := by
  let F (t : ℝ) := ν {x | t < f x}
  rw [lintegral_eq_lintegral_meas_lt ν (.of_forall hpos) hf.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply (lintegral_union_le F _ _).trans
  have hsmall : (∫⁻ t in Ioc (0 : ℝ) 1, F t) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun _ => prob_le_one
      _ = _ := by simp
  have hlarge : (∫⁻ t in Ioi (1 : ℝ), F t) ≤ 1 := by
    calc
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        setLIntegral_mono' measurableSet_Ioi htail
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
          ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)),
          integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        norm_num
  exact (add_le_add hsmall hlarge).trans_eq (by norm_num)

/-- The $L^p$ norm of the maximum displacement from the initial point, at
every integer horizon, under the actual greedy-walk law. -/
theorem maximal_displacement_Lp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (cleanerMaxDisplacement928 n) (ENNReal.ofReal p) (poissonGreedyLaw μ config start) ≤
      ENNReal.ofReal (8 * n * unitVolumeRadius d * ((n : ℝ) + p) ^ ((d : ℝ)⁻¹)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : cleanerMaxDisplacement928 (d := d) 0 = 0 := by
      funext v
      simp [cleanerMaxDisplacement928]
    simp [hz]
  let ν := poissonGreedyLaw μ config start
  let := hProcess.greedyLaw_isProbabilityMeasure start
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp' : 0 < p := by linarith
  let b := unitVolumeRadius d * (4 * ((n : ℝ) + p)) ^ ((d : ℝ)⁻¹)
  let R := n * b
  let f (v : Path d) := cleanerMaxDisplacement928 n v / R
  have hb : 0 < b := mul_pos (unitVolumeRadius_pos d) (Real.rpow_pos_of_pos (by positivity) _)
  have hR : 0 < R := mul_pos hn' hb
  have hf (v) : 0 ≤ f v := div_nonneg (cleanerMaxDisplacement928_nonneg n v) hR.le
  have htail (t : ℝ) (ht : 1 < t) : ν {v | t < f v ^ p} ≤ ENNReal.ofReal (t ^ (-2 : ℝ)) := by
    have ht' := zero_lt_one.trans ht
    let a := b * t ^ p⁻¹
    have ha : 0 < a := mul_pos hb (Real.rpow_pos_of_pos ht' _)
    have hsub : {v : Path d | t < f v ^ p} ⊆ rangeEvent n a := by
      rw [← cleanerMaxDisplacement928_event]
      intro v hv
      have h := (Real.rpow_inv_lt_iff_of_pos ht'.le (hf v) hp').mpr hv
      have h' := (lt_div_iff₀ hR).mp h
      change (n : ℝ) * (b * t ^ p⁻¹) < _
      simpa only [R, mul_left_comm, mul_comm, mul_assoc] using h'
    have hraw := Draft928.UnitPoissonCountLaw.poisson_range_bound hProcess.completion
      hProcess.configuration_measurable_completion hd start n ha
    rw [hProcess.poissonGreedyLaw_completion] at hraw
    apply ((measure_mono hsub).trans hraw).trans
    apply ENNReal.ofReal_le_ofReal
    have hvol : unitBallCoefficient d * a ^ d / 2 =
        2 * (n + p) * Real.exp (Real.log t * (d / p)) := by
      dsimp [a, b]
      rw [mul_pow, mul_pow, unitVolumeRadius_pow hd,
        Real.rpow_inv_natCast_pow (by positivity) hd.ne',
        ← Real.rpow_natCast (t ^ p⁻¹), ← Real.rpow_mul ht'.le, Real.rpow_def_of_pos ht']
      field_simp [ne_of_gt (unitBallCoefficient_pos d)]
      ring
    rw [neg_div, hvol]
    have hpow : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hpow, ← Real.exp_add, Real.rpow_def_of_pos ht']
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlin := Real.add_one_le_exp (Real.log t * (d / p))
    have he₁ : 1 ≤ Real.exp (Real.log t * (d / p)) := Real.one_le_exp (by positivity)
    have he₂ : Real.log t ≤ p * Real.exp (Real.log t * (d / p)) := by
      have hscale : Real.log t / p ≤ Real.log t * (d / p) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hp']
        nlinarith [mul_le_mul_of_nonneg_left hd' hlog]
      rw [mul_comm]
      exact (div_le_iff₀ hp').mp (hscale.trans (by linarith))
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [mul_le_mul_of_nonneg_left h2 hn'.le, mul_le_mul_of_nonneg_left he₁ hn'.le]
  have hI := moment_of_inverseSquare_tail ν (fun v => f v ^ p)
    (((measurable_cleanerMaxDisplacement928 n).div_const R).pow_const p)
    (fun v => Real.rpow_nonneg (hf v) _) htail
  have hnorm : eLpNorm f (ENNReal.ofReal p) ν ≤ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp').ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp'.le]
    simp_rw [Real.enorm_of_nonneg (hf _), ENNReal.ofReal_rpow_of_nonneg (hf _) hp'.le]
    calc
      _ ≤ (2 : ℝ≥0∞) ^ (1/p) := ENNReal.rpow_le_rpow hI (by positivity)
      _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_one hp').mpr (by linarith))
      _ = _ := ENNReal.rpow_one _
  have hfour : (4 : ℝ) ^ ((d : ℝ)⁻¹) ≤ 4 := by
    calc
      _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (inv_le_one_of_one_le₀ hd')
      _ = _ := Real.rpow_one _
  have hfun : cleanerMaxDisplacement928 (d := d) n = R • f := by
    funext v
    change _ = R * (_ / R)
    field_simp
  rw [hfun, eLpNorm_const_smul, Real.enorm_of_nonneg hR.le]
  calc
    _ ≤ ENNReal.ofReal R * 2 := mul_le_mul_right hnorm _
    _ = ENNReal.ofReal (R * 2) := by rw [ENNReal.ofReal_mul hR.le]; norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [R, b]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
      calc
        _ = (n * unitVolumeRadius d * ((n : ℝ) + p) ^ ((d : ℝ)⁻¹)) * 4 ^ ((d : ℝ)⁻¹) * 2 := by ring
        _ ≤ (n * unitVolumeRadius d * ((n : ℝ) + p) ^ ((d : ℝ)⁻¹)) * 4 * 2 := by
          have := (unitVolumeRadius_pos d).le
          gcongr
        _ = _ := by ring

end Capacity.Paper62

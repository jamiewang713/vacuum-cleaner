import Capacity.PoissonMixedConcentration

/-! The old-history error at volume exp(d^(3/4)) and duration floor(r^2/d^2),
where r=exp(sqrt d), is o(1/r). No smaller-scale H2 estimate is used. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

def shortOldHistoryVolume (d : ℕ) : ℝ := Real.exp ((d : ℝ) ^ (3 / 4 : ℝ))

theorem sublinear_exponential_error_tendsto (m : ℕ) (B : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ m * Real.exp (B * (d : ℝ) ^ (3 / 4 : ℝ) - b * d))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ => (d : ℝ) ^ m * Real.exp (-(b / 2) * d))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (b / 2) (by positivity)).comp
        tendsto_natCast_atTop_atTop
  have hsmall := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity : 0 < b / (2 * (|B| + 1))))
  apply squeeze_zero' (Eventually.of_forall (fun d => by positivity)) _ hlim
  filter_upwards [hsmall, eventually_ge_atTop 1] with d hd hd1
  change (d : ℝ) ^ (-(1 / 4 : ℝ)) < b / (2 * (|B| + 1)) at hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have heq : (d : ℝ) ^ (3 / 4 : ℝ) = (d : ℝ) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      _ = (d : ℝ) ^ ((1 : ℝ) + -(1 / 4 : ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add hd0, Real.rpow_one]
  have hs := (lt_div_iff₀ (by positivity : 0 < 2 * (|B| + 1))).mp hd
  have hs' := mul_le_mul_of_nonneg_right hs.le hd0.le
  have hB : B * ((d : ℝ) * (d : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      (|B| + 1) * ((d : ℝ) * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (by positivity)
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [heq]
  nlinarith

theorem sublinear_exponential_geometric_tendsto (m : ℕ) (B : ℝ)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ m * Real.exp (B * (d : ℝ) ^ (3 / 4 : ℝ)) * q ^ d)
      atTop (𝓝 0) := by
  have h := sublinear_exponential_error_tendsto m B (neg_pos.mpr (Real.log_neg hq hq1))
  convert h using 1
  funext d
  rw [show q ^ d = Real.exp ((d : ℝ) * Real.log q) by
    rw [Real.exp_nat_mul, Real.exp_log hq], mul_assoc, ← Real.exp_add]
  congr 2
  ring

def referenceUnitVolumeCost (d : ℕ) : ℝ :=
  (d : ℝ) * (1 / 2 : ℝ) ^ d + (d : ℝ) * (Real.sqrt 15 / 4) ^ d + 2 * Real.exp (-(d : ℝ))

theorem referenceUnitVolumeCost_nonneg (d : ℕ) : 0 ≤ referenceUnitVolumeCost d := by
  unfold referenceUnitVolumeCost
  positivity

theorem referenceVolumeError_one_eq {d : ℕ} {ρ : ℝ}
    (hvol : volume (ball (0 : Space d) ρ) = d) :
    referenceVolumeError d ρ 1 = ENNReal.ofReal (referenceUnitVolumeCost d) := by
  have hhalf : volume (ball (0 : Space d) (ρ / 2)) = (1 / 2 : ℝ≥0∞) ^ d * d := by
    rw [show ρ / 2 = (1 / 2 : ℝ) * ρ by ring,
      Measure.addHaar_ball_mul_of_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 2),
      finrank_euclideanSpace, Fintype.card_fin, hvol]
    simp (disch := positivity) only [ENNReal.ofReal_pow, ENNReal.ofReal_div_of_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  unfold referenceVolumeError referenceUnitVolumeCost
  rw [hhalf, hvol, ENNReal.toReal_natCast]
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  ring

theorem mixedVolumeError_one_eq {d : ℕ} {ρ : ℝ}
    (hvol : volume (ball (0 : Space d) ρ) = d) :
    mixedVolumeError d ρ 1 = ENNReal.ofReal (Real.sqrt (referenceUnitVolumeCost d)) := by
  rw [mixedVolumeError, one_mul, referenceVolumeError_one_eq hvol, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (referenceUnitVolumeCost_nonneg d) (by norm_num)]

def shortOldHistorySquareCost (d : ℕ) : ℝ :=
  (d : ℝ) * Real.exp (8 * (d : ℝ) ^ (3 / 4 : ℝ)) * (1 / 2 : ℝ) ^ d +
  (d : ℝ) * Real.exp (8 * (d : ℝ) ^ (3 / 4 : ℝ)) * (Real.sqrt 15 / 4) ^ d +
    2 * Real.exp (8 * (d : ℝ) ^ (3 / 4 : ℝ) - d)

theorem shortOldHistorySquareCost_nonneg (d : ℕ) : 0 ≤ shortOldHistorySquareCost d := by
  unfold shortOldHistorySquareCost
  positivity

theorem shortOldHistorySquareCost_tendsto :
    Tendsto shortOldHistorySquareCost atTop (𝓝 0) := by
  unfold shortOldHistorySquareCost
  have h1 := sublinear_exponential_geometric_tendsto 1 8
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := sublinear_exponential_geometric_tendsto 1 8
    (by positivity : 0 < Real.sqrt 15 / 4)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)] : Real.sqrt 15 / 4 < 1)
  have h3 := (sublinear_exponential_error_tendsto 0 8 (by norm_num : (0 : ℝ) < 1)).const_mul 2
  simpa only [shortOldHistorySquareCost, pow_one, pow_zero, one_mul, mul_one, add_zero, mul_zero] using
    (h1.add h2).add h3

def shortOldHistoryScaledError (d : ℕ) : ℝ :=
  Real.sqrt (shortOldHistorySquareCost d) + shortScaleRadius d * shortScaleErrorEnvelope d

theorem shortOldHistoryScaledError_tendsto :
    Tendsto shortOldHistoryScaledError atTop (𝓝 0) := by
  unfold shortOldHistoryScaledError
  simpa only [shortOldHistoryScaledError, Function.comp_def, Real.sqrt_zero, zero_add] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp shortOldHistorySquareCost_tendsto).add
      shortScaleErrorEnvelope_scaled_tendsto

theorem shortOldHistory_reference_cost_le_sqrt {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (3 * Real.sqrt d) * shortOldHistoryVolume d * Real.sqrt (referenceUnitVolumeCost d) ≤
      Real.sqrt (shortOldHistorySquareCost d) := by
  have hs : Real.sqrt (d : ℝ) ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  have he : Real.exp (6 * Real.sqrt d + 2 * (d : ℝ) ^ (3 / 4 : ℝ)) ≤
      Real.exp (8 * (d : ℝ) ^ (3 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hsq : (Real.exp (3 * Real.sqrt d) * shortOldHistoryVolume d *
      Real.sqrt (referenceUnitVolumeCost d)) ^ 2 ≤ shortOldHistorySquareCost d := by
    calc
      _ = Real.exp (6 * Real.sqrt d + 2 * (d : ℝ) ^ (3 / 4 : ℝ)) * referenceUnitVolumeCost d := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (referenceUnitVolumeCost_nonneg d)]
        unfold shortOldHistoryVolume
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (8 * (d : ℝ) ^ (3 / 4 : ℝ)) * referenceUnitVolumeCost d :=
        mul_le_mul_of_nonneg_right he (referenceUnitVolumeCost_nonneg d)
      _ = _ := by
        unfold shortOldHistorySquareCost referenceUnitVolumeCost
        rw [sub_eq_add_neg, Real.exp_add]
        ring
  nlinarith [Real.sq_sqrt (shortOldHistorySquareCost_nonneg d),
    Real.sqrt_nonneg (shortOldHistorySquareCost d)]

theorem shortOldHistory_scaled_error_le {d N : ℕ} (hd : 1 ≤ d)
    {ρ : ℝ} (hvol : volume (ball (0 : Space d) ρ) = d)
    (hN : (N : ℝ) ≤ (shortScaleRadius d / d) ^ 2) :
    ENNReal.ofReal (shortScaleRadius d) *
      ((N : ℝ≥0∞) * mixedVolumeError d ρ (ENNReal.ofReal (shortOldHistoryVolume d)) +
        finiteComparisonError d N ρ) ≤ ENNReal.ofReal (shortOldHistoryScaledError d) := by
  have hr := shortScaleRadius_pos d
  have hV : 1 ≤ shortOldHistoryVolume d := Real.one_le_exp (by positivity)
  have hV0 : 0 ≤ shortOldHistoryVolume d := by linarith
  have hVE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (shortOldHistoryVolume d) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hV
  have hNup := shortScale_time_upper hd hN
  have hNE : (N : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 * Real.sqrt d)) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hNup
  have hmix := mixedVolumeError_le_linear (d := d) ρ hVE
  rw [mixedVolumeError_one_eq hvol] at hmix
  have hfirst : ENNReal.ofReal (shortScaleRadius d) *
      ((N : ℝ≥0∞) * mixedVolumeError d ρ (ENNReal.ofReal (shortOldHistoryVolume d))) ≤
        ENNReal.ofReal (Real.sqrt (shortOldHistorySquareCost d)) := by
    apply (mul_le_mul' le_rfl (mul_le_mul' hNE hmix)).trans
    rw [← ENNReal.ofReal_mul hV0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    have he : shortScaleRadius d * Real.exp (2 * Real.sqrt d) = Real.exp (3 * Real.sqrt d) := by
      unfold shortScaleRadius
      rw [← Real.exp_add]
      congr 1
      ring
    simpa only [← mul_assoc, he] using shortOldHistory_reference_cost_le_sqrt hd
  have hc : finiteComparisonError d N ρ ≤ ENNReal.ofReal (shortScaleErrorEnvelope d) :=
    (le_add_left le_rfl : finiteComparisonError d N ρ ≤
      shortEnvelopeCost d N 32 ρ + finiteComparisonError d N ρ).trans
        (shortScale_errors_le_envelope hNup hvol)
  rw [mul_add]
  apply (add_le_add hfirst (mul_le_mul' le_rfl hc)).trans_eq
  rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
    (mul_nonneg hr.le (shortScaleErrorEnvelope_nonneg d))]
  rfl

/-- The old-history visit cost is smaller than any fixed multiple of 1/r,
uniformly in starts with a volume-dominated entrance law and in all targets
of volume at most exp(d^(3/4)). The path has the original fresh-cleaner law. -/
theorem short_old_history_avoidance_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (config : Ω → Configuration d),
      UnitPoissonCountLaw μ config → ∀ (η : Measure (Space d)) [SFinite η] (m : ℝ≥0∞),
        η ≤ m • volume → η univ ≤ m →
        ∀ (N : ℕ), (N : ℝ) ≤ (shortScaleRadius d / d) ^ 2 →
        ∀ F : Set (Space d), MeasurableSet F → volume F ≤ ENNReal.ofReal (shortOldHistoryVolume d) →
          ENNReal.ofReal (shortScaleRadius d) *
            (η.prod (poissonGreedyLaw μ config 0)) (shiftedFiniteVisit F N) ≤ m * ENNReal.ofReal ε := by
  filter_upwards [shortOldHistoryScaledError_tendsto.eventually (gt_mem_nhds hε),
    eventually_ge_atTop 1] with d herr hd Ω _ μ config hProcess η _ m hη hmass N hN F hF hvF
  obtain ⟨ρ, hρ, hvol⟩ := exists_ball_radius_of_volume (by omega : 0 < d)
    (M := (d : ℝ)) (by exact_mod_cast (by omega : 0 < d))
  rw [ENNReal.ofReal_natCast] at hvol
  have hvisit := hProcess.shifted_fresh_visit_le (by omega) η hη hmass hρ N hF
  have hE := (shortOldHistory_scaled_error_le hd hvol hN).trans (ENNReal.ofReal_le_ofReal herr.le)
  calc
    _ ≤ ENNReal.ofReal (shortScaleRadius d) *
        (m * ((N : ℝ≥0∞) * mixedVolumeError d ρ (volume F) + finiteComparisonError d N ρ)) :=
      mul_le_mul' le_rfl hvisit
    _ ≤ m * (ENNReal.ofReal (shortScaleRadius d) *
        ((N : ℝ≥0∞) * mixedVolumeError d ρ (ENNReal.ofReal (shortOldHistoryVolume d)) +
          finiteComparisonError d N ρ)) := by
      rw [mul_left_comm]
      gcongr
      exact mixedVolumeError_mono d ρ hvF
    _ ≤ _ := mul_le_mul' le_rfl hE

end Capacity

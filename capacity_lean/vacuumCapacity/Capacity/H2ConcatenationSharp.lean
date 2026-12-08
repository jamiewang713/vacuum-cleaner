import Capacity.H2Concatenation

/-! The sharper fixed-horizon displacement from H2: O(m^epsilon log^2 m).
The time-profile theorem in H2Concatenation uses additional exponent slack
to fit the existing PrefixConcatenationEstimate interface. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem H2DensityParameters.local_window_displacement_le
    (p : H2DensityParameters) (hε : 0 ≤ p.exponent) {B : ℝ} (hB : 0 ≤ B)
    {m : ℕ} (hm : 1 ≤ m) :
    2 * (B * ((p.window (h2LocalScale m) : ℝ) + 2)) *
      ((radialRetryAttempts m : ℝ) + 1) * ((p.window (h2LocalScale m) : ℝ) + 1) ≤
    32 * B * (Real.log (m : ℝ) ^ 2 + 2) * (m : ℝ) ^ p.exponent := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  let a := (m : ℝ) ^ (p.exponent / 2)
  have ha : 1 ≤ a := Real.one_le_rpow hm1 (by linarith)
  have hL : (p.window (h2LocalScale m) : ℝ) ≤ a + 1 := by
    have hL' : (p.window (h2LocalScale m) : ℝ) ≤ radialRetryWindow p.exponent m :=
      by exact_mod_cast p.window_local_le_retry hε m
    exact hL'.trans (Nat.ceil_lt_add_one (Real.rpow_nonneg hm0.le (p.exponent / 2))).le
  have hK : (radialRetryAttempts m : ℝ) + 1 ≤ Real.log (m : ℝ) ^ 2 + 2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg (Real.log (m : ℝ)))
    dsimp [radialRetryAttempts]
    linarith
  have ha2 : a ^ 2 = (m : ℝ) ^ p.exponent := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    congr 1
    norm_num
  have hpair : ((p.window (h2LocalScale m) : ℝ) + 2) *
      ((p.window (h2LocalScale m) : ℝ) + 1) ≤ 16 * a ^ 2 := by
    have h := mul_le_mul (by linarith : (p.window (h2LocalScale m) : ℝ) + 2 ≤ 4 * a)
      (by linarith : (p.window (h2LocalScale m) : ℝ) + 1 ≤ 4 * a)
      (by positivity) (by positivity)
    nlinarith
  calc
    _ = (2 * B * ((radialRetryAttempts m : ℝ) + 1)) *
        (((p.window (h2LocalScale m) : ℝ) + 2) * ((p.window (h2LocalScale m) : ℝ) + 1)) := by ring
    _ ≤ (2 * B * (Real.log (m : ℝ) ^ 2 + 2)) * (16 * a ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hpair (by positivity) (by positivity)
    _ = _ := by rw [ha2]; ring

/-- The fixed-horizon rate from the plan, on the same prefix-preserving
coupling used for all horizons. B is independent of the start, split, and horizon. -/
theorem UnitPoissonCountLaw.h2_prefix_sharp_rate_eventually
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {p : H2DensityParameters} {η : ℝ} (hp : H2ConcatenationConditions d p η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (start : Space d) (n T : ℕ) (T₀ : ℝ),
      n + T = m → RadialH1 (poissonGreedyLaw μ config) T₀ → p.cutoff ≤ T →
      (T : ℝ) ≤ T₀ → H2DensityAtScale μ config p (h2LocalScale m) →
      Demon.cleanerPrefixCoupling μ config univ start n
        (prefixDiscrepancy n m
          (fun _ => 32 * B * (Real.log (m : ℝ) ^ 2 + 2) * (m : ℝ) ^ p.exponent)) ≤
      ENNReal.ofReal (7 * Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
  obtain ⟨B, hB, hevent⟩ := hProcess.demon_prefix_error_eventually_linear_gap
    hc hp.dimension hp.cutoff_pos hp.radius_pos hp.growth_pos.le hp.radius_volume hp.separation
  refine ⟨B, hB, ?_⟩
  have hcpos := p.concatenationRate_pos hp.tail_pos
  filter_upwards [(p.window_local_tendsto hp.exponent_pos).eventually hevent,
    p.local_window_jump_error_eventually hp.exponent_pos hcpos,
    hProcess.radial_density_eventually_of_h2 hc (by have := hp.dimension; omega) p
      hp.radius_pos hp.growth_pos hp.radius_volume hp.exponent_pos hp.exponent_le_one hp.tail_pos,
    eventually_ge_atTop 1]
    with m hcouple hvoid hden hmpos start n T T₀ hm hH1 hNT hT hH2
  have h := hcouple start n T (radialRetryAttempts m) η
    H2DensityParameters.firstVolume p.largerVolume T₀ hH1 hNT hT hp.eta_pos
  rw [hm] at h
  have hdensity : ∀ z, Demon.radialDensityProbability μ config z p.cutoff
      (p.window (h2LocalScale m)) m p.radius p.growth
      H2DensityParameters.firstVolume p.largerVolume ≤
      ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
    intro z
    apply (hden z hH2).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hmin : p.concatenationRate ≤ p.tailConstant / 16 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hmin (sq_nonneg (Real.log (m : ℝ)))]
  have hv : ((m + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(p.window (h2LocalScale m) : ℝ) / 2)) ≤
      ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_add, Nat.cast_one] using hvoid)
  have hdisp := p.local_window_displacement_le hp.exponent_pos.le hB.le hmpos
  apply (measure_mono (prefixDiscrepancy_mono_error (fun _ _ => hdisp))).trans h |>.trans
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) +
        2 * (ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) +
          ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2))) +
        2 * ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
      rw [mul_assoc (2 : ℝ≥0∞) _ _]
      exact add_le_add (add_le_add
        (radialRetry_failure_pow_le hcpos.le (p.restart_budget_le_rate hp) m)
        (mul_le_mul' le_rfl (add_le_add (hdensity start) (hdensity 0))))
        (mul_le_mul' le_rfl hv)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

end Capacity

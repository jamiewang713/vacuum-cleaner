import Capacity.ShortExcursionScales

/-! Uniform short confinement for the fresh Poisson cleaner. No H2 premise
is used. The final small-scale H2 density statement is a separate problem. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Capacity

theorem short_boundary_budget {d n L : ℕ} (hn : 0 < n)
    {r a ρ : ℝ} (hr1 : 1 ≤ r) (ha : 0 < a) (hρ : 0 < ρ)
    (hr : r = (d : ℝ) * a) (hρd : ρ ≤ d) (htime : (n : ℝ) ≤ a ^ 2)
    (herr : shortEnvelopeCost d n 32 ρ + finiteComparisonError d n ρ ≤
      ENNReal.ofReal (shortBlockProbability L / (4 * r))) :
    ENNReal.ofReal ((shortBlockProbability L / 4) / r) +
        shortEnvelopeCost d n 32 ρ + finiteComparisonError d n ρ ≤
      ENNReal.ofReal (35 * a) *
        (ENNReal.ofReal (shortBlockProbability L) - shortLongJumpCost d n ρ) /
        (ENNReal.ofReal ρ * n) := by
  let p := shortBlockProbability L
  have hp : 0 < p := shortBlockProbability_pos L
  have hr0 : 0 < r := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : shortLongJumpCost d n ρ ≤ ENNReal.ofReal (p / 2) := by
    apply le_trans _ (herr.trans (ENNReal.ofReal_le_ofReal (show p / (4 * r) ≤ p / 2 by
      apply div_le_div_of_nonneg_left hp.le (by norm_num); linarith)))
    exact le_trans (le_add_left le_rfl : shortLongJumpCost d n ρ ≤ shortEnvelopeCost d n 32 ρ)
      (le_add_right le_rfl)
  have hp2 : ENNReal.ofReal (p / 2) ≤ ENNReal.ofReal p - shortLongJumpCost d n ρ := by
    apply ENNReal.le_sub_of_add_le_right (by unfold shortLongJumpCost; finiteness)
    apply (add_le_add le_rfl hl).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), show p / 2 + p / 2 = p by ring]
  have hden : ρ * (n : ℝ) ≤ r * a := by
    rw [hr]
    have h := mul_le_mul hρd htime (Nat.cast_nonneg n) (le_trans hρ.le hρd)
    nlinarith
  have hratio : p / (2 * r) ≤ (35 * a) * (p / 2) / (ρ * n) := by
    calc
      _ = a * (p / 2) / (r * a) := by field_simp
      _ ≤ a * (p / 2) / (ρ * n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hs : ENNReal.ofReal (p / (2 * r)) ≤
      ENNReal.ofReal (35 * a) * ENNReal.ofReal (p / 2) / (ENNReal.ofReal ρ * n) := by
    have h := ENNReal.ofReal_le_ofReal hratio
    rwa [ENNReal.ofReal_div_of_pos (by positivity : 0 < ρ * (n : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 35 * a),
      ENNReal.ofReal_mul hρ.le, ENNReal.ofReal_natCast] at h
  have hb : ENNReal.ofReal ((p / 4) / r) + shortEnvelopeCost d n 32 ρ +
      finiteComparisonError d n ρ ≤ ENNReal.ofReal (p / (2 * r)) := by
    rw [add_assoc]
    apply (add_le_add le_rfl herr).trans
    rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (shortBlockProbability_pos L).le (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    have : p / 4 / r + p / (4 * r) = p / (2 * r) := by ring
    exact this.le
  exact hb.trans (hs.trans (ENNReal.div_le_div_right (mul_le_mul' le_rfl hp2) _))

theorem shortBlockProbability_le_one (L : ℕ) : shortBlockProbability L ≤ 1 := by
  have h : (1 / 536 : ℝ) ^ L ≤ 1 := pow_le_one₀
    (by norm_num : (0 : ℝ) ≤ 1 / 536) (by norm_num : (1 / 536 : ℝ) ≤ 1)
  unfold shortBlockProbability
  linarith

/-- An absolute c>0 and one dimension threshold, uniform in the original
Poisson probability space, start, and every time n in [a^2/2,a^2]. -/
theorem short_confinement_eventually :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (config : Ω → Configuration d),
      UnitPoissonCountLaw μ config → ∀ n : ℕ,
        (shortScaleRadius d / d) ^ 2 / 2 ≤ (n : ℝ) →
        (n : ℝ) ≤ (shortScaleRadius d / d) ^ 2 →
        ∀ z : Space d, ‖z‖ < shortScaleRadius d →
          ENNReal.ofReal (c / shortScaleRadius d) ≤
            poissonGreedyLaw μ config z (shortBallExcursion 0 (shortScaleRadius d) n) := by
  let c0 : ℝ := Real.exp (-1) * Real.log 2 / 16
  have hc0 : 0 < c0 := div_pos (mul_pos (Real.exp_pos _) (Real.log_pos (by norm_num))) (by norm_num)
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (8 * (67 : ℝ) ^ 2 / c0))
  have hL0 : 0 < L := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) ((le_max_left _ _).trans_lt hL))
  have hsize : 8 * (67 : ℝ) ^ 2 ≤ (L : ℝ) * c0 :=
    (div_le_iff₀ hc0).mp ((le_max_right _ _).trans hL.le)
  let p := shortBlockProbability L
  have hp : 0 < p := shortBlockProbability_pos L
  refine ⟨p / 4, by positivity, ?_⟩
  have hdepth := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp shortScaleDepth_tendsto
  have herr := shortScaleErrorEnvelope_scaled_tendsto.eventually (gt_mem_nhds (by positivity : 0 < p / 4))
  filter_upwards [eventually_ge_atTop 512, hdepth.eventually_ge_atTop (4 * (L : ℝ)), herr]
    with d hd hdepth herr Ω _ μ config hProcess n hnlo hnhi z hz
  let r := shortScaleRadius d
  let a := r / d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hr0 : 0 < r := shortScaleRadius_pos d
  have hr1 : 1 ≤ r := Real.one_le_exp (Real.sqrt_nonneg _)
  have ha : 0 < a := div_pos hr0 hd0
  have hr : r = (d : ℝ) * a := by dsimp [a]; field_simp
  change 4 * (L : ℝ) ≤ a ^ 2 at hdepth
  change a ^ 2 / 2 ≤ (n : ℝ) at hnlo
  change (n : ℝ) ≤ a ^ 2 at hnhi
  have hnL : 2 * L ≤ n := by exact_mod_cast (show (2 * L : ℝ) ≤ n by linarith)
  have hn0 : 0 < n := by omega
  let : NeZero n := ⟨by omega⟩
  obtain ⟨ρ, hρ, hvol⟩ := exists_ball_radius_of_volume (by omega : 0 < d) (M := (d : ℝ)) hd0
  rw [ENNReal.ofReal_natCast] at hvol
  have hρsq := comparison_ball_radius_sq_le (by omega) hρ hvol
  have hρd : ρ ≤ (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg d)]
  have henv : shortEnvelopeCost d n 32 ρ + finiteComparisonError d n ρ ≤
      ENNReal.ofReal (p / (4 * r)) := by
    apply (shortScale_errors_le_envelope (shortScale_time_upper (by omega) hnhi) hvol).trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity : 0 < 4 * r)).mpr
    dsimp [r] at *
    nlinarith
  by_cases hzcentral : ‖z‖ < r / 2
  · have hc := hProcess.short_central_confinement_lower (by omega) ha hr (by norm_num)
      (by exact_mod_cast hd : (16 : ℝ) * 32 ≤ d) hρ hρsq hnhi hzcentral
    apply le_trans _ hc
    apply ENNReal.le_sub_of_add_le_right (by unfold finiteComparisonError; finiteness)
    apply ENNReal.le_sub_of_add_le_right (by unfold shortEnvelopeCost shortLongJumpCost; finiteness)
    have hbound : ENNReal.ofReal (p / 4 / r) +
        (shortEnvelopeCost d n 32 ρ + finiteComparisonError d n ρ) ≤ 1 := by
      apply (add_le_add le_rfl henv).trans
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply (ENNReal.ofReal_le_ofReal (show p / 4 / r + p / (4 * r) ≤ 1 by
        have hp1 := shortBlockProbability_le_one L
        have hid : p / 4 / r + p / (4 * r) = p / (2 * r) := by ring
        rw [hid]
        apply (div_le_iff₀ (by positivity)).mpr
        dsimp [p] at *
        linarith)).trans_eq
      exact ENNReal.ofReal_one
    simpa [add_assoc, add_comm, add_left_comm] using hbound
  · have hzn : 0 < ‖z‖ := by linarith
    let e : Space d := ‖z‖⁻¹ • z
    have he : ‖e‖ = 1 := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
    have halign : z = ‖z‖ • e := by simp [e, smul_smul, hzn.ne']
    have hthreshold := block_endpoint_threshold hL0 hnL ha (by norm_num : (0 : ℝ) ≤ 67)
      hc0 hnlo hsize
    exact hProcess.short_confinement_of_numerical_budget (by omega) ha hr (by norm_num : (0 : ℝ) < 32)
      (by norm_num : (32 : ℝ) + 2 < 35) hρ hρsq hnhi
      (Nat.div_pos (by omega) hL0) (Nat.div_add_mod n L).symm
      (by simpa only [show (35 : ℝ) + 32 = 67 by norm_num] using hthreshold)
      (short_boundary_budget hn0 hr1 ha hρ hr hρd hnhi henv)
      he halign (le_of_not_gt hzcentral) hz

end Capacity

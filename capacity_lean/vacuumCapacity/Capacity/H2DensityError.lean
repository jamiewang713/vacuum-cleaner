import Capacity.H2DensityScales

/-! The finite spatial cover and occupancy exception preserve H2's
log-square probability bound, with explicit loss in the exponent. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem h2_grid_error_eventually (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      (((4 * d * (16 * d * m) + 3 : ℕ) : ℝ) ^ d) *
        Real.exp (-c * Real.log (h2LocalScale m) ^ 2) ≤
      Real.exp (-(c / 8) * Real.log (m : ℝ) ^ 2) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (16 * (d : ℝ) / c)),
    ht.eventually (eventually_ge_atTop (2 * Real.log 16)),
    eventually_ge_atTop (64 * d * d + 3)] with m hlarge hshift hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  have hmC : 64 * (d : ℝ) * d + 3 ≤ m := by exact_mod_cast hm
  have hbase : ((4 * d * (16 * d * m) + 3 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmC (show (0 : ℝ) ≤ m - 1 by linarith)]
  have hpoly : (((4 * d * (16 * d * m) + 3 : ℕ) : ℝ) ^ d) ≤
      Real.exp ((2 * (d : ℝ)) * Real.log (m : ℝ)) := by
    calc
      _ ≤ ((m : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase d
      _ = (m : ℝ) ^ (2 * d) := by rw [pow_mul]
      _ = _ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm0]
        congr 1
        push_cast
        ring
  have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlocal : Real.log (m : ℝ) / 2 ≤ Real.log (h2LocalScale m) := by
    rw [h2LocalScale, Real.log_div hm0.ne' (by norm_num)]
    change 2 * Real.log 16 ≤ Real.log (m : ℝ) at hshift
    linarith
  have hsq := sq_le_sq₀ (by positivity : 0 ≤ Real.log (m : ℝ) / 2)
    (by linarith : 0 ≤ Real.log (h2LocalScale m))
  have hsq' := hsq.mpr hlocal
  have hbudget : 16 * (d : ℝ) ≤ c * Real.log (m : ℝ) := by
    have h := (div_le_iff₀ hc).mp hlarge
    simpa only [Function.comp_apply, mul_comm] using h
  calc
    _ ≤ Real.exp ((2 * (d : ℝ)) * Real.log (m : ℝ)) *
        Real.exp (-c * Real.log (h2LocalScale m) ^ 2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp ((2 * (d : ℝ)) * Real.log (m : ℝ) -
        c * Real.log (h2LocalScale m) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hsq' hc.le,
        mul_le_mul_of_nonneg_right hbudget hlog0])

theorem h2_total_error_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (-(m : ℝ)) + Real.exp (-(c / 8) * Real.log (m : ℝ) ^ 2) ≤
        Real.exp (-(c / 16) * Real.log (m : ℝ) ^ 2) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [log_square_add_eventually_le_rpow (α := 1) (A := c / 8) (C := 0)
      (by norm_num) (by positivity),
    ht.eventually (eventually_ge_atTop (16 / c)), ht.eventually (eventually_ge_atTop 1)]
    with m hm hl h1
  simp only [add_zero, Real.rpow_one] at hm
  have he : Real.exp (-(m : ℝ)) ≤ Real.exp (-(c / 8) * Real.log (m : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlarge : 16 ≤ c * Real.log (m : ℝ) := by
    have h := (div_le_iff₀ hc).mp hl
    simpa only [Function.comp_apply, mul_comm] using h
  change 1 ≤ Real.log (m : ℝ) at h1
  have hb : 1 ≤ (c / 16) * Real.log (m : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hlarge (by linarith : 0 ≤ Real.log (m : ℝ))]
  have htwo : 2 ≤ Real.exp ((c / 16) * Real.log (m : ℝ) ^ 2) :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr hb)
  calc
    _ ≤ 2 * Real.exp (-(c / 8) * Real.log (m : ℝ) ^ 2) := by linarith
    _ ≤ Real.exp ((c / 16) * Real.log (m : ℝ) ^ 2) *
        Real.exp (-(c / 8) * Real.log (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- H2 alone supplies the geometric density input, at the strict smaller
scale m/16. In particular, no local-density estimate is an extra premise. -/
theorem UnitPoissonCountLaw.radial_density_eventually_of_h2
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 9 ≤ d) (p : H2DensityParameters)
    (hρ : 0 < p.radius) (hM : 0 < p.growth)
    (hvol : volume (ball (0 : Space d) p.radius) = d)
    (hε : 0 < p.exponent) (hε1 : p.exponent ≤ 1) (hcpos : 0 < p.tailConstant) :
    ∀ᶠ m : ℕ in atTop, ∀ start : Space d,
      H2DensityAtScale μ config p (h2LocalScale m) →
      Demon.radialDensityProbability μ config start p.cutoff (p.window (h2LocalScale m)) m
        p.radius p.growth H2DensityParameters.firstVolume p.largerVolume ≤
      ENNReal.ofReal (Real.exp (-(p.tailConstant / 16) * Real.log (m : ℝ) ^ 2)) := by
  have ht : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
  filter_upwards [h2_history_volume_eventually hd hρ.le hM,
    h2_covering_scale_eventually (by omega : 3 ≤ d) p.radius,
    p.window_local_spending_eventually hε.le hε1,
    ht.eventually (occupancyJumpEnvelope_eventually_exponential d),
    h2_grid_error_eventually d hcpos, h2_total_error_eventually hcpos,
    (p.window_local_tendsto hε).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1]
    with m hvolume hcover hspend hocc hgrid htotal hL hm start hH2
  have hm0 : 0 < m := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hR : 0 < Real.sqrt (h2LocalScale m) / d := by
    unfold h2LocalScale
    positivity
  have h := hProcess.radial_density_le_of_h2 hc (by omega) hH2 start
    (p.window (h2LocalScale m)) m (2 * m) (16 * d * m) (occupancyJumpRadius d (2 * m) p.radius)
    (by have := p.window_local_le_horizon hε.le hε1 hm; omega)
    hR hM.le (occupancyJumpRadius_pos d (by omega) hρ) hcover hvolume le_rfl
    (by omega) hspend (h2_inner_radius (by omega) _)
  have hocc' : occupancyJumpError d (2 * m) (occupancyJumpRadius d (2 * m) p.radius) ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ))) := by
    have heq : -((2 * m : ℕ) : ℝ) / 2 = -(m : ℝ) := by push_cast; ring
    rw [heq] at hocc
    apply (occupancyJumpError_le_envelope ?_).trans
      (ENNReal.ofReal_le_ofReal hocc)
    rw [occupancyJumpRadius_half_volume (by omega) (by omega) hvol,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    nlinarith [show (0 : ℝ) ≤ (2 * m : ℕ) by positivity]
  apply h.trans
  apply (add_le_add hocc' ?_).trans
    (show ENNReal.ofReal (Real.exp (-(m : ℝ))) +
        ENNReal.ofReal (Real.exp (-(p.tailConstant / 8) * Real.log (m : ℝ) ^ 2)) ≤ _ by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal htotal)
  rw [← ENNReal.ofReal_natCast (4 * d * (16 * d * m) + 3),
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hgrid

end Capacity

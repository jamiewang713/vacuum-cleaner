import Paper62.OrdinaryVariance
import Paper62.MidpointVariance
import Paper62.BrownianWindow
import Paper62.ClockDeviation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Normalized finite-time diffusion coefficients and Brownian rescaling in §2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Capacity.Paper62

/-- The paper's normalized coefficient β_m / a_d. -/
def normalizedDiffusion {d : ℕ} (W : Measure (Path d)) (m : ℕ) : ℝ :=
  Real.sqrt ((∫ v, ‖v m‖^2 ∂W)/m) / unitVolumeRadius d

theorem normalizedDiffusion_nonneg {d : ℕ} (W : Measure (Path d)) (m : ℕ) :
    0 ≤ normalizedDiffusion W m := div_nonneg (Real.sqrt_nonneg _) (unitVolumeRadius_pos d).le

theorem normalizedDiffusion_clock {d : ℕ} (W : Measure (Path d)) {b : ℕ} (hb : 0 < b) :
    (b : ℝ)*(normalizedDiffusion W b)^2 = (∫ v, ‖v b‖^2 ∂W)/(unitVolumeRadius d)^2 := by
  rw [normalizedDiffusion,div_pow,Real.sq_sqrt (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _))]
  field_simp

/-- A fixed compact interval contains all the base-horizon coefficients. -/
theorem normalized_diffusion_bounds_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ b : ℕ, 1 ≤ b → b ≤ baseHorizon α d →
      normalizedDiffusion (poissonGreedyLaw μ cfg 0) b ∈ Set.Icc (1/2) 2 := by
  obtain ⟨c,h₀,hc,hh,H⟩ := ordinary_diffusion_coefficient_through_base.{u}
  refine ⟨h₀,hh,?_⟩
  intro h₁ h₁p h₁le α hα hsmall
  have harg : Tendsto (fun d : ℕ => 1+2/(d : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  have hΓ : ContinuousAt Real.Gamma 1 := (Real.differentiableAt_Gamma (fun n => by
    linarith only [Nat.cast_nonneg (α := ℝ) n])).continuousAt
  have hlim : Tendsto (fun d : ℕ => Real.sqrt (Real.Gamma (1+2/(d : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp (hΓ.tendsto.comp harg))
  have hExp : Tendsto (fun d : ℕ => Real.exp (-c*d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_nhds (x := -c)).neg_mul_atTop (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)
  filter_upwards [H h₁ h₁p h₁le α hα hsmall,hlim.eventually (lt_mem_nhds (by norm_num : (3/4 : ℝ) < 1)),
    hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3/2)),
    hExp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/12))] with d hbound hlow hhigh herr
  intro Ω _ μ cfg hp b hb hN
  have ha := unitVolumeRadius_pos d
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hbound hp b hb hN)
  change 3/4 < Real.sqrt (Real.Gamma (1+2/(d : ℝ))) at hlow
  change Real.sqrt (Real.Gamma (1+2/(d : ℝ))) < 3/2 at hhigh
  change Real.exp (-c*d) < 1/12 at herr
  constructor
  · apply (le_div_iff₀ ha).mpr
    nlinarith only [h₁,mul_lt_mul_of_pos_left hlow ha,mul_lt_mul_of_pos_left herr ha]
  · apply (div_le_iff₀ ha).mpr
    nlinarith only [h₂,ha,mul_lt_mul_of_pos_left hhigh ha,mul_lt_mul_of_pos_left herr ha]

/-- Dividing space by β and multiplying time by β² preserves standard vector Brownian motion. -/
theorem standardBrownian_diffusion_rescale {d : ℕ} {Z : Type*} [MeasurableSpace Z] {M : Measure Z}
    {B : ℝ≥0 → Z → Space d} (hB : StandardBrownianMotion B M) {β : ℝ≥0} (hβ : 0 < β) :
    StandardBrownianMotion (fun t z => (β : ℝ)⁻¹ • B (β^2*t) z) M := by
  have hb : (β : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < β from hβ)
  refine ⟨fun t => (hB.measurable (β^2*t)).const_smul (β : ℝ)⁻¹,?_,?_,?_,?_⟩
  · exact (hB.gaussian.comp_right (fun t => β^2*t)).smul _
  · intro t
    rw [integral_smul,hB.mean,smul_zero]
  · intro i j s t
    change cov[fun z => (β : ℝ)⁻¹ * B (β^2*s) z i,fun z => (β : ℝ)⁻¹ * B (β^2*t) z j;M] = _
    rw [covariance_const_mul_left,covariance_const_mul_right,hB.covariance]
    have he : min (β^2*s) (β^2*t) = β^2*min s t :=
      (show Monotone (fun x : ℝ≥0 => β^2*x) from fun _ _ h => mul_le_mul_of_nonneg_left h zero_le).map_min.symm
    rw [he]
    split_ifs <;> simp [field]
  · exact hB.continuous_paths.mono fun z hz =>
      (hz.comp (show Continuous (fun t : ℝ≥0 => β^2*t) from continuous_const.mul continuous_id)).const_smul (β : ℝ)⁻¹

/-- A dimension-independent tail for the normalized Brownian maximum on
the same probability space as any pathwise continuous realization. -/
theorem brownian_slab_max_tail {d : ℕ} {Z : Type*} [MeasurableSpace Z] {M : Measure Z}
    {F : Z → BrownianTrajectory d} (hB : StandardBrownianMotion (fun t z => F z t) M)
    (hd : 0 < d) {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 ≤ p) :
    M {z | ∃ j ≤ m, Real.exp 1*(64*Real.sqrt (m*p)) < ‖(Real.sqrt d)⁻¹ • F z (j : ℕ)‖} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  let Q := M.map F
  have hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q :=
    standardBrownian_trajectory_law hB (fun z => (F z).continuous)
  have mF : Measurable F := measurable_trajectory hB.measurable
  let U := normalizedTrajectoryMaximum (d := d) (m : ℝ≥0)
  have mU : Measurable U := (continuous_trajectoryMaximum _).measurable.div_const _
  have hpp : 0 < p := by linarith
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h := brownian_forward_maximum_Lp hQ hd (m : ℝ≥0) hp
  simp only [NNReal.coe_natCast] at h
  have htail := exp_tail_of_Lp (f := U) mU.aestronglyMeasurable hpp (by positivity) h
  let A := {f : BrownianTrajectory d | Real.exp 1*(64*Real.sqrt (m*p)) < ‖U f‖}
  have mA : MeasurableSet A := measurableSet_lt measurable_const mU.norm
  apply (measure_mono (t := F ⁻¹' A) ?_).trans
    (by rwa [← Measure.map_apply mF mA] : M (F ⁻¹' A) ≤ ENNReal.ofReal (Real.exp (-p)))
  rintro z ⟨j,hj,hbad⟩
  have hle := ((F z).restrict (Icc 0 (m : ℝ≥0))).norm_coe_le_norm
    ⟨(j : ℝ≥0),zero_le,by exact_mod_cast hj⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_comm (Real.sqrt d)⁻¹,← div_eq_mul_inv] at hbad
  exact hbad.trans_le ((div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)).trans (Real.le_norm_self (U (F z))))

end Capacity.Paper62

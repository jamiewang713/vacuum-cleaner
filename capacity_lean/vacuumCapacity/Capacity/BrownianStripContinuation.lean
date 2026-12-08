import Capacity.BrownianTubeGeometry

/-! Uniform strip continuation from a compact set of interior starting
points. This replaces the use of killed-kernel positivity by explicit
independent short blocks, Gaussian density bounds, and a maximal inequality. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace Capacity

universe u

/-- On a compact positive time range, starting anywhere in `[b,3/4]`,
Brownian motion has a uniform positive probability of staying in `(0,4)`
and ending in `[2,3]`. The constant is chosen before the probability space,
the Brownian process, the starting point, and the duration. -/
theorem brownian_strip_continuation_uniform
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlohi : lo ≤ hi) {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ t, Measurable (B t)) →
      ∀ {x : ℝ}, b ≤ x → x ≤ 3 / 4 →
      ∀ {T : ℝ≥0}, lo ≤ T → T ≤ hi → c ≤ P.real (brownianStripEvent B x T) := by
  have hε : 0 < b / 8 := by positivity
  obtain ⟨N, hN, hn, he⟩ := brownian_tube_subdivision_parameters
    (hi := hi) (M := (3 : ℝ)) hlo hε hε
  let q := gaussianUnitDensityFloor * (b / 8) / ((N : ℝ) * Real.sqrt hi)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : (0 : ℝ) < hi := hlo.trans_le hlohi
  have hq : 0 < q := by
    dsimp only [q]
    exact div_pos (mul_pos gaussianUnitDensityFloor_pos hε)
      (mul_pos hNr (Real.sqrt_pos.mpr hhi))
  refine ⟨q ^ (N ^ 2), pow_pos hq _, ?_⟩
  intro Ω mΩ P B hB hBm x hbx hx T hloT hThi
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_continuous_version hB hBm
  have hv : |5 / 2 - x| ≤ (3 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hblocks := brownian_tube_blocks_lower hC hCm hCc hlo hloT hThi hε hε hv
    hN hn he (N ^ 2)
  change q ^ (N ^ 2) ≤ _ at hblocks
  have hsub : brownianTubeBlocks C (T / (N : ℝ≥0) ^ 2)
      ((5 / 2 - x) / (N : ℝ) ^ 2) ((b / 8) / (N : ℝ) ^ 2) (b / 8) (N ^ 2)
      ≤ᵐ[P] brownianStripEvent C x T := by
    filter_upwards [hC.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hzero
    intro hω
    change ω ∈ brownianTubeBlocks C (T / (N : ℝ≥0) ^ 2)
      ((5 / 2 - x) / (N : ℝ) ^ 2) ((b / 8) / (N : ℝ) ^ 2) (b / 8) (N ^ 2) at hω
    apply brownian_tube_blocks_imply_strip hb hbx hx (pow_pos hN 2) T hzero
    simpa only [Nat.cast_pow] using hω
  have hstrip : q ^ (N ^ 2) ≤ P.real (brownianStripEvent C x T) :=
    hblocks.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub))
  have hevents : brownianStripEvent C x T =ᵐ[P] brownianStripEvent B x T := by
    filter_upwards [heq] with ω hω
    change ((∀ s ∈ Icc 0 T, x + C s ω ∈ Ioo 0 4) ∧ x + C T ω ∈ Icc 2 3) =
      ((∀ s ∈ Icc 0 T, x + B s ω ∈ Ioo 0 4) ∧ x + B T ω ∈ Icc 2 3)
    simp only [hω]
  exact hstrip.trans_eq (measureReal_congr hevents)

end Capacity

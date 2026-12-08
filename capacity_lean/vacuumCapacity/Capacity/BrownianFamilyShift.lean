import Capacity.BrownianFamily

/-! Deterministic fresh vector blocks retain the standard Brownian law. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Subtracting the vector value at a deterministic time gives a fresh
standard Brownian family. Its law follows from Gaussian covariance. -/
theorem IsBrownianFamily.shift (hB : IsBrownianFamily B P) (t₀ : ℝ≥0) :
    IsBrownianFamily (fun i s ω ↦ B i (t₀ + s) ω - B i t₀ ω) P where
  gaussian := by
    classical
    apply hB.gaussian.of_isGaussianProcess
    intro q
    refine ⟨{(q.1, t₀ + q.2), (q.1, t₀)},
      { toFun z := z ⟨(q.1, t₀ + q.2), by simp⟩ - z ⟨(q.1, t₀), by simp⟩
        map_add' z w := by simp; ring
        map_smul' c z := by simp; ring }, ?_⟩
    intro ω
    rfl
  mean i s := by
    rw [integral_sub ((hB.coordinate i).toIsPreBrownianReal.integrable_eval _)
      ((hB.coordinate i).toIsPreBrownianReal.integrable_eval _), hB.mean, hB.mean, sub_self]
  covariance i j s t := by
    have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
    rw [covariance_fun_sub_fun_sub
      (hB.gaussian.hasGaussianLaw_eval (i, t₀ + s)).memLp_two
      (hB.gaussian.hasGaussianLaw_eval (i, t₀)).memLp_two
      (hB.gaussian.hasGaussianLaw_eval (j, t₀ + t)).memLp_two
      (hB.gaussian.hasGaussianLaw_eval (j, t₀)).memLp_two]
    simp only [hB.covariance]
    by_cases hij : i = j
    · simp only [if_pos hij, min_add_add_left, min_self,
        min_eq_right (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ s from zero_le)),
        min_eq_left (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ t from zero_le)),
        NNReal.coe_add]
      ring
    · simp [hij]
  cont i := by
    filter_upwards [hB.cont i] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const

end Capacity

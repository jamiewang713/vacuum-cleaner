import Capacity.GaussianTilt
import Mathlib.Probability.BrownianMotion.Basic

/-! The affine Brownian change of measure derived from finite Gaussian
laws. The drift is stopped at the tilting time, so the resulting process
is defined and Brownian on the entire nonnegative time axis. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Exponential tilting by the endpoint, with its covariance shift
subtracted, preserves every Brownian finite-dimensional distribution. -/
theorem brownian_endpoint_tilt_preBrownian
    (hB : IsPreBrownianReal B P) (a : ℝ) (T : ℝ≥0) :
    IsPreBrownianReal (fun s ω ↦ B s ω - a * (min s T : ℝ≥0))
      (P.tilted (fun ω ↦ a * B T ω)) where
  hasLaw I := by
    classical
    let J := insert T I
    let F : (J → ℝ) →L[ℝ] ((I → ℝ) × ℝ) :=
      { toFun z := (fun i ↦ z ⟨i, Finset.mem_insert_of_mem i.2⟩,
          z ⟨T, Finset.mem_insert_self T I⟩)
        map_add' z w := rfl
        map_smul' c z := rfl }
    have hjoint : HasGaussianLaw (fun ω ↦ (I.restrict (B · ω), B T ω)) P :=
      (hB.isGaussianProcess.hasGaussianLaw J).map_fun F
    have h := gaussian_tilt_pi_shift_law hjoint a
    simp only [Finset.restrict_def, hB.covariance_eval] at h
    have hm := (hB.hasLaw I).map_eq
    simp only [Finset.restrict_def] at hm
    rw [hm] at h
    exact h

/-- A Brownian endpoint tilt adds the deterministic drift
`a * min(s,T)`. This is a proved change-of-measure identity, with no
Girsanov or drifted-Brownian premise. -/
theorem brownian_endpoint_tilt
    (hB : IsBrownianReal B P) (a : ℝ) (T : ℝ≥0) :
    IsBrownianReal (fun s ω ↦ B s ω - a * (min s T : ℝ≥0))
      (P.tilted (fun ω ↦ a * B T ω)) where
  toIsPreBrownianReal := brownian_endpoint_tilt_preBrownian hB.toIsPreBrownianReal a T
  cont := by
    filter_upwards [(tilted_absolutelyContinuous P (fun ω ↦ a * B T ω)).ae_le hB.cont]
      with ω hω
    exact hω.sub (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

end Capacity

import Capacity.ThickeningKernel

/-! H1 with its spatial decay retained, for arbitrary (possibly unbounded) obstacles.
The error is an explicit integral over the original sqrt(d)-thickening. No volume-growth,
localization, or remote-avoidance hypothesis is added. These estimates alone do not assert
that the remote-history contribution is small. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

def spatialTransitionKernel (d t : ℕ) (u z : Space d) : ℝ≥0∞ :=
  min (ENNReal.ofReal (timeDecay d t))
    ((ENNReal.ofReal (dist z u)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))

theorem H1.transition_ball_le_spatial_kernel {d : ℕ}
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u z : Space d) :
    transitionLaw law t u (ball z (Real.sqrt d)) ≤
      ENNReal.ofReal C * spatialTransitionKernel d t u z := by
  rw [transitionLaw_apply _ _ _ measurableSet_ball]
  exact hH1 t ht htT u z

/-- Two local averaging steps preserve H1's spatial dependence. In particular the
right side can be estimated shell by shell for a full, nonlocalized history. -/
theorem H1.transition_cthickening_le_spatial_integral {d : ℕ} (hd : 0 < d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (A : Set (Space d)) {s : ℝ} (hs : 0 ≤ s) :
    transitionLaw law t u (cthickening s A) ≤
      ∫⁻ z in cthickening (Real.sqrt d) A,
        ∫⁻ w in ball z (s + 3 * Real.sqrt d),
          ENNReal.ofReal C * spatialTransitionKernel d t u w := by
  let : IsProbabilityMeasure (transitionLaw law t u) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable
  apply (measure_cthickening_le_lintegral_ball hd (transitionLaw law t u) A hs).trans
  apply lintegral_mono
  intro z
  have havg := measure_ball_le_lintegral_sqrt_dim_ball hd
    (transitionLaw law t u) z (s + 2 * Real.sqrt d)
  rw [show s + 2 * Real.sqrt d + Real.sqrt d = s + 3 * Real.sqrt d by ring] at havg
  exact havg.trans (lintegral_mono (fun w => hH1.transition_ball_le_spatial_kernel ht htT u w))

end Capacity

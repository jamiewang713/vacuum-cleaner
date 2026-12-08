import Capacity.SpatialThickeningKernel

/-! Quantitative spatial decay for a separated piece of the thickened history.
This is the estimate to apply to individual distant shells. The volume and separation
premises are deterministic geometry, not assertions about the stopped Poisson history. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

theorem spatialTransitionKernel_le_of_dist {d t : ℕ} (hd : 0 < d)
    (u w : Space d) {b : ℝ} (hb : 0 < b) (hsep : b ≤ dist w u) :
    spatialTransitionKernel d t u w ≤
      min (ENNReal.ofReal (timeDecay d t))
        ((ENNReal.ofReal b) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ)))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hsmall : 2 / (100 * (d : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mpr
    nlinarith
  have hexp : -(d : ℝ) + 2 / (100 * (d : ℝ)) ≤ 0 := by linarith
  unfold spatialTransitionKernel
  apply min_le_min le_rfl
  rw [ENNReal.ofReal_rpow_of_pos (hb.trans_le hsep), ENNReal.ofReal_rpow_of_pos hb]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hb hsep hexp)

/-- A shell at thickened distance at least D uses the spatial H1 factor (D/2)^(-d+2xi).
The displayed volume of the averaging ball is exact; no dimension-dependent factor is hidden. -/
theorem H1.transition_cthickening_far_le {d : ℕ} (hd : 0 < d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (B : Set (Space d)) {s D : ℝ}
    (hs : 0 ≤ s) (hD : 0 < D) (hmargin : 2 * (s + 3 * Real.sqrt d) ≤ D)
    (hsep : ∀ z ∈ cthickening (Real.sqrt d) B, D ≤ dist z u) :
    transitionLaw law t u (cthickening s B) ≤
      (ENNReal.ofReal C * min (ENNReal.ofReal (timeDecay d t))
        ((ENNReal.ofReal (D / 2)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))) *
        volume (ball (0 : Space d) (s + 3 * Real.sqrt d)) *
          volume (cthickening (Real.sqrt d) B) := by
  let S := s + 3 * Real.sqrt d
  let K := ENNReal.ofReal C * min (ENNReal.ofReal (timeDecay d t))
    ((ENNReal.ofReal (D / 2)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))
  apply (hH1.transition_cthickening_le_spatial_integral hd ht htT u B hs).trans
  calc
    _ ≤ ∫⁻ _z in cthickening (Real.sqrt d) B, K * volume (ball (0 : Space d) S) := by
      apply setLIntegral_mono measurable_const
      intro z hz
      have hinner : (∫⁻ w in ball z S, ENNReal.ofReal C * spatialTransitionKernel d t u w) ≤
          ∫⁻ _w in ball z S, K := by
        apply setLIntegral_mono measurable_const
        intro w hw
        have hdist : D / 2 ≤ dist w u := by
          have hzD := hsep z hz
          have hwz := mem_ball.mp hw
          have htri := dist_triangle z w u
          rw [dist_comm z w] at htri
          change dist w z < s + 3 * Real.sqrt d at hwz
          linarith
        exact mul_le_mul_right (spatialTransitionKernel_le_of_dist hd u w (by positivity) hdist) _
      calc
        _ ≤ _ := hinner
        _ = K * volume (ball (0 : Space d) S) := by
          simp only [lintegral_const, Measure.restrict_apply_univ, volume_ball_center_eq z S]
    _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ]; rfl

end Capacity

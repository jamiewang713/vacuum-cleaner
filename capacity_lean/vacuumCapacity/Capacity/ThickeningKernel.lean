import Capacity.HeavinessDiagnostic

/-! A transition estimate for enlarged obstacles from their retained sqrt(d)-thickened volume.

The proof averages over a ball around a nearby obstacle point and uses Tonelli. It keeps the
cost of enlarging the obstacle explicit, instead of assuming an unjustified volume comparison.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem one_le_volume_thickening_inter_ball {d : ℕ} (hd : 0 < d)
    (A : Set (Space d)) {s : ℝ} (hs : 0 ≤ s) {z : Space d}
    (hz : z ∈ cthickening s A) :
    1 ≤ volume (cthickening (Real.sqrt d) A ∩ ball z (s + 2 * Real.sqrt d)) := by
  have hδ : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hz' : z ∈ thickening (s + Real.sqrt d) A :=
    cthickening_subset_thickening' (by linarith) (by linarith) A hz
  obtain ⟨a, ha, hza⟩ := mem_thickening_iff.mp hz'
  have hsub : ball a (Real.sqrt d) ⊆
      cthickening (Real.sqrt d) A ∩ ball z (s + 2 * Real.sqrt d) := by
    intro w hw
    refine ⟨mem_cthickening_of_dist_le w a _ A ha (mem_ball.mp hw).le, ?_⟩
    have htriangle := dist_triangle w a z
    have haw : dist w a < Real.sqrt d := mem_ball.mp hw
    rw [dist_comm a z] at htriangle
    change dist w z < s + 2 * Real.sqrt d
    linarith
  exact (one_le_volume_sqrt_dim_ball hd a).trans (measure_mono hsub)

theorem measure_set_le_lintegral_ball {d : ℕ}
    (ν : Measure (Space d)) [SFinite ν] {E : Set (Space d)} (hE : MeasurableSet E)
    (F : Set (Space d)) (R : ℝ)
    (hmass : ∀ z ∈ E, 1 ≤ volume (F ∩ ball z R)) :
    ν E ≤ ∫⁻ u in F, ν (ball u R) := by
  classical
  have hinner (z : Space d) :
      (∫⁻ u in F, (ball z R).indicator (1 : Space d → ℝ≥0∞) u) =
        volume (F ∩ ball z R) := by
    rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_comm]
  have hmeas : Measurable (fun p : Space d × Space d =>
      (ball p.1 R).indicator (1 : Space d → ℝ≥0∞) p.2) := by
    change Measurable ({p : Space d × Space d | dist p.2 p.1 < R}.indicator 1)
    exact measurable_const.indicator (measurableSet_lt (by fun_prop) measurable_const)
  calc
    _ = ∫⁻ z, E.indicator (1 : Space d → ℝ≥0∞) z ∂ν :=
      (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ z, (∫⁻ u in F, (ball z R).indicator (1 : Space d → ℝ≥0∞) u) ∂ν := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [hinner z]
      by_cases hz : z ∈ E
      · simpa only [indicator_of_mem hz, Pi.one_apply] using
          hmass z hz
      · simp only [indicator_of_notMem hz, zero_le]
    _ = ∫⁻ u in F, ∫⁻ z, (ball z R).indicator (1 : Space d → ℝ≥0∞) u ∂ν :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ u in F, ν (ball u R) := by
      apply lintegral_congr
      intro u
      rw [← lintegral_indicator_one measurableSet_ball]
      apply lintegral_congr
      intro z
      simp only [indicator_apply, Pi.one_apply, mem_ball, dist_comm]

/-- Spatially weighted version: retain the centers of the averaging balls. -/
theorem measure_cthickening_le_lintegral_ball {d : ℕ} (hd : 0 < d)
    (ν : Measure (Space d)) [SFinite ν] (A : Set (Space d)) {s : ℝ} (hs : 0 ≤ s) :
    ν (cthickening s A) ≤
      ∫⁻ z in cthickening (Real.sqrt d) A, ν (ball z (s + 2 * Real.sqrt d)) :=
  measure_set_le_lintegral_ball ν isClosed_cthickening.measurableSet _ _
    (fun _ hz => one_le_volume_thickening_inter_ball hd A hs hz)

theorem measure_cthickening_le_of_ball_bound {d : ℕ} (hd : 0 < d)
    (ν : Measure (Space d)) [SFinite ν] (A : Set (Space d)) {s : ℝ} (hs : 0 ≤ s)
    (K : ℝ≥0∞) (hball : ∀ z, ν (ball z (s + 2 * Real.sqrt d)) ≤ K) :
    ν (cthickening s A) ≤ K * volume (cthickening (Real.sqrt d) A) := by
  calc
    _ ≤ ∫⁻ z in cthickening (Real.sqrt d) A, ν (ball z (s + 2 * Real.sqrt d)) :=
      measure_cthickening_le_lintegral_ball hd ν A hs
    _ ≤ ∫⁻ _z in cthickening (Real.sqrt d) A, K := lintegral_mono hball
    _ = _ := by simp

theorem measure_ball_le_lintegral_sqrt_dim_ball {d : ℕ} (hd : 0 < d)
    (ν : Measure (Space d)) [SFinite ν] (z : Space d) (R : ℝ) :
    ν (ball z R) ≤ ∫⁻ u in ball z (R + Real.sqrt d), ν (ball u (Real.sqrt d)) := by
  apply measure_set_le_lintegral_ball ν measurableSet_ball
  intro w hw
  have hsub : ball w (Real.sqrt d) ⊆ ball z (R + Real.sqrt d) := by
    intro u hu
    have htriangle := dist_triangle u w z
    have huw := mem_ball.mp hu
    have hwz := mem_ball.mp hw
    change dist u z < R + Real.sqrt d
    linarith
  rw [inter_eq_right.mpr hsub]
  exact one_le_volume_sqrt_dim_ball hd w

theorem measure_ball_le_sqrt_dim_bound {d : ℕ} (hd : 0 < d)
    (ν : Measure (Space d)) (z : Space d) (R : ℝ) (K : ℝ≥0∞)
    (hball : ∀ u, ν (ball u (Real.sqrt d)) ≤ K) :
    ν (ball z R) ≤ ((⌊2 * R⌋₊ + 1) ^ d : ℕ) * K := by
  have hsub : ball z R ⊆ closedCube z (2 * R) := by
    intro w hw i
    have hcoord : |w i - z i| ≤ ‖w - z‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) i
    have hdist : ‖w - z‖ < R := by simpa only [mem_ball, dist_eq_norm] using hw
    change |w i - z i| ≤ 2 * R / 2
    linarith
  exact (measure_mono hsub).trans (measure_closedCube_le_ball_bound hd ν z (2 * R) K hball)

theorem H1.transition_cthickening_le {d : ℕ} (hd : 0 < d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (A : Set (Space d)) {s : ℝ} (hs : 0 ≤ s) :
    transitionLaw law t u (cthickening s A) ≤
      (((⌊2 * (s + 2 * Real.sqrt d)⌋₊ + 1) ^ d : ℕ) *
        (ENNReal.ofReal C * ENNReal.ofReal (timeDecay d t))) *
          volume (cthickening (Real.sqrt d) A) := by
  let : IsProbabilityMeasure (transitionLaw law t u) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable
  apply measure_cthickening_le_of_ball_bound hd (transitionLaw law t u) A hs
  intro z
  exact measure_ball_le_sqrt_dim_bound hd _ z _ _ (hH1.transition_ball_le ht htT u)

end Capacity

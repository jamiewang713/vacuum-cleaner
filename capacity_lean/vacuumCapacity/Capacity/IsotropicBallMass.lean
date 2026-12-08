import Capacity.PoissonPathIsotropy
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A spatial ball estimate from orthogonal invariance alone. Averaging over
a radial band bounds a ball's probability by a ratio of Euclidean volumes.
The original cleaner satisfies the invariance premise at every time. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

def OrthogonallyInvariant {d : ℕ} (ν : Measure (Space d)) : Prop :=
  ∀ T : Space d ≃ₗᵢ[ℝ] Space d, ν.map T = ν

theorem UnitPoissonCountLaw.transitionLaw_orthogonallyInvariant {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (n : ℕ) :
    OrthogonallyInvariant (transitionLaw (poissonGreedyLaw μ config) n 0) := by
  intro T
  simpa only [map_zero] using hProcess.transitionLaw_isometry hd T 0 n

theorem OrthogonallyInvariant.ball_eq_of_norm_eq {d : ℕ} {ν : Measure (Space d)}
    (hν : OrthogonallyInvariant ν) {u v : Space d} (huv : ‖u‖ = ‖v‖) (r : ℝ) :
    ν (ball u r) = ν (ball v r) := by
  let T := (ℝ ∙ (u - v))ᗮ.reflection
  have hT : T u = v := Submodule.reflection_sub huv
  have hpre : T ⁻¹' ball v r = ball u r := by
    rw [← hT]
    exact T.isometry.preimage_ball u r
  calc
    _ = ν (T ⁻¹' ball v r) := congrArg ν hpre.symm
    _ = (ν.map T) (ball v r) := (Measure.map_apply T.continuous.measurable measurableSet_ball).symm
    _ = _ := by rw [hν T]

theorem exists_same_norm_near {d : ℕ} (u z : Space d) :
    ∃ v : Space d, ‖v‖ = ‖u‖ ∧ dist v z = |‖z‖ - ‖u‖| := by
  by_cases hz : z = 0
  · subst z
    refine ⟨u, rfl, ?_⟩
    simp
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let v : Space d := (‖u‖ / ‖z‖) • z
    refine ⟨v, ?_, ?_⟩
    · simp only [v, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg u) (norm_nonneg z))]
      exact div_mul_cancel₀ _ hn
    · have heq : v - z = (‖u‖ / ‖z‖ - 1) • z := by dsimp [v]; module
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
      calc
        _ = |(‖u‖ / ‖z‖ - 1) * ‖z‖| := by rw [abs_mul, abs_norm]
        _ = |‖u‖ - ‖z‖| := by rw [sub_mul, div_mul_cancel₀ _ hn, one_mul]
        _ = _ := abs_sub_comm _ _

def radialBand {d : ℕ} (R r : ℝ) : Set (Space d) := {z | |‖z‖ - R| < r}

theorem measurableSet_radialBand {d : ℕ} (R r : ℝ) :
    MeasurableSet (radialBand (d := d) R r) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem OrthogonallyInvariant.ball_le_nearby_band {d : ℕ} {ν : Measure (Space d)}
    (hν : OrthogonallyInvariant ν) (u z : Space d) (r : ℝ)
    (hz : z ∈ radialBand ‖u‖ r) : ν (ball u r) ≤ ν (ball z (2 * r)) := by
  obtain ⟨v, hv, hdist⟩ := exists_same_norm_near u z
  rw [hν.ball_eq_of_norm_eq hv.symm r]
  apply measure_mono
  intro x hx
  have hx' := mem_ball.mp hx
  have hdist' : dist v z < r := by rw [hdist]; exact hz
  have htri := dist_triangle x v z
  change dist x z < 2 * r
  linarith

theorem lintegral_measure_ball {d : ℕ} (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (r : ℝ) : (∫⁻ z : Space d, ν (ball z r)) = volume (ball (0 : Space d) r) := by
  have hm : Measurable (fun p : Space d × Space d =>
      (ball p.1 r).indicator (1 : Space d → ℝ≥0∞) p.2) := by
    change Measurable ({p : Space d × Space d | dist p.2 p.1 < r}.indicator 1)
    exact measurable_const.indicator (measurableSet_lt (by fun_prop) measurable_const)
  calc
    _ = ∫⁻ z : Space d, ∫⁻ y, (ball z r).indicator (1 : Space d → ℝ≥0∞) y ∂ν := by
      simp only [lintegral_indicator_one measurableSet_ball]
    _ = ∫⁻ y, (∫⁻ z : Space d, (ball z r).indicator (1 : Space d → ℝ≥0∞) y ∂volume) ∂ν :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, volume (ball y r) ∂ν := by
      apply lintegral_congr
      intro y
      rw [← lintegral_indicator_one measurableSet_ball]
      apply lintegral_congr
      intro z
      simp only [indicator_apply, Pi.one_apply, mem_ball, dist_comm]
    _ = _ := by simp only [Measure.addHaar_ball_center volume]; simp

theorem OrthogonallyInvariant.ball_mul_radialBand_le {d : ℕ} {ν : Measure (Space d)}
    [IsProbabilityMeasure ν] (hν : OrthogonallyInvariant ν) (u : Space d) (r : ℝ) :
    ν (ball u r) * volume (radialBand (d := d) ‖u‖ r) ≤
      volume (ball (0 : Space d) (2 * r)) := by
  calc
    _ = ∫⁻ _z in radialBand (d := d) ‖u‖ r, ν (ball u r) := by simp
    _ ≤ ∫⁻ z in radialBand (d := d) ‖u‖ r, ν (ball z (2 * r)) := by
      apply setLIntegral_mono' (measurableSet_radialBand ‖u‖ r)
      intro z hz
      exact hν.ball_le_nearby_band u z r hz
    _ ≤ ∫⁻ z : Space d, ν (ball z (2 * r)) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_measure_ball ν (2 * r)

theorem radialBand_volume_ne_zero {d : ℕ} (u : Space d) {r : ℝ} (hr : 0 < r) :
    volume (radialBand (d := d) ‖u‖ r) ≠ 0 := by
  have hsub : ball u r ⊆ radialBand ‖u‖ r := by
    intro z hz
    exact (abs_norm_sub_norm_le z u).trans_lt (mem_ball.mp hz)
  exact ne_of_gt ((measure_ball_pos volume u hr).trans_le (measure_mono hsub))

theorem radialBand_volume_ne_top {d : ℕ} (u : Space d) (r : ℝ) :
    volume (radialBand (d := d) ‖u‖ r) ≠ ∞ := by
  have hsub : radialBand (d := d) ‖u‖ r ⊆ ball (0 : Space d) (‖u‖ + r) := by
    intro z hz
    have h := (le_abs_self (‖z‖ - ‖u‖)).trans_lt hz
    simpa only [mem_ball, dist_zero_right] using (show ‖z‖ < ‖u‖ + r by linarith)
  exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)

theorem OrthogonallyInvariant.ball_le_radialBand_ratio {d : ℕ} {ν : Measure (Space d)}
    [IsProbabilityMeasure ν] (hν : OrthogonallyInvariant ν) (u : Space d)
    {r : ℝ} (hr : 0 < r) :
    ν (ball u r) ≤ volume (ball (0 : Space d) (2 * r)) /
      volume (radialBand (d := d) ‖u‖ r) := by
  exact (ENNReal.le_div_iff_mul_le (Or.inl (radialBand_volume_ne_zero u hr))
    (Or.inl (radialBand_volume_ne_top u r))).mpr (hν.ball_mul_radialBand_le u r)

end Capacity

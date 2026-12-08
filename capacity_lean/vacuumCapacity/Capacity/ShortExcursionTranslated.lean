import Capacity.ShortExcursion
import Capacity.PoissonTranslation

/-! The corrected floor(r^2/d^2) statement for arbitrary ball centers. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

theorem UnitPoissonCountLaw.shortBallExcursion_translation
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (x z : Space d) (r : ℝ) (n : ℕ) :
    poissonGreedyLaw μ config z (shortBallExcursion x r n) =
      poissonGreedyLaw μ config (z - x) (shortBallExcursion 0 r n) := by
  rw [congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw z,
    congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw (z - x)]
  unfold translatedFreshLaw
  rw [Measure.map_apply (by fun_prop) (measurableSet_shortBallExcursion x r n),
    Measure.map_apply (by fun_prop) (measurableSet_shortBallExcursion 0 r n)]
  congr 1
  ext v
  have hball (k : ℕ) (s : ℝ) : z + v k ∈ ball x s ↔ z - x + v k ∈ ball 0 s := by
    simp only [mem_ball, dist_eq_norm, sub_zero]
    have h : z + v k - x = z - x + v k := by abel
    rw [h]
  simp only [mem_preimage, shortBallExcursion, mem_ofPred_eq, hball]

/-- The exact corrected short-confinement lemma: r=exp(sqrt(d)), duration
floor((r/d)^2), probability at least c/r, and all centers and starts.
The sole stochastic assumption is the defining unit Poisson count law. -/
theorem short_confinement_corrected_duration :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (config : Ω → Configuration d),
      UnitPoissonCountLaw μ config → ∀ x z : Space d, z ∈ ball x (shortScaleRadius d) →
        ENNReal.ofReal (c / shortScaleRadius d) ≤
          poissonGreedyLaw μ config z
            (shortBallExcursion x (shortScaleRadius d) (shortExcursionDuration d (shortScaleRadius d))) := by
  obtain ⟨c, hc, hconf⟩ := short_confinement_eventually
  refine ⟨c, hc, ?_⟩
  have hdepth := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp shortScaleDepth_tendsto
  filter_upwards [hconf, hdepth.eventually_ge_atTop 2] with d hd hdepth Ω _ μ config hProcess x z hz
  rw [hProcess.shortBallExcursion_translation]
  exact hd μ config hProcess (shortExcursionDuration d (shortScaleRadius d))
    (shortExcursionDuration_ge_half hdepth) (shortExcursionDuration_le d (shortScaleRadius d))
    (z - x) (by simpa only [mem_ball, dist_eq_norm] using hz)

end Capacity

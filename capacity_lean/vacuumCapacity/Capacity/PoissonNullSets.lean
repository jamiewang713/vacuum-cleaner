import Capacity.GreedyMeasurability
import Capacity.PoissonInfinitude
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-! The Poisson configuration and every positive-time greedy endpoint avoid deterministic
Lebesgue-null sets. These facts follow from the original count laws; no exploration law or
transition-density hypothesis is used. In particular endpoint laws are absolutely continuous.
-/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

theorem UnitPoissonCountLaw.disjoint_null_window_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : PoissonWindow d)
    (hzero : volume E.1 = 0) : ∀ᵐ ω ∂μ, Disjoint (config ω).1 E.1 := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hnull : NullMeasurableSet {ω | configurationCount E (config ω) = 0} μ :=
    (hProcess.count_law E).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hprob : μ {ω | configurationCount E (config ω) = 0} = 1 := by
    rw [poisson_zero_probability (hProcess.count_law E)]
    simp [poissonWindowRate, hzero]
  have hae : ∀ᵐ ω ∂μ, configurationCount E (config ω) = 0 :=
    (mem_ae_iff_prob_eq_one₀ hnull).mpr hprob
  filter_upwards [hae] with ω hω
  exact (configurationCount_eq_zero_iff E (config ω)).mp hω

theorem UnitPoissonCountLaw.disjoint_null_set_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) {E : Set (Space d)}
    (hE : MeasurableSet E) (hzero : volume E = 0) :
    ∀ᵐ ω ∂μ, Disjoint (config ω).1 E := by
  let F : ℕ → PoissonWindow d := fun n =>
    ⟨E ∩ ball 0 (n : ℝ), hE.inter isOpen_ball.measurableSet,
      isBounded_ball.subset inter_subset_right⟩
  have hF : ∀ n, ∀ᵐ ω ∂μ, Disjoint (config ω).1 (F n).1 := fun n =>
    hProcess.disjoint_null_window_ae (F n) (measure_mono_null inter_subset_left hzero)
  filter_upwards [ae_all_iff.mpr hF] with ω hω
  apply Set.disjoint_left.mpr
  intro x hx hxE
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : Space d))
  exact Set.disjoint_left.mp (hω n) hx ⟨hxE, hn⟩

theorem UnitPoissonCountLaw.greedyPath_avoids_null_set_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Ω → Space d)
    {E : Set (Space d)} (hE : MeasurableSet E) (hzero : volume E = 0) :
    ∀ᵐ ω ∂μ, ∀ n, greedyPath (config ω).1 (start ω) (n + 1) ∉ E := by
  filter_upwards [hProcess.greedy_steps_ae hd start,
    hProcess.disjoint_null_set_ae hE hzero] with ω hsteps hdisj
  intro n hn
  exact Set.disjoint_left.mp hdisj (hsteps n).1 hn

theorem UnitPoissonCountLaw.greedy_endpoint_absolutelyContinuous {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Space d) (n : ℕ) :
    Measure.map (fun ω => greedyPath (config ω).1 start (n + 1)) μ ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hzero
  have hm : AEMeasurable (fun ω => greedyPath (config ω).1 start (n + 1)) μ :=
    (measurable_pi_apply (n + 1)).comp_aemeasurable (hProcess.greedyPath_aemeasurable start)
  rw [Measure.map_apply_of_aemeasurable hm hE]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hProcess.greedyPath_avoids_null_set_ae hd (fun _ => start) hE hzero] with ω hω
  exact hω n

end Capacity

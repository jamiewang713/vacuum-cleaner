import Capacity.PrefixConcatenation
import Capacity.NaturalRestart

/-! The existing Poisson fill-in construction satisfies the law requirements of
`PrefixConcatenationEstimate`. Its quantitative displacement tail is NOT proved.
The completion wrapper below uses only the original Poisson count laws.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity

def naturalPrefixCoupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (start : Space d) (n : ℕ) :
    Measure (Path d × Path d) :=
  (μ.prod μ).map (fun p : Ω × Ω =>
    (greedyPath (config p.1).1 start, restartIncrements start n (config p.1, config p.2)))

theorem UnitPoissonCountLaw.naturalPrefixCoupling_law_of_measurable
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    PrefixConcatenationLaw (poissonGreedyLaw μ config) start n
      (naturalPrefixCoupling μ config start n) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hx : Measurable (fun ω => greedyPath (config ω).1 start) :=
    measurable_greedyPath hc measurable_const
  have hm : Measurable (fun p : Ω × Ω =>
      (greedyPath (config p.1).1 start, restartIncrements start n (config p.1, config p.2))) :=
    (hx.comp measurable_fst).prodMk ((measurable_restartIncrements start n).comp
      ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · change ((μ.prod μ).map _).map Prod.fst = _
    calc
      _ = ((μ.prod μ).map Prod.fst).map (fun ω => greedyPath (config ω).1 start) := by
        rw [Measure.map_map measurable_fst hm, Measure.map_map hx measurable_fst]
        rfl
      _ = _ := by simp only [Measure.map_fst_prod, measure_univ, one_smul, poissonGreedyLaw]
  · have hp : Measurable (fun p : Path d × Path d => (freezePath n p.1, p.2)) :=
      ((measurable_freezePath n).comp measurable_fst).prodMk measurable_snd
    change ((μ.prod μ).map _).map _ = _
    rw [Measure.map_map hp hm]
    change (μ.prod μ).map (fun p : Ω × Ω =>
      (greedyPrefix start n (config p.1), restartIncrements start n (config p.1, config p.2))) = _
    rw [hProcess.restart_increments_joint_law_of_measurable hc hd start n]
    congr 1
    rw [poissonGreedyLaw, Measure.map_map (measurable_freezePath n) hx]
    rfl

/-- Completing the sample space does not change the original fresh path law. -/
theorem UnitPoissonCountLaw.poissonGreedyLaw_completion
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) :
    poissonGreedyLaw μ.completion (fun ω : NullMeasurableSpace Ω μ => config ω) =
      poissonGreedyLaw μ config := by
  funext start
  apply Measure.ext
  intro B hB
  have hp : Measurable (fun ω : NullMeasurableSpace Ω μ =>
      greedyPath (config ω).1 start) :=
    @measurable_greedyPath d Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)))
      config hProcess.configuration_measurable_completion (fun _ => start) measurable_const
  change (μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
    greedyPath (config ω).1 start)) B =
      (μ.map (fun ω : Ω => greedyPath (config ω).1 start)) B
  rw [Measure.map_apply hp hB, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable start) hB]
  rfl

/-- Original-model existence of an exactly preserved prefix with an independent
fresh suffix. No H1, H2, Brownian input, or quantitative coupling premise is used.
This proves the law requirements ONLY, not the displacement bound in the target. -/
theorem UnitPoissonCountLaw.exists_prefixConcatenationLaw
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) :
    ∃ γ : Measure (Path d × Path d),
      PrefixConcatenationLaw (poissonGreedyLaw μ config) start n γ := by
  have h := hProcess.completion.naturalPrefixCoupling_law_of_measurable
    hProcess.configuration_measurable_completion hd start n
  rw [hProcess.poissonGreedyLaw_completion] at h
  exact ⟨_, h⟩

/-- The abstract join is exactly the already formalized natural restart.
This identity does not assert that either path has a small discrepancy. -/
theorem prefixJoin_naturalRestart {d : ℕ} (start : Space d) (n : ℕ)
    (q : Configuration d × Configuration d) :
    prefixJoin n (greedyPath q.1.1 start, restartIncrements start n q) =
      restartJoined start n q := by
  funext k
  by_cases hk : k ≤ n
  · simp only [prefixJoin, restartJoined, if_pos hk]
  · simp only [prefixJoin, restartJoined, if_neg hk, restartIncrements]
    abel

end Capacity

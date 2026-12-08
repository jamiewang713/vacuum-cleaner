import Capacity.GreedyMeasurability
import Capacity.BufferedLastExit

/-! The fresh path law induced by the actual Poisson configuration, and transfer of H1
last-exit bounds back to that probability space. Measurability and total mass one are
derived from the original count laws, rather than added as model assumptions. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace Capacity

def poissonGreedyLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) : Parameters.FreshLaw d :=
  fun start => μ.map (fun ω => greedyPath (config ω).1 start)

theorem UnitPoissonCountLaw.greedyPath_hasLaw {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (start : Space d) :
    HasLaw (fun ω => greedyPath (config ω).1 start) (poissonGreedyLaw μ config start) μ :=
  ⟨hProcess.greedyPath_aemeasurable start, rfl⟩

theorem UnitPoissonCountLaw.greedyLaw_isProbabilityMeasure {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (start : Space d) :
    IsProbabilityMeasure (poissonGreedyLaw μ config start) :=
  (hProcess.greedyPath_hasLaw start).isProbabilityMeasure_iff.mp hProcess.isProbabilityMeasure

theorem UnitPoissonCountLaw.nonheavy_lastExit_upper_tail {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (p : Parameters d) (hp : p.AdmissibleScales)
    {C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) p.T C) (start : Space d)
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    (E : Set (Space d)) (hmE : MeasurableSet E) (hE : E ⊆ cthickening p.L A)
    {H : ℕ} (hH : (H : ℝ) < p.T) :
    μ {ω | ⌊p.r ^ 2 / 2⌋₊ < lastExitWithin (greedyPath (config ω).1 start) E H} ≤
      ENNReal.ofReal C * ENNReal.ofReal
        (bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d) := by
  let := hProcess.greedyLaw_isProbabilityMeasure start
  rw [(hProcess.greedyPath_hasLaw start).measure_eq
    (measurableSet_lt measurable_const (measurable_lastExitWithin hmE H))]
  exact p.nonheavy_finite_lastExit_upper_tail hp hH1 start hA hn E hE hH

end Capacity

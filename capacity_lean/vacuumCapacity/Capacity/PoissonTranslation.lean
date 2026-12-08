import Capacity.GreedyTranslation
import Capacity.PoissonLawUniqueness
import Capacity.GreedyPathLaw
import Capacity.KernelCrowdingBound
import Mathlib.MeasureTheory.Group.Measure

/-! Translation invariance of the Poisson count laws and the actual cleaner's fresh path
law. The proof uses uniqueness derived from the original count specification. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace Capacity

def translateConfiguration {d : ℕ} (a : Space d) (q : Configuration d) : Configuration d :=
  ⟨(fun y => a + y) '' q.1, q.2.translate a⟩

def translatedWindowPreimage {d : ℕ} (a : Space d) (E : PoissonWindow d) : PoissonWindow d :=
  ⟨(fun y => a + y) ⁻¹' E.1, E.2.1.preimage (by fun_prop), by
    obtain ⟨r, hr⟩ := E.2.2.subset_closedBall (0 : Space d)
    apply (isBounded_closedBall (x := -a) (r := r)).subset
    intro y hy
    have h := hr hy
    simpa [mem_closedBall, dist_eq_norm, add_comm] using h⟩

theorem configurationCount_translate {d : ℕ} (a : Space d) (E : PoissonWindow d)
    (q : Configuration d) :
    configurationCount E (translateConfiguration a q) =
      configurationCount (translatedWindowPreimage a E) q := by
  change (((fun y => a + y) '' q.1) ∩ E.1).ncard =
    (q.1 ∩ ((fun y => a + y) ⁻¹' E.1)).ncard
  rw [← image_inter_preimage, ncard_image_of_injective _ (fun _ _ h => add_left_cancel h)]

theorem poissonWindowRate_translatedWindowPreimage {d : ℕ} (a : Space d) (E : PoissonWindow d) :
    poissonWindowRate (translatedWindowPreimage a E) = poissonWindowRate E := by
  unfold poissonWindowRate translatedWindowPreimage
  rw [measure_preimage_add]

theorem measurable_translateConfiguration {d : ℕ} (a : Space d) :
    Measurable (translateConfiguration a) := by
  apply (measurable_configuration_iff _).mpr
  intro E
  simp_rw [configurationCount_translate]
  exact measurable_configurationCount _

theorem UnitPoissonCountLaw.translate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (a : Space d) : UnitPoissonCountLaw μ (fun ω => translateConfiguration a (config ω)) := by
  constructor
  · intro E
    simpa only [configurationCount_translate, poissonWindowRate_translatedWindowPreimage] using
      hProcess.count_law (translatedWindowPreimage a E)
  · intro n E hE
    have hdisj : Pairwise (fun i j =>
        Disjoint (translatedWindowPreimage a (E i)).1 (translatedWindowPreimage a (E j)).1) :=
      fun _ _ hij => (hE hij).preimage _
    simpa only [configurationCount_translate] using
      hProcess.independent_counts n (fun i => translatedWindowPreimage a (E i)) hdisj

theorem UnitPoissonCountLaw.translated_configuration_event_probability {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (a : Space d)
    {B : Set (Configuration d)} (hB : MeasurableSet B) :
    μ {ω | translateConfiguration a (config ω) ∈ B} = μ {ω | config ω ∈ B} :=
  (hProcess.translate a).configuration_event_probability_eq hProcess hB

theorem UnitPoissonCountLaw.greedy_path_event_translation {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (a start : Space d)
    {B : Set (Path d)} (hB : MeasurableSet B) :
    μ {ω | greedyPath (config ω).1 (a + start) ∈ B} =
      μ {ω | (fun n => a + greedyPath (config ω).1 start n) ∈ B} := by
  have hmeas : Measurable (fun q : Configuration d => greedyPath q.1 (a + start)) :=
    measurable_greedyPath measurable_id measurable_const
  have h := hProcess.translated_configuration_event_probability a (hB.preimage hmeas)
  have heq (q : Configuration d) :
      greedyPath (translateConfiguration a q).1 (a + start) =
        fun n => a + greedyPath q.1 start n := greedyPath_translate q.2 a start
  simpa only [mem_preimage, heq] using h.symm

theorem UnitPoissonCountLaw.poissonGreedyLaw_eq_translatedFreshLaw {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) :
    poissonGreedyLaw μ config = translatedFreshLaw (poissonGreedyLaw μ config 0) := by
  funext u
  apply Measure.ext
  intro B hB
  have htranslate : Measurable (fun v : Path d => fun n => u + v n) := by fun_prop
  calc
    _ = μ {ω | greedyPath (config ω).1 u ∈ B} :=
      Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable u) hB
    _ = μ {ω | (fun n => u + greedyPath (config ω).1 0 n) ∈ B} := by
      simpa only [add_zero] using hProcess.greedy_path_event_translation u 0 hB
    _ = (poissonGreedyLaw μ config 0) ((fun v : Path d => fun n => u + v n) ⁻¹' B) :=
      (Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable 0)
        (hB.preimage htranslate)).symm
    _ = _ := (Measure.map_apply htranslate hB).symm

theorem UnitPoissonCountLaw.greedy_transition_mass {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (t : ℕ)
    {E : Set (Space d)} (hE : MeasurableSet E) :
    (∫⁻ u : Space d, transitionLaw (poissonGreedyLaw μ config) t u E) = volume E := by
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  have h := translated_path_transition_mass (poissonGreedyLaw μ config 0) t hE
  rwa [← hProcess.poissonGreedyLaw_eq_translatedFreshLaw] at h

theorem UnitPoissonCountLaw.greedy_kernelCrowding_le_series {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (p : Parameters d) (hp : p.AdmissibleScales)
    {C U : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) p.T C) :
    p.kernelCrowding (poissonGreedyLaw μ config) U ≤
      ENNReal.ofReal (cellKernelConstant C * p.delta ^ d) *
        ∑ t ∈ p.crowdingTimes, ENNReal.ofReal (min 1 (U * timeDecay d t)) := by
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  have hH1' : H1 (translatedFreshLaw (poissonGreedyLaw μ config 0)) p.T C := by
    rwa [← hProcess.poissonGreedyLaw_eq_translatedFreshLaw]
  have h := p.kernelCrowding_le_series hp (poissonGreedyLaw μ config 0) (U := U) hH1'
  rwa [← hProcess.poissonGreedyLaw_eq_translatedFreshLaw] at h

/-- The manuscript's complete kernel-crowding bound for the actual Poisson cleaner.
H1 is the only probabilistic estimate beyond the defining Poisson count laws. -/
theorem UnitPoissonCountLaw.greedy_kernelCrowding_bound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (p : Parameters d) (hp : p.AdmissibleScales)
    {C U : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) p.T C) (hU : 0 < U) :
    p.kernelCrowding (poissonGreedyLaw μ config) U ≤
      ENNReal.ofReal (5 * cellKernelConstant C * p.delta ^ d *
        U ^ (2 / ((d : ℝ) - 2 * p.xi))) := by
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  have hH1' : H1 (translatedFreshLaw (poissonGreedyLaw μ config 0)) p.T C := by
    rwa [← hProcess.poissonGreedyLaw_eq_translatedFreshLaw]
  have h := p.kernelCrowding_bound hp (poissonGreedyLaw μ config 0) hH1' hU
  rwa [← hProcess.poissonGreedyLaw_eq_translatedFreshLaw] at h

end Capacity

import Capacity.DemonIncrements
import Capacity.SelectedTimeFactorization

/-! Independent Poisson and virgin-path restart laws at a time selected from
the demon's past. Finite fibres of every tested past event must be measurable
at their corresponding times. An infinite selected time contributes no mass. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity
namespace Demon

variable {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {D : Set (Space d)}

def filledSample (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (n : ℕ) (p : (E × Ω) × Ω) : Configuration d :=
  closedFilled π start n ((config p.1.2, p.1.1), config p.2)

def incrementSample (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (n : ℕ) (p : (E × Ω) × Ω) : Path d :=
  restartIncrements π start n ((config p.1.2, p.1.1), config p.2)

theorem measurable_filledSample {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    Measurable (filledSample config π start n) :=
  (measurable_closedFilled π hD start n).comp
    (((hc.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst)).prodMk (hc.comp measurable_snd))

theorem measurable_incrementSample {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) (n : ℕ) :
    Measurable (incrementSample config π start n) :=
  (measurable_restartIncrements π hD start n).comp
    (((hc.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst)).prodMk (hc.comp measurable_snd))

end Demon

theorem UnitPoissonCountLaw.demon_fill_in_past_event
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B)
    {C : Set (Configuration d)} (hC : MeasurableSet C) :
    ((ν.prod μ).prod μ) {p | Demon.filledSample config π start n p ∈ C ∧ p.1 ∈ B} =
      (ν.prod μ) B * (μ.map config) C := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  exact joint_law_inter_past_event (ν.prod μ) μ (μ.map config)
    (Demon.measurable_observation hc π hD start n)
    (Demon.measurable_filledSample hc π hD start n)
    (hProcess.demon_fill_in_joint_law hc hd ν π hD start n) hB hC

theorem UnitPoissonCountLaw.demon_increments_past_event
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B)
    {C : Set (Path d)} (hC : MeasurableSet C) :
    ((ν.prod μ).prod μ) {p | Demon.incrementSample config π start n p ∈ C ∧ p.1 ∈ B} =
      (ν.prod μ) B * poissonGreedyLaw μ config 0 C := by
  have : IsProbabilityMeasure (poissonGreedyLaw μ config 0) :=
    hProcess.greedyLaw_isProbabilityMeasure 0
  exact joint_law_inter_past_event (ν.prod μ) μ (poissonGreedyLaw μ config 0)
    (Demon.measurable_observation hc π hD start n)
    (Demon.measurable_incrementSample hc π hD start n)
    (hProcess.demon_restart_increments_joint_law hc hd ν π hD start n) hB hC

theorem UnitPoissonCountLaw.demon_fill_in_selected_time
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {C : Set (Configuration d)} (hC : MeasurableSet C) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ Demon.filledSample config π start n p ∈ C} =
    (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) * (μ.map config) C :=
  selected_time_measure_of_fibre_factorization (ν.prod μ) μ (μ.map config)
    (Demon.filledSample config π start) (Demon.measurable_filledSample hc π hD start)
    τ B C hC
    (fun n => (Demon.measurable_observation hc π hD start n).comap_le _ (hB n))
    (fun n => hProcess.demon_fill_in_past_event hc hd ν π hD start n (hB n) hC)

theorem UnitPoissonCountLaw.demon_increments_selected_time
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    {C : Set (Path d)} (hC : MeasurableSet C) :
    ((ν.prod μ).prod μ) {p | p.1 ∈ B ∧ ∃ n : ℕ,
      τ p.1 = (n : ℕ∞) ∧ Demon.incrementSample config π start n p ∈ C} =
    (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) * poissonGreedyLaw μ config 0 C :=
  selected_time_measure_of_fibre_factorization (ν.prod μ) μ (poissonGreedyLaw μ config 0)
    (Demon.incrementSample config π start) (Demon.measurable_incrementSample hc π hD start)
    τ B C hC
    (fun n => (Demon.measurable_observation hc π hD start n).comap_le _ (hB n))
    (fun n => hProcess.demon_increments_past_event hc hd ν π hD start n (hB n) hC)

end Capacity

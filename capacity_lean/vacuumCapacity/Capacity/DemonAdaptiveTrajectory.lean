import Capacity.KernelTrajectory

/-! An infinite common probability space for the two demon explorations.
Shared and independent search transitions may be switched using any measurable
test of the two recorded pasts. Every time marginal is the complete actual
observation law, not merely the endpoint law. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_switched_evolution_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν₁ : Measure E₁) [IsProbabilityMeasure ν₁] (ν₂ : Measure E₂) [IsProbabilityMeasure ν₂]
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (start₁ : Space d) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (start₂ : Space d) (n₂ : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (hσ₁ : σ.map Prod.fst = (ν₁.prod μ).map (Demon.observation config π₁ start₁ n₁))
    (hσ₂ : σ.map Prod.snd = (ν₂.prod μ).map (Demon.observation config π₂ start₂ n₂))
    (S : ℕ → Set ((E₁ × Demon.Record d) × (E₂ × Demon.Record d)))
    (hS : ∀ j, MeasurableSet (S j)) (k : ℕ) :
    (kernelEvolution σ (fun j =>
      Demon.switchedStepKernel μ hc π₁ hD₁ (n₁ + j) π₂ hD₂ (n₂ + j) (hS j)) k).map Prod.fst =
      (ν₁.prod μ).map (Demon.observation config π₁ start₁ (n₁ + k)) ∧
    (kernelEvolution σ (fun j =>
      Demon.switchedStepKernel μ hc π₁ hD₁ (n₁ + j) π₂ hD₂ (n₂ + j) (hS j)) k).map Prod.snd =
      (ν₂.prod μ).map (Demon.observation config π₂ start₂ (n₂ + k)) := by
  apply hProcess.demon_sequential_marginals hc hd ν₁ ν₂ π₁ hD₁ start₁ n₁
    π₂ hD₂ start₂ n₂ σ hσ₁ hσ₂
  intro j o
  exact hProcess.demon_switchedStepKernel_marginals hc π₁ hD₁ (n₁ + j)
    π₂ hD₂ (n₂ + j) (hS j) o

theorem UnitPoissonCountLaw.demon_switched_trajectory_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν₁ : Measure E₁) [IsProbabilityMeasure ν₁] (ν₂ : Measure E₂) [IsProbabilityMeasure ν₂]
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (start₁ : Space d) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (start₂ : Space d) (n₂ : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (hσ₁ : σ.map Prod.fst = (ν₁.prod μ).map (Demon.observation config π₁ start₁ n₁))
    (hσ₂ : σ.map Prod.snd = (ν₂.prod μ).map (Demon.observation config π₂ start₂ n₂))
    (S : ℕ → Set ((E₁ × Demon.Record d) × (E₂ × Demon.Record d)))
    (hS : ∀ j, MeasurableSet (S j)) (k : ℕ) :
    (kernelTrajectory σ (fun j =>
      Demon.switchedStepKernel μ hc π₁ hD₁ (n₁ + j) π₂ hD₂ (n₂ + j) (hS j))).map
        (fun r => (r k).1) =
      (ν₁.prod μ).map (Demon.observation config π₁ start₁ (n₁ + k)) ∧
    (kernelTrajectory σ (fun j =>
      Demon.switchedStepKernel μ hc π₁ hD₁ (n₁ + j) π₂ hD₂ (n₂ + j) (hS j))).map
        (fun r => (r k).2) =
      (ν₂.prod μ).map (Demon.observation config π₂ start₂ (n₂ + k)) := by
  have h := hProcess.demon_switched_evolution_marginals hc hd ν₁ ν₂ π₁ hD₁ start₁ n₁
    π₂ hD₂ start₂ n₂ σ hσ₁ hσ₂ S hS k
  rw [← kernelTrajectory_marginal σ _ k,
    Measure.map_map measurable_fst (measurable_pi_apply k),
    Measure.map_map measurable_snd (measurable_pi_apply k)] at h
  exact h

end Capacity

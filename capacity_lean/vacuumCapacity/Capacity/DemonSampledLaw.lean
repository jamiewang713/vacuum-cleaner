import Capacity.DemonSampledPair
import Capacity.RandomInitialNoiseRun

/-! A sequential search stream resumed from a random saved observation has
the original fixed-Poisson demon's entire suffix law. The saved observation
may be one projection of an arbitrarily dependent pair of histories. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

section Single
variable {d : ℕ} {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) (σ : Measure A) [IsProbabilityMeasure σ]
    {u : A → E × Demon.Record d} (hu : Measurable u)
    (hσ : σ.map u = (ν.prod μ).map (Demon.observation config π start n))

include hProcess hc hd hD hu hσ

theorem UnitPoissonCountLaw.demon_sample_mixture_record_law (k : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p : A × (ℕ → Ω) => Demon.commonStepRun π n (u p.1) (fun j => config (p.2 j)) k) =
      (ν.prod μ).map (Demon.observation config π start (n + k)) := by
  simp_rw [Demon.commonStepRun_eq_noiseRun]
  rw [noiseRun_mixture_marginal σ μ _ (Demon.measurable_searchSample hc π hD n) hu k]
  have heq : (fun j => randomizedKernel μ (Demon.searchSample config π n j)
      (Demon.measurable_searchSample hc π hD n j)) = fun j => Demon.stepKernel μ hc π hD (n + j) := by
    funext j
    exact hProcess.demon_searchSample_kernel hc π hD n j
  rw [heq, hσ]
  exact hProcess.demon_step_evolution_law hc hd ν π hD start n k

theorem UnitPoissonCountLaw.demon_sample_mixture_path_law :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p : A × (ℕ → Ω) => Demon.samplePath config π n (u p.1) p.2) =
      (ν.prod μ).map (fun p : E × Ω => fun k => Demon.path (config p.2).1 π p.1 start (n + k)) := by
  have hwhole : Measurable (fun p : E × Ω => Demon.path (config p.2).1 π p.1 start) :=
    (Demon.measurable_path π hD start).comp ((hc.comp measurable_snd).prodMk measurable_fst)
  have hshift : Measurable (fun v : Path d => fun k => v (n + k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k))
  have hW : Measurable (fun p : E × Ω => fun k => Demon.path (config p.2).1 π p.1 start (n + k)) := by
    have h := hshift.comp hwhole
    exact h
  apply Demon.observedPath_law_of_marginals (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
    (ν.prod μ) n
    (fun (p : A × (ℕ → Ω)) k => Demon.commonStepRun π n (u p.1) (fun j => config (p.2 j)) k)
    (fun k => Demon.observation config π start (n + k))
    (fun p : E × Ω => fun k => Demon.path (config p.2).1 π p.1 start (n + k))
  · intro k
    simp_rw [Demon.commonStepRun_eq_noiseRun]
    exact (measurable_noiseRun_joint _ (Demon.measurable_searchSample hc π hD n) k).comp
      ((hu.comp measurable_fst).prodMk measurable_snd)
  · exact fun k => Demon.measurable_observation hc π hD start (n + k)
  · exact hW
  · exact hProcess.demon_sample_mixture_record_law hc hd ν π hD start n σ hu hσ
  · exact Filter.Eventually.of_forall (fun p k => Demon.commonStepRun_coherent π n _ _ k)
  · intro p j k hjk
    exact Demon.observedRecord_endpoint_le π p.1 start (config p.2) (Nat.add_le_add_left hjk n)

end Single

namespace Demon

def samplePair {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ : ℕ)
    (p : ((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω)) : Path d × Path d :=
  (samplePath config π₁ n₁ p.1.1 p.2, samplePath config π₂ n₂ p.1.2 p.2)

theorem measurable_samplePair {d : ℕ} {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {config : Ω → Configuration d} (hc : Measurable config) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) :
    Measurable (samplePair config π₁ n₁ π₂ n₂) :=
  ((measurable_samplePath_joint hc π₁ hD₁ n₁).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_samplePath_joint hc π₂ hD₂ n₂).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

end Demon

theorem UnitPoissonCountLaw.demon_sample_pair_actual_path_marginals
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
    (hσ₂ : σ.map Prod.snd = (ν₂.prod μ).map (Demon.observation config π₂ start₂ n₂)) :
    (((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (Demon.samplePair config π₁ n₁ π₂ n₂)).map Prod.fst =
      (ν₁.prod μ).map (fun p : E₁ × Ω => fun k => Demon.path (config p.2).1 π₁ p.1 start₁ (n₁ + k))) ∧
    (((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (Demon.samplePair config π₁ n₁ π₂ n₂)).map Prod.snd =
      (ν₂.prod μ).map (fun p : E₂ × Ω => fun k => Demon.path (config p.2).1 π₂ p.1 start₂ (n₂ + k))) := by
  have hp := Demon.measurable_samplePair hc π₁ hD₁ n₁ π₂ hD₂ n₂
  constructor
  · rw [Measure.map_map measurable_fst hp]
    exact hProcess.demon_sample_mixture_path_law hc hd ν₁ π₁ hD₁ start₁ n₁ σ measurable_fst hσ₁
  · rw [Measure.map_map measurable_snd hp]
    exact hProcess.demon_sample_mixture_path_law hc hd ν₂ π₂ hD₂ start₂ n₂ σ measurable_snd hσ₂

end Capacity

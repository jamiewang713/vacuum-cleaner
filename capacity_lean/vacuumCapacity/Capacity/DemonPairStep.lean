import Capacity.DemonStep
import Mathlib.Probability.Kernel.Composition.Prod

/-! One-search couplings can be selected from the joint observed past.
The shared configuration is discarded after this single completed search.
Every branch has the same conditional marginal transition for each demon. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def commonStep (π : Policy d D E) (n : ℕ)
    (p : (E × Record d) × Configuration d) : E × Record d :=
  resampledStep π n (p.1, translateConfiguration (p.1.2.2 n) p.2)

theorem measurable_commonStep (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (commonStep π n) := by
  have hu : Measurable (fun p : (E × Record d) × Configuration d => p.1.2.2 n) := by
    fun_prop
  exact (measurable_resampledStep π hD n).comp (measurable_fst.prodMk
    (measurable_joint_translateConfiguration.comp (hu.prodMk measurable_snd)))

def pairStepKernel {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) [SFinite μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) :
    Kernel ((E₁ × Record d) × (E₂ × Record d)) ((E₁ × Record d) × (E₂ × Record d)) :=
  randomizedKernel μ (fun p : ((E₁ × Record d) × (E₂ × Record d)) × Ω =>
    (commonStep π₁ n₁ (p.1.1, config p.2), commonStep π₂ n₂ (p.1.2, config p.2)))
    (((measurable_commonStep π₁ hD₁ n₁).comp
      ((measurable_fst.comp measurable_fst).prodMk (hc.comp measurable_snd))).prodMk
        ((measurable_commonStep π₂ hD₂ n₂).comp
          ((measurable_snd.comp measurable_fst).prodMk (hc.comp measurable_snd))))

instance pairStepKernel_isMarkov {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) :
    IsMarkovKernel (pairStepKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂) := by
  unfold pairStepKernel
  infer_instance

end Demon

theorem UnitPoissonCountLaw.demon_commonStep_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [SFinite μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (n : ℕ) (o : E × Demon.Record d) :
    μ.map (fun ω => Demon.commonStep π n (o, config ω)) =
      Demon.stepKernel μ hc π hD n o := by
  have hf : Measurable (fun ω => Demon.commonStep π n (o, config ω)) :=
    (Demon.measurable_commonStep π hD n).comp (measurable_const.prodMk hc)
  have hg : Measurable (fun q : Configuration d => Demon.resampledStep π n (o, q)) :=
    (Demon.measurable_resampledStep π hD n).comp (measurable_const.prodMk measurable_id)
  have hgc : Measurable (fun ω => Demon.resampledStep π n (o, config ω)) := hg.comp hc
  change μ.map _ = μ.map _
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hf hB, Measure.map_apply hgc hB]
  exact hProcess.translated_configuration_event_probability (o.2.2 n) (hB.preimage hg)

theorem UnitPoissonCountLaw.demon_pairStepKernel_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [SFinite μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    (o : (E₁ × Demon.Record d) × (E₂ × Demon.Record d)) :
    (Demon.pairStepKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂ o).map Prod.fst =
      Demon.stepKernel μ hc π₁ hD₁ n₁ o.1 ∧
    (Demon.pairStepKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂ o).map Prod.snd =
      Demon.stepKernel μ hc π₂ hD₂ n₂ o.2 := by
  have h₁ : Measurable (fun ω => Demon.commonStep π₁ n₁ (o.1, config ω)) :=
    (Demon.measurable_commonStep π₁ hD₁ n₁).comp (measurable_const.prodMk hc)
  have h₂ : Measurable (fun ω => Demon.commonStep π₂ n₂ (o.2, config ω)) :=
    (Demon.measurable_commonStep π₂ hD₂ n₂).comp (measurable_const.prodMk hc)
  constructor
  · change (μ.map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst (h₁.prodMk h₂)]
    exact hProcess.demon_commonStep_law hc π₁ hD₁ n₁ o.1
  · change (μ.map _).map Prod.snd = _
    rw [Measure.map_map measurable_snd (h₁.prodMk h₂)]
    exact hProcess.demon_commonStep_law hc π₂ hD₂ n₂ o.2

/-! These generic lemmas also allow switching between other couplings with
the same conditional marginals, for example a later maximal coupling. -/

def independentPairKernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A A) (η : Kernel B B) : Kernel (A × B) (A × B) :=
  (κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd)

instance independentPairKernel_isMarkov {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A A) [IsMarkovKernel κ] (η : Kernel B B) [IsMarkovKernel η] :
    IsMarkovKernel (independentPairKernel κ η) := by
  unfold independentPairKernel
  infer_instance

theorem independentPairKernel_marginals {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A A) [IsMarkovKernel κ] (η : Kernel B B) [IsMarkovKernel η] (o : A × B) :
    (independentPairKernel κ η o).map Prod.fst = κ o.1 ∧
    (independentPairKernel κ η o).map Prod.snd = η o.2 := by
  simp [independentPairKernel, Kernel.prod_apply, Kernel.comap_apply]

theorem piecewisePairKernel_marginals {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A A) (η : Kernel B B) (Γ Δ : Kernel (A × B) (A × B))
    {S : Set (A × B)} (hS : MeasurableSet S)
    (hΓ : ∀ o, (Γ o).map Prod.fst = κ o.1 ∧ (Γ o).map Prod.snd = η o.2)
    (hΔ : ∀ o, (Δ o).map Prod.fst = κ o.1 ∧ (Δ o).map Prod.snd = η o.2)
    (o : A × B) :
    (Kernel.piecewise hS Γ Δ o).map Prod.fst = κ o.1 ∧
    (Kernel.piecewise hS Γ Δ o).map Prod.snd = η o.2 := by
  rw [Kernel.piecewise_apply]
  split_ifs with ho
  · exact hΓ o
  · exact hΔ o

end Capacity

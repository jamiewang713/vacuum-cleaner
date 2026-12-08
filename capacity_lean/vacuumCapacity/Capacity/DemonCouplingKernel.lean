import Capacity.DemonPairCoupling
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Measurable transition kernels for the conditional demon suffix and the
shared-dust pair coupling. These allow the construction to be used with
random, dependent histories rather than only fixed deterministic records. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

def randomizedKernel {A Ω B : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [MeasurableSpace B] (μ : Measure Ω) [SFinite μ]
    (f : A × Ω → B) (hf : Measurable f) : Kernel A B where
  toFun a := μ.map (fun ω => f (a, ω))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro C hC
    have heq (a : A) : (μ.map (fun ω => f (a, ω))) C = μ {ω | f (a, ω) ∈ C} :=
      Measure.map_apply (hf.comp measurable_prodMk_left) hC
    simp_rw [heq]
    exact measurable_measure_prodMk_left (hC.preimage hf)

instance randomizedKernel_isMarkov {A Ω B : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [MeasurableSpace B] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : A × Ω → B) (hf : Measurable f) : IsMarkovKernel (randomizedKernel μ f hf) where
  isProbabilityMeasure a := Measure.isProbabilityMeasure_map
    (hf.comp measurable_prodMk_left).aemeasurable

theorem randomizedKernel_prod_law {A Ω B : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [MeasurableSpace B] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : Measure A) [SFinite σ] (f : A × Ω → B) (hf : Measurable f) :
    σ ⊗ₘ randomizedKernel μ f hf =
      (σ.prod μ).map (fun p => (p.1, f p)) := by
  have hpair : Measurable (fun p : A × Ω => (p.1, f p)) := measurable_fst.prodMk hf
  apply Measure.ext
  intro C hC
  rw [Measure.compProd_apply hC, Measure.map_apply hpair hC,
    Measure.prod_apply (hC.preimage hpair)]
  apply lintegral_congr
  intro a
  exact Measure.map_apply (hf.comp measurable_prodMk_left)
    (hC.preimage measurable_prodMk_left)

namespace Demon

def suffixKernel {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [SFinite μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D : Set (Space d)} (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Kernel (E × Record d) (Path d) :=
  randomizedKernel μ (fun p : (E × Record d) × Ω => resampledSuffix π n (p.1, config p.2))
    ((measurable_resampledSuffix π hD n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))

instance suffixKernel_isMarkov {d : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D : Set (Space d)} (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    IsMarkovKernel (suffixKernel μ hc π hD n) := by
  unfold suffixKernel
  infer_instance

def pairKernel {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) [SFinite μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) :
    Kernel ((E₁ × Record d) × (E₂ × Record d)) (Path d × Path d) :=
  randomizedKernel μ (fun p : ((E₁ × Record d) × (E₂ × Record d)) × Ω =>
    (commonSuffix π₁ n₁ (p.1.1, config p.2), commonSuffix π₂ n₂ (p.1.2, config p.2)))
    (((measurable_commonSuffix π₁ hD₁ n₁).comp
      ((measurable_fst.comp measurable_fst).prodMk (hc.comp measurable_snd))).prodMk
        ((measurable_commonSuffix π₂ hD₂ n₂).comp
          ((measurable_snd.comp measurable_fst).prodMk (hc.comp measurable_snd))))

instance pairKernel_isMarkov {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) :
    IsMarkovKernel (pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂) := by
  unfold pairKernel
  infer_instance

end Demon

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_suffix_kernel_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d} [IsProbabilityMeasure μ]
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    (ν.prod μ).map (fun p : E × Ω =>
      (Demon.observation config π start n p,
        fun k => Demon.path (config p.2).1 π p.1 start (n + k))) =
      ((ν.prod μ).map (Demon.observation config π start n)) ⊗ₘ Demon.suffixKernel μ hc π hD n := by
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : (E × Ω) × Ω => (o p.1, p.2)
  have hX : Measurable X := (ho.comp measurable_fst).prodMk measurable_snd
  have hprod : ((ν.prod μ).prod μ).map X = ((ν.prod μ).map o).prod μ := by
    have h := (Measure.map_prod_map (ν.prod μ) μ ho measurable_id).symm
    rw [Measure.map_id] at h
    exact h
  let f := fun p : (E × Demon.Record d) × Ω => Demon.resampledSuffix π n (p.1, config p.2)
  have hf : Measurable f := (Demon.measurable_resampledSuffix π hD n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))
  let F := fun p : (E × Demon.Record d) × Ω => (p.1, f p)
  have hF : Measurable F := measurable_fst.prodMk hf
  calc
    _ = ((ν.prod μ).prod μ).map (F ∘ X) :=
      hProcess.demon_resume_joint_law hc hd ν π hD start n
    _ = (((ν.prod μ).prod μ).map X).map F := (Measure.map_map hF hX).symm
    _ = (((ν.prod μ).map o).prod μ).map F := by rw [hprod]
    _ = _ := (randomizedKernel_prod_law μ ((ν.prod μ).map o) f hf).symm

theorem UnitPoissonCountLaw.demon_pairKernel_marginals
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [SFinite μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    (o : (E₁ × Demon.Record d) × (E₂ × Demon.Record d)) :
    ((Demon.pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂) o).map Prod.fst =
      Demon.suffixKernel μ hc π₁ hD₁ n₁ o.1 ∧
    ((Demon.pairKernel μ hc π₁ hD₁ n₁ π₂ hD₂ n₂) o).map Prod.snd =
      Demon.suffixKernel μ hc π₂ hD₂ n₂ o.2 :=
  hProcess.demon_pairCoupling_marginals hc π₁ hD₁ n₁ o.1 π₂ hD₂ n₂ o.2

end Capacity
